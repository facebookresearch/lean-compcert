(* CInitData: initializers of global variables -> AST.init_data lists.

   Our own module (compcertlean), part of the licence-clean exporter
   csyntax2sexp-lgpl.  It
   takes the place of CompCert's Initializers module (cfrontend/Initializers.v,
   INRIA non-commercial licence only).  Its author did not consult that file;
   but a reviewer who had read it described some of its behaviour in a review
   (integer-valued addresses plus member offsets, strict evaluation of every
   operand), which informed the alignment of the fix round (journal, "Fix
   round 2").  This file is written from
   - ISO C99 6.6 (constant expressions) and 6.7.8 (initialization);
   - the `init_data` format of common/AST.v and the layout functions of
     cfrontend/Ctypes.v (sizeof, field_offset, union_field_offset, bitfield
     positions), both LGPL;
   - the operators of cfrontend/Cop.v and the expression rules of
     cfrontend/Csem.v (LGPL), which give the value of each constant
     expression;
   - the interface expected by cfrontend/C2C.ml (its use sites only);
   - black-box observation of the s-expressions printed by csyntax2sexp-x86
     for the representation choices that the standard leaves open (see
     "Representation" below).

   Values.  A constant expression evaluates to a CompCert value; an address
   constant is `Vptr (id, ofs)`, the global `id` playing the role of its own
   block.  Arithmetic, conversions and comparisons are Cop's `sem_*`
   functions, evaluated in the empty memory: an operation that needs to know
   whether a pointer is valid (pointer comparison, pointer to _Bool) is
   therefore not a constant.  Two choices follow csyntax2sexp-x86 rather than
   Csem, so that both exporters accept the same programs (journal, review
   csd-exporter-review1): an lvalue may sit at an integer address (the
   offsetof idiom `(long)&((struct S * )0)->f`: the address is the integer
   plus the member's offset), and every operand of `&&`, `||` and `?:` must be
   a constant, even the one that is not selected (the value is Csem's).

   Representation.  The object is a byte range [0, sizeof ty).  Each scalar
   initializer writes one item at its offset (Init_int8/16/32/64,
   Init_float32/64, Init_addrof, by the access chunk of its type); a bit-field
   initializer reads its carrier (the bytes already written, zero elsewhere),
   inserts its bits and writes the carrier back as one integer item.  An item
   written over part of another integer item first splits the latter into
   bytes (Init_int8).  Bytes never written become Init_space runs, one per
   maximal gap. *)

open Camlcoq
open AST
open Values
open Ctypes
open Csyntax

(* The initializer trees built by C2C.convertInit (C99 6.7.8, fully
   bracketed by the elaborator: Init_struct lists the named members in
   declaration order, possibly fewer than there are). *)
type c_initializer =
  | Init_single of expr
  | Init_array of initializer_list
  | Init_struct of initializer_list
  | Init_union of ident * c_initializer
and initializer_list =
  | Init_nil
  | Init_cons of c_initializer * initializer_list

exception Not_constant of string

let fail fmt = Printf.ksprintf (fun s -> raise (Not_constant s)) fmt

let mem0 = Memory.Mem.empty

let defined what = function
  | Some v -> v
  | None -> fail "undefined %s" what

let composite cenv id =
  match Maps.PTree.get id cenv with
  | Some co -> co
  | None -> fail "unknown struct or union %s" (extern_atom id)

(* ---------------------------------------------------------------------- *)
(* Constant expressions (C99 6.6), with the values of Csem's rules         *)

(* An rvalue. *)
let rec eval cenv (e : expr) : coq_val =
  match e with
  | Eval (v, _) -> v
  | Evalof (l, ty) ->
      (* Reading an lvalue is a constant only when its value is its address:
         arrays and functions (decay) and structs/unions (Csem's By_copy). *)
      begin match access_mode ty with
      | By_reference | By_copy -> eval_lvalue cenv l
      | By_value _ | By_nothing -> fail "dereferencing of an l-value"
      end
  | Eaddrof (l, _) -> eval_lvalue cenv l
  | Eunop (op, e1, _) ->
      defined "unary operation"
        (Cop.sem_unary_operation op (eval cenv e1) (typeof e1) mem0)
  | Ebinop (op, e1, e2, _) ->
      let v1 = eval cenv e1 in
      let v2 = eval cenv e2 in
      defined "binary operation"
        (Cop.sem_binary_operation cenv op v1 (typeof e1) v2 (typeof e2) mem0)
  | Ecast (e1, ty) ->
      defined "cast" (Cop.sem_cast (eval cenv e1) (typeof e1) ty mem0)
  (* &&, || and ?: : every operand must be a constant, including the one that
     is not selected (as csyntax2sexp-x86: same accepted programs); the value
     is Csem's (the selected operand, converted). *)
  | Eseqand (e1, e2, ty) ->
      let v1 = eval cenv e1 and v2 = eval cenv e2 in
      if truth "&& operation" v1 (typeof e1) then to_bool_then v2 (typeof e2) ty
      else Vint Integers.Int.zero
  | Eseqor (e1, e2, ty) ->
      let v1 = eval cenv e1 and v2 = eval cenv e2 in
      if truth "|| operation" v1 (typeof e1) then Vint Integers.Int.one
      else to_bool_then v2 (typeof e2) ty
  | Econdition (e1, e2, e3, ty) ->
      let v1 = eval cenv e1 and v2 = eval cenv e2 and v3 = eval cenv e3 in
      let b = match Cop.bool_val v1 (typeof e1) mem0 with
        | Some b -> b | None -> fail "condition is undefined" in
      let (v', t') = if b then (v2, typeof e2) else (v3, typeof e3) in
      defined "cast" (Cop.sem_cast v' t' ty mem0)
  | Esizeof (ty', _) ->
      coq_Vptrofs (Integers.Ptrofs.repr (Ctypes.sizeof cenv ty'))
  | Ealignof (ty', _) ->
      coq_Vptrofs (Integers.Ptrofs.repr (Ctypes.alignof cenv ty'))
  | Ecomma (e1, e2, _) ->
      ignore (eval cenv e1); eval cenv e2
  | Eparen (e1, tycast, _) ->
      defined "cast" (Cop.sem_cast (eval cenv e1) (typeof e1) tycast mem0)
  | Evar _ | Efield _ | Ederef _ | Eloc _ -> fail "l-value used as a value"
  | Eassign _ | Eassignop _ | Epostincr _ -> fail "assignment"
  | Ecall _ | Ebuiltin _ -> fail "function call"

(* The truth value of a scalar constant (Cop.bool_val); [what] names the
   operation in the error message (texts as csyntax2sexp-x86's). *)
and truth what v ty = defined what (Cop.bool_val v ty mem0)

(* Value of the second operand of && and ||: converted to _Bool, then to the
   type of the whole expression. *)
and to_bool_then v ty tyres =
  let b = defined "cast" (Cop.sem_cast v ty type_bool mem0) in
  defined "cast" (Cop.sem_cast b type_bool tyres mem0)

(* An lvalue: its address, `Vptr (id, ofs)` inside the global `id`, or an
   integer when the address is computed from an integer-valued pointer, as in
   the offsetof idiom `(long)&((struct S * )0)->f` or `&*(int * )8`.  Csem has
   no such address (dereferencing an integer is stuck); csyntax2sexp-x86
   accepts these initializers and computes the integer, and so do we. *)
and eval_lvalue cenv (e : expr) : coq_val =
  match e with
  | Evar (id, _) -> Vptr (id, Integers.Ptrofs.zero)
  | Ederef (r, _) ->
      begin match eval cenv r with
      | (Vptr _ | Vint _ | Vlong _) as v -> v
      | _ -> fail "dereference of a non-address"
      end
  | Efield (r, f, _) ->
      let v = eval cenv r in
      let members, offset =
        match typeof r with
        | Tstruct (id, _) -> let co = composite cenv id in (co.co_members, field_offset)
        | Tunion (id, _) -> let co = composite cenv id in (co.co_members, union_field_offset)
        | _ -> fail "member access on a non-composite" in
      let delta =
        match offset cenv f members with
        | Errors.OK (delta, Full) -> delta
        | Errors.OK (_, Bits _) -> fail "bit-field"
        | Errors.Error _ -> fail "unknown member %s" (extern_atom f) in
      begin match v with
      | Vptr (b, ofs) -> Vptr (b, Integers.Ptrofs.add ofs (Integers.Ptrofs.repr delta))
      | Vlong n -> Vlong (Integers.Int64.add n (Integers.Int64.repr delta))
      | Vint n -> Vint (Integers.Int.add n (Integers.Int.repr delta))
      | _ -> fail "member of a non-address"
      end
  | Eloc (b, ofs, Full, _) -> Vptr (b, ofs)
  | _ -> fail "not an addressable object"

(* [constval_cast cenv e ty]: the value of the constant [e] converted to [ty]
   (used by C2C for the size and alignment arguments of
   __builtin_memcpy_aligned). *)
let constval_cast cenv e ty =
  try
    Errors.OK (defined "cast" (Cop.sem_cast (eval cenv e) (typeof e) ty mem0))
  with Not_constant s -> Errors.Error (Errors.msg s)

(* ---------------------------------------------------------------------- *)
(* The image of the object being initialized                               *)

module IM = Map.Make (Int)

type image = {
  size : int;                       (* sizeof the object *)
  mutable items : init_data IM.t;   (* non-space items, by byte offset; disjoint *)
}

let max_item = 8                    (* the largest init_data item, in bytes *)

let item_size d = Z.to_int (init_data_size d)

(* The byte at index [k] (memory order) of an integer item. *)
let item_byte d k =
  let v, n =
    match d with
    | Init_int8 i -> Z.to_int64 (Integers.Int.unsigned i), 1
    | Init_int16 i -> Z.to_int64 (Integers.Int.unsigned i), 2
    | Init_int32 i -> Z.to_int64 (Integers.Int.unsigned i), 4
    | Init_int64 i -> Z.to_int64 (Integers.Int64.unsigned i), 8
    | _ -> fail "bit-field storage overlaps a pointer or floating-point initializer" in
  let sh = 8 * (if Archi.big_endian then n - 1 - k else k) in
  Int64.to_int (Int64.logand (Int64.shift_right_logical v sh) 0xFFL)

let byte_item b = Init_int8 (Z.of_uint b)

(* The items overlapping [lo, hi), with their offsets. *)
let overlapping img lo hi =
  let s = IM.to_seq_from (lo - max_item + 1) img.items in
  let rec take s acc =
    match s () with
    | Seq.Cons ((p, d), s') when p < hi ->
        take s' (if p + item_size d > lo then (p, d) :: acc else acc)
    | _ -> List.rev acc in
  take s []

(* Write item [d] at offset [pos]. *)
let store img pos d =
  let n = item_size d in
  if pos < 0 || pos + n > img.size then fail "initializer outside the object";
  List.iter
    (fun (p, d') ->
      img.items <- IM.remove p img.items;
      let n' = item_size d' in
      if p < pos || p + n' > pos + n then
        (* partially overwritten: keep its bytes outside [pos, pos+n) *)
        for k = 0 to n' - 1 do
          let q = p + k in
          if q < pos || q >= pos + n then
            img.items <- IM.add q (byte_item (item_byte d' k)) img.items
        done)
    (overlapping img pos (pos + n));
  img.items <- IM.add pos d img.items

(* The byte at offset [q]: from the item covering it, 0 if none. *)
let read_byte img q =
  match overlapping img q (q + 1) with
  | [] -> 0
  | (p, d) :: _ -> item_byte d (q - p)

let carrier_bytes = function
  | I8 | IBool -> 1
  | I16 -> 2
  | I32 -> 4

(* Bit-field store (Csem: the carrier is read, the bits inserted, the carrier
   written back).  [pos] is the bit position of Ctypes' layout (from the
   least significant bit of the carrier on little-endian targets). *)
let store_bitfield img ofs sz pos width (v : Integers.Int.int) =
  let n = carrier_bytes sz in
  let nbits = 8 * n in
  let pos = Z.to_int pos and width = Z.to_int width in
  if width <= 0 || pos < 0 || pos + width > nbits then fail "ill-formed bit-field";
  let c = ref 0 in
  for k = 0 to n - 1 do
    let sh = 8 * (if Archi.big_endian then n - 1 - k else k) in
    c := !c lor (read_byte img (ofs + k) lsl sh)
  done;
  let first = if Archi.big_endian then nbits - pos - width else pos in
  let mask = (1 lsl width) - 1 in
  let bits = Z.to_int (Integers.Int.unsigned v) land mask in
  let c' = (!c land lnot (mask lsl first)) lor (bits lsl first) in
  let i = Z.of_uint c' in
  store img ofs (match n with 1 -> Init_int8 i | 2 -> Init_int16 i | _ -> Init_int32 i)

(* The items, in order, with Init_space for the gaps. *)
let contents img =
  let space n acc = if n > 0 then Init_space (Z.of_uint n) :: acc else acc in
  let (cur, acc) =
    IM.fold (fun p d (cur, acc) -> (p + item_size d, d :: space (p - cur) acc))
      img.items (0, []) in
  List.rev (space (img.size - cur) acc)

(* ---------------------------------------------------------------------- *)
(* Initialization (C99 6.7.8)                                              *)

(* A scalar object of type [ty] at offset [pos], initialized by [e]
   (6.7.8 p11: converted as by assignment). *)
let init_scalar cenv img pos ty e =
  let v = defined "cast" (Cop.sem_cast (eval cenv e) (typeof e) ty mem0) in
  let d =
    match access_mode ty, v with
    | By_value (Mbool | Mint8signed | Mint8unsigned), Vint n -> Init_int8 n
    | By_value (Mint16signed | Mint16unsigned), Vint n -> Init_int16 n
    | By_value Mint32, Vint n -> Init_int32 n
    | By_value Mint32, Vptr (b, ofs) when not Archi.ptr64 -> Init_addrof (b, ofs)
    | By_value Mint64, Vlong n -> Init_int64 n
    | By_value Mint64, Vptr (b, ofs) when Archi.ptr64 -> Init_addrof (b, ofs)
    | By_value Mfloat32, Vsingle f -> Init_float32 f
    | By_value Mfloat64, Vfloat f -> Init_float64 f
    | _ -> fail "value of another kind than its type" in
  store img pos d

(* The offset and bit-field information of each member, per composite (a
   cache, valid for one composite environment). *)
let layouts : (ident, (member * (int * bitfield)) list) Hashtbl.t = Hashtbl.create 17
let layouts_env : composite_env option ref = ref None

let members_layout cenv id co =
  begin match !layouts_env with
  | Some e when e == cenv -> ()
  | _ -> Hashtbl.reset layouts; layouts_env := Some cenv
  end;
  match Hashtbl.find_opt layouts id with
  | Some l -> l
  | None ->
      let offset = match co.co_su with Struct -> field_offset | Union -> union_field_offset in
      let l =
        List.filter_map
          (fun m ->
            if member_is_padding m then None
            else match offset cenv (name_member m) co.co_members with
              | Errors.OK (delta, bf) -> Some (m, (Z.to_int delta, bf))
              | Errors.Error _ -> fail "ill-formed struct or union %s" (extern_atom id))
          co.co_members in
      Hashtbl.add layouts id l;
      l

let rec init cenv img pos ty i =
  match i, ty with
  | Init_single e, (Tint _ | Tlong _ | Tfloat _ | Tpointer _) ->
      init_scalar cenv img pos ty e
  | Init_single _, _ ->
      fail "a single expression cannot initialize this type"
  | Init_array il, Tarray (elt, n, _) ->
      let esz = Z.to_int (Ctypes.sizeof cenv elt) in
      let n = Z.to_int n in
      let rec elems k = function
        | Init_nil -> ()
        | Init_cons (i1, il') ->
            if k >= n then fail "excess elements in array initializer";
            init cenv img (pos + k * esz) elt i1;
            elems (k + 1) il' in
      elems 0 il
  | Init_struct il, Tstruct (id, _) ->
      let co = composite cenv id in
      let rec fields ms il =
        match ms, il with
        | _, Init_nil -> ()
        | [], Init_cons _ -> fail "excess elements in struct initializer"
        | (m, (delta, bf)) :: ms', Init_cons (i1, il') ->
            init_member cenv img (pos + delta) m bf i1;
            fields ms' il' in
      fields (members_layout cenv id co) il
  | Init_union (f, i1), Tunion (id, _) ->
      let co = composite cenv id in
      begin match List.find_opt (fun (m, _) -> name_member m = f)
                    (members_layout cenv id co) with
      | Some (m, (delta, bf)) -> init_member cenv img (pos + delta) m bf i1
      | None -> fail "unknown union member %s" (extern_atom f)
      end
  | _ ->
      fail "initializer does not match the type of the object"

and init_member cenv img pos m bf i =
  match m, bf, i with
  | Member_plain (_, ty), Full, _ -> init cenv img pos ty i
  | Member_bitfield (_, sz, _, _, _, _), Bits (_, _, bpos, width), Init_single e ->
      (* converted as by assignment to the member, whose type as an lvalue is
         Ctypes.type_member (signed when narrower than its declared type) *)
      begin match Cop.sem_cast (eval cenv e) (typeof e) (type_member m) mem0 with
      | Some (Vint n) -> store_bitfield img pos sz bpos width n
      | _ -> fail "undefined cast"
      end
  | Member_bitfield _, _, _ -> fail "ill-formed bit-field initializer"
  | Member_plain _, Bits _, _ -> fail "ill-formed struct layout"

(* [transl_init cenv ty i]: the init_data list of an object of type [ty]
   initialized by [i]. *)
let transl_init cenv ty i =
  try
    let img = { size = Z.to_int (Ctypes.sizeof cenv ty); items = IM.empty } in
    init cenv img 0 ty i;
    Errors.OK (contents img)
  with Not_constant s -> Errors.Error (Errors.msg s)
