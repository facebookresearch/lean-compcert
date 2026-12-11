/- ********************************************************************-/
/-                                                                     -/
/-              The Compcert verified compiler                         -/
/-                                                                     -/
/-          Xavier Leroy, INRIA Paris-Rocquencourt                     -/
/-                                                                     -/
/-  Copyright Institut National de Recherche en Informatique et en     -/
/-  Automatique.  All rights reserved.  This file is distributed       -/
/-  under the terms of the GNU Lesser General Public License as        -/
/-  published by the Free Software Foundation, either version 2.1 of   -/
/-  the License, or  (at your option) any later version.               -/
/-  This file is also distributed under the terms of the               -/
/-  INRIA Non-Commercial License Agreement.                            -/
/-                                                                     -/
/- ********************************************************************-/

-- Lean port: Copyright (c) Meta Platforms, Inc. and affiliates.
-- Rocq: Require Import Coqlib Integers Floats.
-- Rocq: Require Import AST Values Memdata.
import CompCert.common.Memdata

-- Lean port of CompCert 3.17 common/Memtype.v; differences: see docs/mirror/ADAPTATIONS.md

namespace CompCert.Memtype

/-! This file defines the interface for the memory model that
  is used in the dynamic semantics of all the languages used in the compiler.
  It defines a type `mem` of memory states, the following 4 basic
  operations over memory states, and their properties:
- `load`: read a memory chunk at a given address;
- `store`: store a memory chunk at a given address;
- `alloc`: allocate a fresh memory block;
- `free`: invalidate a memory block. -/

open CompCert.Memdata
open CompCert.Coqlib (list_forall2 list_forall2_nil list_forall2_cons)
-- Lean: Rocq's `Require Import Values` names used by the statements below.
open CompCert.Values (Val.has_type Val.has_rettype Val.lessdef Val.inject meminj)

/-- Memory states are accessed by addresses `b, ofs`: pairs of a block
  identifier `b` and a byte offset `ofs` within that block.
  Each address is associated to permissions, also known as access rights.
  The following permissions are expressible:
- Freeable (exclusive access): all operations permitted
- Writable: load, store and pointer comparison operations are permitted,
  but freeing is not.
- Readable: only load and pointer comparison operations are permitted.
- Nonempty: valid, but only pointer comparisons are permitted.
- Empty: not yet allocated or previously freed; no operation permitted.

The first four cases are represented by the following type of permissions.
Being empty is represented by the absence of any permission. -/
inductive permission : Type where
  | Freeable : permission
  | Writable : permission
  | Readable : permission
  | Nonempty : permission
  deriving Repr, DecidableEq, Inhabited
export permission (Freeable Writable Readable Nonempty)

/-- In the list, each permission implies the other permissions further down the
    list.  We reflect this fact by the following order over permissions. -/
inductive perm_order : permission → permission → Prop where
  | perm_refl : ∀ p, perm_order p p
  | perm_F_any : ∀ p, perm_order Freeable p
  | perm_W_R : perm_order Writable Readable
  | perm_any_N : ∀ p, perm_order p Nonempty
export perm_order (perm_refl perm_F_any perm_W_R perm_any_N)

-- Rocq: Global Hint Constructors perm_order: mem.

theorem perm_order_trans :
    ∀ p1 p2 p3, perm_order p1 p2 → perm_order p2 p3 → perm_order p1 p3 := by
  intro p1 p2 p3 h1 h2
  cases h1 <;> cases h2 <;> constructor

/-- Each address has not one, but two permissions associated
  with it.  The first is the current permission.  It governs whether
  operations (load, store, free, etc) over this address succeed or
  not.  The other is the maximal permission.  It is always at least as
  strong as the current permission.  Once a block is allocated, the
  maximal permission of an address within this block can only
  decrease, as a result of `free` or `drop_perm` operations, or of
  external calls.  In contrast, the current permission of an address
  can be temporarily lowered by an external call, then raised again by
  another external call. -/
inductive perm_kind : Type where
  | Max : perm_kind
  | Cur : perm_kind
  deriving Repr, DecidableEq, Inhabited
export perm_kind (Max Cur)

-- Rocq: Module Type MEM.

-- Lean: Rocq's `Module Type MEM` is a structure whose fields are the `Parameter`s and `Axiom`s
-- of the module type, in Rocq order (CONVENTIONS §5). A `Definition`/`Fixpoint` of the module
-- type depends on the earlier parameters: it is a field followed by a Lean-only "pin" field
-- (`<name>_def`, or one field per equation for a `Fixpoint`) fixing its value.
-- Lean: the linter is off because the binder names of the `Parameter` types (Rocq's
-- `forall (m: mem) (lo hi: Z), ...`) are kept although they are not referenced.
set_option linter.unusedVariables false in
structure MEM : Type 1 where

  /-- The abstract type of memory states. -/
  mem : Type

  -- # Operations on memory states

  /-- `empty` is the initial memory state. -/
  empty : mem

  /-- `alloc m lo hi` allocates a fresh block of size `hi - lo` bytes.
    Valid offsets in this block are between `lo` included and `hi` excluded.
    These offsets are writable in the returned memory state.
    This block is not initialized: its contents are initially undefined.
    Returns a pair `(m', b)` of the updated memory state `m'` and
    the identifier `b` of the newly-allocated block.
    Note that `alloc` never fails: we are modeling an infinite memory. -/
  alloc : ∀ (m : mem) (lo hi : Int), mem × Values.block

  /-- `free m b lo hi` frees (deallocates) the range of offsets from `lo`
    included to `hi` excluded in block `b`.  Returns the updated memory
    state, or `None` if the freed addresses are not freeable. -/
  free : ∀ (m : mem) (b : Values.block) (lo hi : Int), Option mem

  /-- `load chunk m b ofs` reads a memory quantity `chunk` from
    addresses `b, ofs` to `b, ofs + size_chunk chunk - 1` in memory state
    `m`.  Returns the value read, or `None` if the accessed addresses
    are not readable. -/
  load : ∀ (chunk : AST.memory_chunk) (m : mem) (b : Values.block) (ofs : Int), Option Values.val

  /-- `store chunk m b ofs v` writes value `v` as memory quantity `chunk`
    from addresses `b, ofs` to `b, ofs + size_chunk chunk - 1` in memory state
    `m`.  Returns the updated memory state, or `None` if the accessed addresses
    are not writable. -/
  store : ∀ (chunk : AST.memory_chunk) (m : mem) (b : Values.block) (ofs : Int) (v : Values.val), Option mem

  /-- `loadv` and `storev` are variants of `load` and `store` where
    the address being accessed is passed as a value (of the `Vptr` kind). -/
  loadv : ∀ (chunk : AST.memory_chunk) (m : mem) (addr : Values.val), Option Values.val
  -- Lean: pins Rocq's `Definition loadv` (a structure cannot hold a definition).
  loadv_def : ∀ chunk m addr, loadv chunk m addr =
    match addr with
    | .Vptr b ofs => load chunk m b (Ptrofs.unsigned ofs)
    | _ => none

  storev : ∀ (chunk : AST.memory_chunk) (m : mem) (addr v : Values.val), Option mem
  -- Lean: pins Rocq's `Definition storev` (a structure cannot hold a definition).
  storev_def : ∀ chunk m addr v, storev chunk m addr v =
    match addr with
    | .Vptr b ofs => store chunk m b (Ptrofs.unsigned ofs) v
    | _ => none

  /-- `loadbytes m b ofs n` reads and returns the byte-level representation of
    the values contained at offsets `ofs` to `ofs + n - 1` within block `b`
    in memory state `m`.
    `None` is returned if the accessed addresses are not readable. -/
  loadbytes : ∀ (m : mem) (b : Values.block) (ofs n : Int), Option (List memval)

  /-- `storebytes m b ofs bytes` stores the given list of bytes `bytes`
    starting at location `(b, ofs)`.  Returns updated memory state
    or `None` if the accessed locations are not writable. -/
  storebytes : ∀ (m : mem) (b : Values.block) (ofs : Int) (bytes : List memval), Option mem

  /-- `free_list` frees all the given (block, lo, hi) triples. -/
  free_list : ∀ (m : mem) (l : List (Values.block × Int × Int)), Option mem
  -- Lean: pins Rocq's `Fixpoint free_list` by its two equations (a structure cannot hold a
  -- definition).
  free_list_nil : ∀ m, free_list m [] = some m
  -- Lean: pins Rocq's `Fixpoint free_list` (second equation).
  free_list_cons : ∀ m b lo hi l', free_list m ((b, lo, hi) :: l') =
    match free m b lo hi with
    | none => none
    | some m' => free_list m' l'

  /-- `drop_perm m b lo hi p` sets the permissions of the byte range
      `(b, lo) ... (b, hi - 1)` to `p`.  These bytes must have `Freeable` permissions
      in the initial memory state `m`.
      Returns updated memory state, or `None` if insufficient permissions. -/
  drop_perm : ∀ (m : mem) (b : Values.block) (lo hi : Int) (p : permission), Option mem

  -- # Permissions, block validity, access validity, and bounds

  /-- The next block of a memory state is the block identifier for the
    next allocation.  It increases by one at each allocation.
    Block identifiers below `nextblock` are said to be valid, meaning
    that they have been allocated previously.  Block identifiers above
    `nextblock` are fresh or invalid, i.e. not yet allocated.  Note that
    a block identifier remains valid after a `free` operation over this
    block. -/
  nextblock : mem → Values.block

  valid_block : ∀ (m : mem) (b : Values.block), Prop
  -- Lean: pins Rocq's `Definition valid_block` (a structure cannot hold a definition).
  valid_block_def : ∀ m b, valid_block m b = (b < nextblock m)

  valid_not_valid_diff :
    ∀ m b b', valid_block m b → ¬ (valid_block m b') → b ≠ b'

  /-- `perm m b ofs k p` holds if the address `b, ofs` in memory state `m`
    has permission `p`: one of freeable, writable, readable, and nonempty.
    If the address is empty, `perm m b ofs p` is false for all values of `p`.
    `k` is the kind of permission we are interested in: either the current
    permissions or the maximal permissions. -/
  perm : ∀ (m : mem) (b : Values.block) (ofs : Int) (k : perm_kind) (p : permission), Prop

  /-- Logical implications between permissions -/
  perm_implies :
    ∀ m b ofs k p1 p2, perm m b ofs k p1 → perm_order p1 p2 → perm m b ofs k p2

  /-- The current permission is always less than or equal to the maximal permission. -/
  perm_cur_max :
    ∀ m b ofs p, perm m b ofs Cur p → perm m b ofs Max p
  perm_cur :
    ∀ m b ofs k p, perm m b ofs Cur p → perm m b ofs k p
  perm_max :
    ∀ m b ofs k p, perm m b ofs k p → perm m b ofs Max p

  /-- Having a (nonempty) permission implies that the block is valid.
    In other words, invalid blocks, not yet allocated, are all empty. -/
  perm_valid_block :
    ∀ m b ofs k p, perm m b ofs k p → valid_block m b

  /- Unused?
  (** The `Mem.perm` predicate is decidable. *)
  Axiom perm_dec:
    forall m b ofs k p, {perm m b ofs k p} + {~ perm m b ofs k p}.
  -/

  /-- `range_perm m b lo hi p` holds iff the addresses `b, lo` to `b, hi-1`
    all have permission `p` of kind `k`. -/
  range_perm : ∀ (m : mem) (b : Values.block) (lo hi : Int) (k : perm_kind) (p : permission), Prop
  -- Lean: pins Rocq's `Definition range_perm` (a structure cannot hold a definition).
  range_perm_def : ∀ m b lo hi k p, range_perm m b lo hi k p =
    ∀ ofs, lo ≤ ofs ∧ ofs < hi → perm m b ofs k p

  range_perm_implies :
    ∀ m b lo hi k p1 p2,
    range_perm m b lo hi k p1 → perm_order p1 p2 → range_perm m b lo hi k p2

  /-- An access to a memory quantity `chunk` at address `b, ofs` with
    permission `p` is valid in `m` if the accessed addresses all have
    current permission `p` and moreover the offset is properly aligned. -/
  valid_access : ∀ (m : mem) (chunk : AST.memory_chunk) (b : Values.block) (ofs : Int) (p : permission), Prop
  -- Lean: pins Rocq's `Definition valid_access` (a structure cannot hold a definition).
  valid_access_def : ∀ m chunk b ofs p, valid_access m chunk b ofs p =
    (range_perm m b ofs (ofs + size_chunk chunk) Cur p
    ∧ (align_chunk chunk ∣ ofs))

  valid_access_implies :
    ∀ m chunk b ofs p1 p2,
    valid_access m chunk b ofs p1 → perm_order p1 p2 →
    valid_access m chunk b ofs p2

  valid_access_valid_block :
    ∀ m chunk b ofs,
    valid_access m chunk b ofs Nonempty →
    valid_block m b

  valid_access_perm :
    ∀ m chunk b ofs k p,
    valid_access m chunk b ofs p →
    perm m b ofs k p

  /-- `valid_pointer m b ofs` returns `true` if the address `b, ofs`
    is nonempty in `m` and `false` if it is empty. -/
  valid_pointer : ∀ (m : mem) (b : Values.block) (ofs : Int), Bool

  valid_pointer_nonempty_perm :
    ∀ m b ofs,
    valid_pointer m b ofs = true ↔ perm m b ofs Cur Nonempty
  valid_pointer_valid_access :
    ∀ m b ofs,
    valid_pointer m b ofs = true ↔ valid_access m .Mint8unsigned b ofs Nonempty

  /-- C allows pointers one past the last element of an array.  These are not
    valid according to the previously defined `valid_pointer`. The property
    `weak_valid_pointer m b ofs` holds if address `b, ofs` is a valid pointer
    in `m`, or a pointer one past a valid block in `m`. -/
  weak_valid_pointer : ∀ (m : mem) (b : Values.block) (ofs : Int), Bool
  -- Lean: pins Rocq's `Definition weak_valid_pointer` (a structure cannot hold a definition).
  weak_valid_pointer_def : ∀ m b ofs, weak_valid_pointer m b ofs =
    (valid_pointer m b ofs || valid_pointer m b (ofs - 1))

  weak_valid_pointer_spec :
    ∀ m b ofs,
    weak_valid_pointer m b ofs = true ↔
      valid_pointer m b ofs = true ∨ valid_pointer m b (ofs - 1) = true
  valid_pointer_implies :
    ∀ m b ofs,
    valid_pointer m b ofs = true → weak_valid_pointer m b ofs = true

  -- # Properties of the memory operations

  -- ## Properties of the initial memory state.

  nextblock_empty : nextblock empty = 1
  perm_empty : ∀ b ofs k p, ¬ perm empty b ofs k p
  valid_access_empty :
    ∀ chunk b ofs p, ¬ valid_access empty chunk b ofs p

  -- ## Properties of `load`.

  /-- A load succeeds if and only if the access is valid for reading -/
  valid_access_load :
    ∀ m chunk b ofs,
    valid_access m chunk b ofs Readable →
    ∃ v, load chunk m b ofs = some v
  load_valid_access :
    ∀ m chunk b ofs v,
    load chunk m b ofs = some v →
    valid_access m chunk b ofs Readable

  /-- The value returned by `load` belongs to the type of the memory quantity
    accessed: `Vundef`, `Vint` or `Vptr` for an integer quantity,
    `Vundef` or `Vfloat` for a float quantity. -/
  load_type :
    ∀ m chunk b ofs v,
    load chunk m b ofs = some v →
    Val.has_type v (AST.type_of_chunk chunk)

  load_xtype :
    ∀ m chunk b ofs v,
    load chunk m b ofs = some v →
    Val.has_rettype v (AST.xtype_of_chunk chunk)

  /-- For a small integer or float type, the value returned by `load`
    is invariant under the corresponding cast. -/
  load_cast :
    ∀ m chunk b ofs v,
    load chunk m b ofs = some v →
    match chunk with
    | .Mbool => v = Values.Val.norm_bool v
    | .Mint8signed => v = Values.Val.sign_ext 8 v
    | .Mint8unsigned => v = Values.Val.zero_ext 8 v
    | .Mint16signed => v = Values.Val.sign_ext 16 v
    | .Mint16unsigned => v = Values.Val.zero_ext 16 v
    | _ => True

  load_bool_int8_unsigned :
    ∀ m b ofs,
    load .Mbool m b ofs = Option.map Values.Val.norm_bool (load .Mint8unsigned m b ofs)

  load_int8_signed_unsigned :
    ∀ m b ofs,
    load .Mint8signed m b ofs = Option.map (Values.Val.sign_ext 8) (load .Mint8unsigned m b ofs)

  load_int16_signed_unsigned :
    ∀ m b ofs,
    load .Mint16signed m b ofs = Option.map (Values.Val.sign_ext 16) (load .Mint16unsigned m b ofs)

  -- ## Properties of `loadbytes`.

  /-- `loadbytes` succeeds if and only if we have read permissions on the accessed
      memory area. -/
  range_perm_loadbytes :
    ∀ m b ofs len,
    range_perm m b ofs (ofs + len) Cur Readable →
    ∃ bytes, loadbytes m b ofs len = some bytes
  loadbytes_range_perm :
    ∀ m b ofs len bytes,
    loadbytes m b ofs len = some bytes →
    range_perm m b ofs (ofs + len) Cur Readable

  /-- If `loadbytes` succeeds, the corresponding `load` succeeds and
    returns a value that is determined by the
    bytes read by `loadbytes`. -/
  loadbytes_load :
    ∀ chunk m b ofs bytes,
    loadbytes m b ofs (size_chunk chunk) = some bytes →
    (align_chunk chunk ∣ ofs) →
    load chunk m b ofs = some (decode_val chunk bytes)

  /-- Conversely, if `load` returns a value, the corresponding
    `loadbytes` succeeds and returns a list of bytes which decodes into the
    result of `load`. -/
  load_loadbytes :
    ∀ chunk m b ofs v,
    load chunk m b ofs = some v →
    ∃ bytes, loadbytes m b ofs (size_chunk chunk) = some bytes
               ∧ v = decode_val chunk bytes

  /-- `loadbytes` returns a list of length `n` (the number of bytes read). -/
  loadbytes_length :
    ∀ m b ofs n bytes,
    loadbytes m b ofs n = some bytes →
    bytes.length = n.toNat

  loadbytes_empty :
    ∀ m b ofs n,
    n ≤ 0 → loadbytes m b ofs n = some []

  /-- Composing or decomposing `loadbytes` operations at adjacent addresses. -/
  loadbytes_concat :
    ∀ m b ofs n1 n2 bytes1 bytes2,
    loadbytes m b ofs n1 = some bytes1 →
    loadbytes m b (ofs + n1) n2 = some bytes2 →
    n1 ≥ 0 → n2 ≥ 0 →
    loadbytes m b ofs (n1 + n2) = some (bytes1 ++ bytes2)
  loadbytes_split :
    ∀ m b ofs n1 n2 bytes,
    loadbytes m b ofs (n1 + n2) = some bytes →
    n1 ≥ 0 → n2 ≥ 0 →
    ∃ bytes1, ∃ bytes2,
       loadbytes m b ofs n1 = some bytes1
    ∧ loadbytes m b (ofs + n1) n2 = some bytes2
    ∧ bytes = bytes1 ++ bytes2

  -- ## Properties of `store`.

  /-- `store` preserves block validity, permissions, access validity, and bounds.
    Moreover, a `store` succeeds if and only if the corresponding access
    is valid for writing. -/
  nextblock_store :
    ∀ chunk m1 b ofs v m2, store chunk m1 b ofs v = some m2 →
    nextblock m2 = nextblock m1
  store_valid_block_1 :
    ∀ chunk m1 b ofs v m2, store chunk m1 b ofs v = some m2 →
    ∀ b', valid_block m1 b' → valid_block m2 b'
  store_valid_block_2 :
    ∀ chunk m1 b ofs v m2, store chunk m1 b ofs v = some m2 →
    ∀ b', valid_block m2 b' → valid_block m1 b'

  perm_store_1 :
    ∀ chunk m1 b ofs v m2, store chunk m1 b ofs v = some m2 →
    ∀ b' ofs' k p, perm m1 b' ofs' k p → perm m2 b' ofs' k p
  perm_store_2 :
    ∀ chunk m1 b ofs v m2, store chunk m1 b ofs v = some m2 →
    ∀ b' ofs' k p, perm m2 b' ofs' k p → perm m1 b' ofs' k p

  valid_access_store :
    ∀ m1 chunk b ofs v,
    valid_access m1 chunk b ofs Writable →
    { m2 : mem // store chunk m1 b ofs v = some m2 }
  store_valid_access_1 :
    ∀ chunk m1 b ofs v m2, store chunk m1 b ofs v = some m2 →
    ∀ chunk' b' ofs' p,
    valid_access m1 chunk' b' ofs' p → valid_access m2 chunk' b' ofs' p
  store_valid_access_2 :
    ∀ chunk m1 b ofs v m2, store chunk m1 b ofs v = some m2 →
    ∀ chunk' b' ofs' p,
    valid_access m2 chunk' b' ofs' p → valid_access m1 chunk' b' ofs' p
  store_valid_access_3 :
    ∀ chunk m1 b ofs v m2, store chunk m1 b ofs v = some m2 →
    valid_access m1 chunk b ofs Writable

  /-- Load-store properties. -/
  load_store_similar :
    ∀ chunk m1 b ofs v m2, store chunk m1 b ofs v = some m2 →
    ∀ chunk',
    size_chunk chunk' = size_chunk chunk →
    align_chunk chunk' ≤ align_chunk chunk →
    ∃ v', load chunk' m2 b ofs = some v' ∧ decode_encode_val v chunk chunk' v'

  load_store_same :
    ∀ chunk m1 b ofs v m2, store chunk m1 b ofs v = some m2 →
    load chunk m2 b ofs = some (Values.Val.load_result chunk v)

  load_store_other :
    ∀ chunk m1 b ofs v m2, store chunk m1 b ofs v = some m2 →
    ∀ chunk' b' ofs',
    b' ≠ b
    ∨ ofs' + size_chunk chunk' ≤ ofs
    ∨ ofs + size_chunk chunk ≤ ofs' →
    load chunk' m2 b' ofs' = load chunk' m1 b' ofs'

  /-- Integrity of pointer values. -/
  compat_pointer_chunks : ∀ (chunk1 chunk2 : AST.memory_chunk), Prop
  -- Lean: pins Rocq's `Definition compat_pointer_chunks` (a structure cannot hold a
  -- definition); Rocq's nested or-patterns `(Mint32 | Many32), (Mint32 | Many32)` are spelled
  -- out as top-level alternatives.
  compat_pointer_chunks_def : ∀ chunk1 chunk2, compat_pointer_chunks chunk1 chunk2 =
    match chunk1, chunk2 with
    | .Mint32, .Mint32 | .Mint32, .Many32 | .Many32, .Mint32 | .Many32, .Many32 => True
    | .Mint64, .Mint64 | .Mint64, .Many64 | .Many64, .Mint64 | .Many64, .Many64 => True
    | _, _ => False

  load_store_pointer_overlap :
    ∀ chunk m1 b ofs v_b v_o m2 chunk' ofs' v,
    store chunk m1 b ofs (.Vptr v_b v_o) = some m2 →
    load chunk' m2 b ofs' = some v →
    ofs' ≠ ofs →
    ofs' + size_chunk chunk' > ofs →
    ofs + size_chunk chunk > ofs' →
    v = .Vundef
  load_store_pointer_mismatch :
    ∀ chunk m1 b ofs v_b v_o m2 chunk' v,
    store chunk m1 b ofs (.Vptr v_b v_o) = some m2 →
    load chunk' m2 b ofs = some v →
    ¬ compat_pointer_chunks chunk chunk' →
    v = .Vundef
  load_pointer_store :
    ∀ chunk m1 b ofs v m2 chunk' b' ofs' v_b v_o,
    store chunk m1 b ofs v = some m2 →
    load chunk' m2 b' ofs' = some (.Vptr v_b v_o) →
    (v = .Vptr v_b v_o ∧ compat_pointer_chunks chunk chunk' ∧ b' = b ∧ ofs' = ofs)
    ∨ (b' ≠ b ∨ ofs' + size_chunk chunk' ≤ ofs ∨ ofs + size_chunk chunk ≤ ofs')

  /-- Load-store properties for `loadbytes`. -/
  loadbytes_store_same :
    ∀ chunk m1 b ofs v m2, store chunk m1 b ofs v = some m2 →
    loadbytes m2 b ofs (size_chunk chunk) = some (encode_val chunk v)
  loadbytes_store_other :
    ∀ chunk m1 b ofs v m2, store chunk m1 b ofs v = some m2 →
    ∀ b' ofs' n,
    b' ≠ b ∨ n ≤ 0 ∨ ofs' + n ≤ ofs ∨ ofs + size_chunk chunk ≤ ofs' →
    loadbytes m2 b' ofs' n = loadbytes m1 b' ofs' n

  /-- `store` is insensitive to the signedness or the high bits of
    small integer quantities. -/
  store_bool_unsigned_8 :
    ∀ m b ofs v,
    store .Mbool m b ofs v = store .Mint8unsigned m b ofs v
  store_signed_unsigned_8 :
    ∀ m b ofs v,
    store .Mint8signed m b ofs v = store .Mint8unsigned m b ofs v
  store_signed_unsigned_16 :
    ∀ m b ofs v,
    store .Mint16signed m b ofs v = store .Mint16unsigned m b ofs v
  store_int8_zero_ext :
    ∀ m b ofs n,
    store .Mint8unsigned m b ofs (.Vint (Wrd.zero_ext 8 n)) =
    store .Mint8unsigned m b ofs (.Vint n)
  store_int8_sign_ext :
    ∀ m b ofs n,
    store .Mint8signed m b ofs (.Vint (Wrd.sign_ext 8 n)) =
    store .Mint8signed m b ofs (.Vint n)
  store_int16_zero_ext :
    ∀ m b ofs n,
    store .Mint16unsigned m b ofs (.Vint (Wrd.zero_ext 16 n)) =
    store .Mint16unsigned m b ofs (.Vint n)
  store_int16_sign_ext :
    ∀ m b ofs n,
    store .Mint16signed m b ofs (.Vint (Wrd.sign_ext 16 n)) =
    store .Mint16signed m b ofs (.Vint n)

  -- ## Properties of `storebytes`.

  /-- `storebytes` preserves block validity, permissions, access validity, and bounds.
    Moreover, a `storebytes` succeeds if and only if we have write permissions
    on the addressed memory area. -/
  range_perm_storebytes :
    ∀ m1 b ofs bytes,
    range_perm m1 b ofs (ofs + (bytes.length : Int)) Cur Writable →
    { m2 : mem // storebytes m1 b ofs bytes = some m2 }
  storebytes_range_perm :
    ∀ m1 b ofs bytes m2, storebytes m1 b ofs bytes = some m2 →
    range_perm m1 b ofs (ofs + (bytes.length : Int)) Cur Writable
  perm_storebytes_1 :
    ∀ m1 b ofs bytes m2, storebytes m1 b ofs bytes = some m2 →
    ∀ b' ofs' k p, perm m1 b' ofs' k p → perm m2 b' ofs' k p
  perm_storebytes_2 :
    ∀ m1 b ofs bytes m2, storebytes m1 b ofs bytes = some m2 →
    ∀ b' ofs' k p, perm m2 b' ofs' k p → perm m1 b' ofs' k p
  storebytes_valid_access_1 :
    ∀ m1 b ofs bytes m2, storebytes m1 b ofs bytes = some m2 →
    ∀ chunk' b' ofs' p,
    valid_access m1 chunk' b' ofs' p → valid_access m2 chunk' b' ofs' p
  storebytes_valid_access_2 :
    ∀ m1 b ofs bytes m2, storebytes m1 b ofs bytes = some m2 →
    ∀ chunk' b' ofs' p,
    valid_access m2 chunk' b' ofs' p → valid_access m1 chunk' b' ofs' p
  nextblock_storebytes :
    ∀ m1 b ofs bytes m2, storebytes m1 b ofs bytes = some m2 →
    nextblock m2 = nextblock m1
  storebytes_valid_block_1 :
    ∀ m1 b ofs bytes m2, storebytes m1 b ofs bytes = some m2 →
    ∀ b', valid_block m1 b' → valid_block m2 b'
  storebytes_valid_block_2 :
    ∀ m1 b ofs bytes m2, storebytes m1 b ofs bytes = some m2 →
    ∀ b', valid_block m2 b' → valid_block m1 b'

  /-- Connections between `store` and `storebytes`. -/
  storebytes_store :
    ∀ m1 b ofs chunk v m2,
    storebytes m1 b ofs (encode_val chunk v) = some m2 →
    (align_chunk chunk ∣ ofs) →
    store chunk m1 b ofs v = some m2

  store_storebytes :
    ∀ m1 b ofs chunk v m2,
    store chunk m1 b ofs v = some m2 →
    storebytes m1 b ofs (encode_val chunk v) = some m2

  /-- Load-store properties. -/
  loadbytes_storebytes_same :
    ∀ m1 b ofs bytes m2, storebytes m1 b ofs bytes = some m2 →
    loadbytes m2 b ofs (bytes.length : Int) = some bytes
  loadbytes_storebytes_other :
    ∀ m1 b ofs bytes m2, storebytes m1 b ofs bytes = some m2 →
    ∀ b' ofs' len,
    len ≥ 0 →
    b' ≠ b
    ∨ ofs' + len ≤ ofs
    ∨ ofs + (bytes.length : Int) ≤ ofs' →
    loadbytes m2 b' ofs' len = loadbytes m1 b' ofs' len
  load_storebytes_other :
    ∀ m1 b ofs bytes m2, storebytes m1 b ofs bytes = some m2 →
    ∀ chunk b' ofs',
    b' ≠ b
    ∨ ofs' + size_chunk chunk ≤ ofs
    ∨ ofs + (bytes.length : Int) ≤ ofs' →
    load chunk m2 b' ofs' = load chunk m1 b' ofs'

  /-- Composing or decomposing `storebytes` operations at adjacent addresses. -/
  storebytes_concat :
    ∀ m b ofs bytes1 m1 bytes2 m2,
    storebytes m b ofs bytes1 = some m1 →
    storebytes m1 b (ofs + (bytes1.length : Int)) bytes2 = some m2 →
    storebytes m b ofs (bytes1 ++ bytes2) = some m2
  storebytes_split :
    ∀ m b ofs bytes1 bytes2 m2,
    storebytes m b ofs (bytes1 ++ bytes2) = some m2 →
    ∃ m1,
       storebytes m b ofs bytes1 = some m1
    ∧ storebytes m1 b (ofs + (bytes1.length : Int)) bytes2 = some m2

  -- ## Properties of `alloc`.

  /-- The identifier of the freshly allocated block is the next block
    of the initial memory state. -/
  alloc_result :
    ∀ m1 lo hi m2 b, alloc m1 lo hi = (m2, b) →
    b = nextblock m1

  /-- Effect of `alloc` on block validity. -/
  nextblock_alloc :
    ∀ m1 lo hi m2 b, alloc m1 lo hi = (m2, b) →
    nextblock m2 = nextblock m1 + 1

  valid_block_alloc :
    ∀ m1 lo hi m2 b, alloc m1 lo hi = (m2, b) →
    ∀ b', valid_block m1 b' → valid_block m2 b'
  fresh_block_alloc :
    ∀ m1 lo hi m2 b, alloc m1 lo hi = (m2, b) →
    ¬ (valid_block m1 b)
  valid_new_block :
    ∀ m1 lo hi m2 b, alloc m1 lo hi = (m2, b) →
    valid_block m2 b
  valid_block_alloc_inv :
    ∀ m1 lo hi m2 b, alloc m1 lo hi = (m2, b) →
    ∀ b', valid_block m2 b' → b' = b ∨ valid_block m1 b'

  /-- Effect of `alloc` on permissions. -/
  perm_alloc_1 :
    ∀ m1 lo hi m2 b, alloc m1 lo hi = (m2, b) →
    ∀ b' ofs k p, perm m1 b' ofs k p → perm m2 b' ofs k p
  perm_alloc_2 :
    ∀ m1 lo hi m2 b, alloc m1 lo hi = (m2, b) →
    ∀ ofs k, lo ≤ ofs ∧ ofs < hi → perm m2 b ofs k Freeable
  perm_alloc_3 :
    ∀ m1 lo hi m2 b, alloc m1 lo hi = (m2, b) →
    ∀ ofs k p, perm m2 b ofs k p → lo ≤ ofs ∧ ofs < hi
  perm_alloc_4 :
    ∀ m1 lo hi m2 b, alloc m1 lo hi = (m2, b) →
    ∀ b' ofs k p, perm m2 b' ofs k p → b' ≠ b → perm m1 b' ofs k p
  perm_alloc_inv :
    ∀ m1 lo hi m2 b, alloc m1 lo hi = (m2, b) →
    ∀ b' ofs k p,
    perm m2 b' ofs k p →
    if b' = b then lo ≤ ofs ∧ ofs < hi else perm m1 b' ofs k p

  /-- Effect of `alloc` on access validity. -/
  valid_access_alloc_other :
    ∀ m1 lo hi m2 b, alloc m1 lo hi = (m2, b) →
    ∀ chunk b' ofs p,
    valid_access m1 chunk b' ofs p →
    valid_access m2 chunk b' ofs p
  valid_access_alloc_same :
    ∀ m1 lo hi m2 b, alloc m1 lo hi = (m2, b) →
    ∀ chunk ofs,
    lo ≤ ofs → ofs + size_chunk chunk ≤ hi → (align_chunk chunk ∣ ofs) →
    valid_access m2 chunk b ofs Freeable
  valid_access_alloc_inv :
    ∀ m1 lo hi m2 b, alloc m1 lo hi = (m2, b) →
    ∀ chunk b' ofs p,
    valid_access m2 chunk b' ofs p →
    if b' = b
    then lo ≤ ofs ∧ ofs + size_chunk chunk ≤ hi ∧ (align_chunk chunk ∣ ofs)
    else valid_access m1 chunk b' ofs p

  /-- Load-alloc properties. -/
  load_alloc_unchanged :
    ∀ m1 lo hi m2 b, alloc m1 lo hi = (m2, b) →
    ∀ chunk b' ofs,
    valid_block m1 b' →
    load chunk m2 b' ofs = load chunk m1 b' ofs
  load_alloc_other :
    ∀ m1 lo hi m2 b, alloc m1 lo hi = (m2, b) →
    ∀ chunk b' ofs v,
    load chunk m1 b' ofs = some v →
    load chunk m2 b' ofs = some v
  load_alloc_same :
    ∀ m1 lo hi m2 b, alloc m1 lo hi = (m2, b) →
    ∀ chunk ofs v,
    load chunk m2 b ofs = some v →
    v = .Vundef
  load_alloc_same' :
    ∀ m1 lo hi m2 b, alloc m1 lo hi = (m2, b) →
    ∀ chunk ofs,
    lo ≤ ofs → ofs + size_chunk chunk ≤ hi → (align_chunk chunk ∣ ofs) →
    load chunk m2 b ofs = some .Vundef

  -- ## Properties of `free`.

  /-- `free` succeeds if and only if the correspond range of addresses
    has `Freeable` current permission. -/
  range_perm_free :
    ∀ m1 b lo hi,
    range_perm m1 b lo hi Cur Freeable →
    { m2 : mem // free m1 b lo hi = some m2 }
  free_range_perm :
    ∀ m1 bf lo hi m2, free m1 bf lo hi = some m2 →
    range_perm m1 bf lo hi Cur Freeable

  /-- Block validity is preserved by `free`. -/
  nextblock_free :
    ∀ m1 bf lo hi m2, free m1 bf lo hi = some m2 →
    nextblock m2 = nextblock m1
  valid_block_free_1 :
    ∀ m1 bf lo hi m2, free m1 bf lo hi = some m2 →
    ∀ b, valid_block m1 b → valid_block m2 b
  valid_block_free_2 :
    ∀ m1 bf lo hi m2, free m1 bf lo hi = some m2 →
    ∀ b, valid_block m2 b → valid_block m1 b

  /-- Effect of `free` on permissions. -/
  perm_free_1 :
    ∀ m1 bf lo hi m2, free m1 bf lo hi = some m2 →
    ∀ b ofs k p,
    b ≠ bf ∨ ofs < lo ∨ hi ≤ ofs →
    perm m1 b ofs k p →
    perm m2 b ofs k p
  perm_free_2 :
    ∀ m1 bf lo hi m2, free m1 bf lo hi = some m2 →
    ∀ ofs k p, lo ≤ ofs ∧ ofs < hi → ¬ perm m2 bf ofs k p
  perm_free_3 :
    ∀ m1 bf lo hi m2, free m1 bf lo hi = some m2 →
    ∀ b ofs k p,
    perm m2 b ofs k p → perm m1 b ofs k p

  /-- Effect of `free` on access validity. -/
  valid_access_free_1 :
    ∀ m1 bf lo hi m2, free m1 bf lo hi = some m2 →
    ∀ chunk b ofs p,
    valid_access m1 chunk b ofs p →
    b ≠ bf ∨ lo ≥ hi ∨ ofs + size_chunk chunk ≤ lo ∨ hi ≤ ofs →
    valid_access m2 chunk b ofs p
  valid_access_free_2 :
    ∀ m1 bf lo hi m2, free m1 bf lo hi = some m2 →
    ∀ chunk ofs p,
    lo < hi → ofs + size_chunk chunk > lo → ofs < hi →
    ¬ (valid_access m2 chunk bf ofs p)
  valid_access_free_inv_1 :
    ∀ m1 bf lo hi m2, free m1 bf lo hi = some m2 →
    ∀ chunk b ofs p,
    valid_access m2 chunk b ofs p →
    valid_access m1 chunk b ofs p
  valid_access_free_inv_2 :
    ∀ m1 bf lo hi m2, free m1 bf lo hi = some m2 →
    ∀ chunk ofs p,
    valid_access m2 chunk bf ofs p →
    lo ≥ hi ∨ ofs + size_chunk chunk ≤ lo ∨ hi ≤ ofs

  /-- Load-free properties -/
  load_free :
    ∀ m1 bf lo hi m2, free m1 bf lo hi = some m2 →
    ∀ chunk b ofs,
    b ≠ bf ∨ lo ≥ hi ∨ ofs + size_chunk chunk ≤ lo ∨ hi ≤ ofs →
    load chunk m2 b ofs = load chunk m1 b ofs

  -- ## Properties of `drop_perm`.

  nextblock_drop :
    ∀ m b lo hi p m', drop_perm m b lo hi p = some m' →
    nextblock m' = nextblock m
  drop_perm_valid_block_1 :
    ∀ m b lo hi p m', drop_perm m b lo hi p = some m' →
    ∀ b', valid_block m b' → valid_block m' b'
  drop_perm_valid_block_2 :
    ∀ m b lo hi p m', drop_perm m b lo hi p = some m' →
    ∀ b', valid_block m' b' → valid_block m b'

  range_perm_drop_1 :
    ∀ m b lo hi p m', drop_perm m b lo hi p = some m' →
    range_perm m b lo hi Cur Freeable
  range_perm_drop_2 :
    ∀ m b lo hi p,
    range_perm m b lo hi Cur Freeable → { m' : mem // drop_perm m b lo hi p = some m' }

  perm_drop_1 :
    ∀ m b lo hi p m', drop_perm m b lo hi p = some m' →
    ∀ ofs k, lo ≤ ofs ∧ ofs < hi → perm m' b ofs k p
  perm_drop_2 :
    ∀ m b lo hi p m', drop_perm m b lo hi p = some m' →
    ∀ ofs k p', lo ≤ ofs ∧ ofs < hi → perm m' b ofs k p' → perm_order p p'
  perm_drop_3 :
    ∀ m b lo hi p m', drop_perm m b lo hi p = some m' →
    ∀ b' ofs k p', b' ≠ b ∨ ofs < lo ∨ hi ≤ ofs → perm m b' ofs k p' → perm m' b' ofs k p'
  perm_drop_4 :
    ∀ m b lo hi p m', drop_perm m b lo hi p = some m' →
    ∀ b' ofs k p', perm m' b' ofs k p' → perm m b' ofs k p'

  load_drop :
    ∀ m b lo hi p m', drop_perm m b lo hi p = some m' →
    ∀ chunk b' ofs,
    b' ≠ b ∨ ofs + size_chunk chunk ≤ lo ∨ hi ≤ ofs ∨ perm_order p Readable →
    load chunk m' b' ofs = load chunk m b' ofs

  -- # Relating two memory states.

  -- ## Memory extensions

  /-- A store `m2` extends a store `m1` if `m2` can be obtained from `m1`
    by relaxing the permissions of `m1` (for instance, allocating larger
    blocks) and replacing some of the `Vundef` values stored in `m1` by
    more defined values stored in `m2` at the same addresses. -/
  -- Lean: `extends` is a Lean keyword, hence the French quotes (same name).
  «extends» : mem → mem → Prop

  extends_refl :
    ∀ m, «extends» m m

  load_extends :
    ∀ chunk m1 m2 b ofs v1,
    «extends» m1 m2 →
    load chunk m1 b ofs = some v1 →
    ∃ v2, load chunk m2 b ofs = some v2 ∧ Val.lessdef v1 v2

  loadv_extends :
    ∀ chunk m1 m2 addr1 addr2 v1,
    «extends» m1 m2 →
    loadv chunk m1 addr1 = some v1 →
    Val.lessdef addr1 addr2 →
    ∃ v2, loadv chunk m2 addr2 = some v2 ∧ Val.lessdef v1 v2

  loadbytes_extends :
    ∀ m1 m2 b ofs len bytes1,
    «extends» m1 m2 →
    loadbytes m1 b ofs len = some bytes1 →
    ∃ bytes2, loadbytes m2 b ofs len = some bytes2
                ∧ list_forall2 memval_lessdef bytes1 bytes2

  store_within_extends :
    ∀ chunk m1 m2 b ofs v1 m1' v2,
    «extends» m1 m2 →
    store chunk m1 b ofs v1 = some m1' →
    Val.lessdef v1 v2 →
    ∃ m2',
       store chunk m2 b ofs v2 = some m2'
    ∧ «extends» m1' m2'

  store_outside_extends :
    ∀ chunk m1 m2 b ofs v m2',
    «extends» m1 m2 →
    store chunk m2 b ofs v = some m2' →
    (∀ ofs', perm m1 b ofs' Cur Readable → ofs ≤ ofs' ∧ ofs' < ofs + size_chunk chunk → False) →
    «extends» m1 m2'

  storev_extends :
    ∀ chunk m1 m2 addr1 v1 m1' addr2 v2,
    «extends» m1 m2 →
    storev chunk m1 addr1 v1 = some m1' →
    Val.lessdef addr1 addr2 →
    Val.lessdef v1 v2 →
    ∃ m2',
       storev chunk m2 addr2 v2 = some m2'
    ∧ «extends» m1' m2'

  storebytes_within_extends :
    ∀ m1 m2 b ofs bytes1 m1' bytes2,
    «extends» m1 m2 →
    storebytes m1 b ofs bytes1 = some m1' →
    list_forall2 memval_lessdef bytes1 bytes2 →
    ∃ m2',
       storebytes m2 b ofs bytes2 = some m2'
    ∧ «extends» m1' m2'

  storebytes_outside_extends :
    ∀ m1 m2 b ofs bytes2 m2',
    «extends» m1 m2 →
    storebytes m2 b ofs bytes2 = some m2' →
    (∀ ofs', perm m1 b ofs' Cur Readable →
      ofs ≤ ofs' ∧ ofs' < ofs + (bytes2.length : Int) → False) →
    «extends» m1 m2'

  alloc_extends :
    ∀ m1 m2 lo1 hi1 b m1' lo2 hi2,
    «extends» m1 m2 →
    alloc m1 lo1 hi1 = (m1', b) →
    lo2 ≤ lo1 → hi1 ≤ hi2 →
    ∃ m2',
       alloc m2 lo2 hi2 = (m2', b)
    ∧ «extends» m1' m2'

  free_left_extends :
    ∀ m1 m2 b lo hi m1',
    «extends» m1 m2 →
    free m1 b lo hi = some m1' →
    «extends» m1' m2

  free_right_extends :
    ∀ m1 m2 b lo hi m2',
    «extends» m1 m2 →
    free m2 b lo hi = some m2' →
    (∀ ofs k p, perm m1 b ofs k p → lo ≤ ofs ∧ ofs < hi → False) →
    «extends» m1 m2'

  free_parallel_extends :
    ∀ m1 m2 b lo hi m1',
    «extends» m1 m2 →
    free m1 b lo hi = some m1' →
    ∃ m2',
       free m2 b lo hi = some m2'
    ∧ «extends» m1' m2'

  valid_block_extends :
    ∀ m1 m2 b,
    «extends» m1 m2 →
    (valid_block m1 b ↔ valid_block m2 b)
  perm_extends :
    ∀ m1 m2 b ofs k p,
    «extends» m1 m2 → perm m1 b ofs k p → perm m2 b ofs k p
  valid_access_extends :
    ∀ m1 m2 chunk b ofs p,
    «extends» m1 m2 → valid_access m1 chunk b ofs p → valid_access m2 chunk b ofs p
  valid_pointer_extends :
    ∀ m1 m2 b ofs,
    «extends» m1 m2 → valid_pointer m1 b ofs = true → valid_pointer m2 b ofs = true
  weak_valid_pointer_extends :
    ∀ m1 m2 b ofs,
    «extends» m1 m2 →
    weak_valid_pointer m1 b ofs = true → weak_valid_pointer m2 b ofs = true

  -- # Memory injections

  /-- A memory injection `f` is a function from addresses to either `None`
    or `Some` of an address and an offset.  It defines a correspondence
    between the blocks of two memory states `m1` and `m2`:
  - if `f b = None`, the block `b` of `m1` has no equivalent in `m2`;
  - if `f b = Some(b', ofs)`, the block `b` of `m2` corresponds to
    a sub-block at offset `ofs` of the block `b'` in `m2`.

  A memory injection `f` defines a relation `Val.inject` between values
  that is the identity for integer and float values, and relocates pointer
  values as prescribed by `f`.  (See module `Values`.)

  Likewise, a memory injection `f` defines a relation between memory states
  that we now axiomatize. -/
  inject : meminj → mem → mem → Prop

  valid_block_inject_1 :
    ∀ f m1 m2 b1 b2 delta,
    f b1 = some (b2, delta) →
    inject f m1 m2 →
    valid_block m1 b1

  valid_block_inject_2 :
    ∀ f m1 m2 b1 b2 delta,
    f b1 = some (b2, delta) →
    inject f m1 m2 →
    valid_block m2 b2

  perm_inject :
    ∀ f m1 m2 b1 b2 delta ofs k p,
    f b1 = some (b2, delta) →
    inject f m1 m2 →
    perm m1 b1 ofs k p → perm m2 b2 (ofs + delta) k p

  valid_access_inject :
    ∀ f m1 m2 chunk b1 ofs b2 delta p,
    f b1 = some (b2, delta) →
    inject f m1 m2 →
    valid_access m1 chunk b1 ofs p →
    valid_access m2 chunk b2 (ofs + delta) p

  valid_pointer_inject :
    ∀ f m1 m2 b1 ofs b2 delta,
    f b1 = some (b2, delta) →
    inject f m1 m2 →
    valid_pointer m1 b1 ofs = true →
    valid_pointer m2 b2 (ofs + delta) = true

  weak_valid_pointer_inject :
    ∀ f m1 m2 b1 ofs b2 delta,
    f b1 = some (b2, delta) →
    inject f m1 m2 →
    weak_valid_pointer m1 b1 ofs = true →
    weak_valid_pointer m2 b2 (ofs + delta) = true

  address_inject :
    ∀ f m1 m2 b1 ofs1 b2 delta p,
    inject f m1 m2 →
    perm m1 b1 (Ptrofs.unsigned ofs1) Cur p →
    f b1 = some (b2, delta) →
    Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta)) = Ptrofs.unsigned ofs1 + delta

  valid_pointer_inject_no_overflow :
    ∀ f m1 m2 b ofs b' delta,
    inject f m1 m2 →
    valid_pointer m1 b (Ptrofs.unsigned ofs) = true →
    f b = some (b', delta) →
    0 ≤ Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ∧
      Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ≤ Ptrofs.max_unsigned

  weak_valid_pointer_inject_no_overflow :
    ∀ f m1 m2 b ofs b' delta,
    inject f m1 m2 →
    weak_valid_pointer m1 b (Ptrofs.unsigned ofs) = true →
    f b = some (b', delta) →
    0 ≤ Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ∧
      Ptrofs.unsigned ofs + Ptrofs.unsigned (Ptrofs.repr delta) ≤ Ptrofs.max_unsigned

  valid_pointer_inject_val :
    ∀ f m1 m2 b ofs b' ofs',
    inject f m1 m2 →
    valid_pointer m1 b (Ptrofs.unsigned ofs) = true →
    Val.inject f (.Vptr b ofs) (.Vptr b' ofs') →
    valid_pointer m2 b' (Ptrofs.unsigned ofs') = true

  weak_valid_pointer_inject_val :
    ∀ f m1 m2 b ofs b' ofs',
    inject f m1 m2 →
    weak_valid_pointer m1 b (Ptrofs.unsigned ofs) = true →
    Val.inject f (.Vptr b ofs) (.Vptr b' ofs') →
    weak_valid_pointer m2 b' (Ptrofs.unsigned ofs') = true

  inject_no_overlap :
    ∀ f m1 m2 b1 b2 b1' b2' delta1 delta2 ofs1 ofs2,
    inject f m1 m2 →
    b1 ≠ b2 →
    f b1 = some (b1', delta1) →
    f b2 = some (b2', delta2) →
    perm m1 b1 ofs1 Max Nonempty →
    perm m1 b2 ofs2 Max Nonempty →
    b1' ≠ b2' ∨ ofs1 + delta1 ≠ ofs2 + delta2

  different_pointers_inject :
    ∀ f m m' b1 ofs1 b2 ofs2 b1' delta1 b2' delta2,
    inject f m m' →
    b1 ≠ b2 →
    valid_pointer m b1 (Ptrofs.unsigned ofs1) = true →
    valid_pointer m b2 (Ptrofs.unsigned ofs2) = true →
    f b1 = some (b1', delta1) →
    f b2 = some (b2', delta2) →
    b1' ≠ b2' ∨
    Ptrofs.unsigned (Ptrofs.add ofs1 (Ptrofs.repr delta1)) ≠
    Ptrofs.unsigned (Ptrofs.add ofs2 (Ptrofs.repr delta2))

  load_inject :
    ∀ f m1 m2 chunk b1 ofs b2 delta v1,
    inject f m1 m2 →
    load chunk m1 b1 ofs = some v1 →
    f b1 = some (b2, delta) →
    ∃ v2, load chunk m2 b2 (ofs + delta) = some v2 ∧ Val.inject f v1 v2

  loadv_inject :
    ∀ f m1 m2 chunk a1 a2 v1,
    inject f m1 m2 →
    loadv chunk m1 a1 = some v1 →
    Val.inject f a1 a2 →
    ∃ v2, loadv chunk m2 a2 = some v2 ∧ Val.inject f v1 v2

  loadbytes_inject :
    ∀ f m1 m2 b1 ofs len b2 delta bytes1,
    inject f m1 m2 →
    loadbytes m1 b1 ofs len = some bytes1 →
    f b1 = some (b2, delta) →
    ∃ bytes2, loadbytes m2 b2 (ofs + delta) len = some bytes2
                ∧ list_forall2 (memval_inject f) bytes1 bytes2

  store_mapped_inject :
    ∀ f chunk m1 b1 ofs v1 n1 m2 b2 delta v2,
    inject f m1 m2 →
    store chunk m1 b1 ofs v1 = some n1 →
    f b1 = some (b2, delta) →
    Val.inject f v1 v2 →
    ∃ n2,
      store chunk m2 b2 (ofs + delta) v2 = some n2
      ∧ inject f n1 n2

  store_unmapped_inject :
    ∀ f chunk m1 b1 ofs v1 n1 m2,
    inject f m1 m2 →
    store chunk m1 b1 ofs v1 = some n1 →
    f b1 = none →
    inject f n1 m2

  store_outside_inject :
    ∀ f m1 m2 chunk b ofs v m2',
    inject f m1 m2 →
    (∀ b' delta ofs',
      f b' = some (b, delta) →
      perm m1 b' ofs' Cur Readable →
      ofs ≤ ofs' + delta ∧ ofs' + delta < ofs + size_chunk chunk → False) →
    store chunk m2 b ofs v = some m2' →
    inject f m1 m2'

  storev_mapped_inject :
    ∀ f chunk m1 a1 v1 n1 m2 a2 v2,
    inject f m1 m2 →
    storev chunk m1 a1 v1 = some n1 →
    Val.inject f a1 a2 →
    Val.inject f v1 v2 →
    ∃ n2,
      storev chunk m2 a2 v2 = some n2 ∧ inject f n1 n2

  storebytes_mapped_inject :
    ∀ f m1 b1 ofs bytes1 n1 m2 b2 delta bytes2,
    inject f m1 m2 →
    storebytes m1 b1 ofs bytes1 = some n1 →
    f b1 = some (b2, delta) →
    list_forall2 (memval_inject f) bytes1 bytes2 →
    ∃ n2,
      storebytes m2 b2 (ofs + delta) bytes2 = some n2
      ∧ inject f n1 n2

  storebytes_unmapped_inject :
    ∀ f m1 b1 ofs bytes1 n1 m2,
    inject f m1 m2 →
    storebytes m1 b1 ofs bytes1 = some n1 →
    f b1 = none →
    inject f n1 m2

  storebytes_outside_inject :
    ∀ f m1 m2 b ofs bytes2 m2',
    inject f m1 m2 →
    (∀ b' delta ofs',
      f b' = some (b, delta) →
      perm m1 b' ofs' Cur Readable →
      ofs ≤ ofs' + delta ∧ ofs' + delta < ofs + (bytes2.length : Int) → False) →
    storebytes m2 b ofs bytes2 = some m2' →
    inject f m1 m2'

  alloc_right_inject :
    ∀ f m1 m2 lo hi b2 m2',
    inject f m1 m2 →
    alloc m2 lo hi = (m2', b2) →
    inject f m1 m2'

  alloc_left_unmapped_inject :
    ∀ f m1 m2 lo hi m1' b1,
    inject f m1 m2 →
    alloc m1 lo hi = (m1', b1) →
    ∃ f',
       inject f' m1' m2
    ∧ Values.inject_incr f f'
    ∧ f' b1 = none
    ∧ (∀ b, b ≠ b1 → f' b = f b)

  inj_offset_aligned : ∀ (delta : Int) (size : Int), Prop
  -- Lean: pins Rocq's `Definition inj_offset_aligned` (a structure cannot hold a definition).
  inj_offset_aligned_def : ∀ delta size, inj_offset_aligned delta size =
    ∀ chunk, size_chunk chunk ≤ size → (align_chunk chunk ∣ delta)

  alloc_left_mapped_inject :
    ∀ f m1 m2 lo hi m1' b1 b2 delta,
    inject f m1 m2 →
    alloc m1 lo hi = (m1', b1) →
    valid_block m2 b2 →
    0 ≤ delta ∧ delta ≤ Ptrofs.max_unsigned →
    (∀ ofs k p, perm m2 b2 ofs k p → delta = 0 ∨ 0 ≤ ofs ∧ ofs < Ptrofs.max_unsigned) →
    (∀ ofs k p, lo ≤ ofs ∧ ofs < hi → perm m2 b2 (ofs + delta) k p) →
    inj_offset_aligned delta (hi - lo) →
    (∀ b delta' ofs k p,
     f b = some (b2, delta') →
     perm m1 b ofs k p →
     lo + delta ≤ ofs + delta' ∧ ofs + delta' < hi + delta → False) →
    ∃ f',
       inject f' m1' m2
    ∧ Values.inject_incr f f'
    ∧ f' b1 = some (b2, delta)
    ∧ (∀ b, b ≠ b1 → f' b = f b)

  alloc_parallel_inject :
    ∀ f m1 m2 lo1 hi1 m1' b1 lo2 hi2,
    inject f m1 m2 →
    alloc m1 lo1 hi1 = (m1', b1) →
    lo2 ≤ lo1 → hi1 ≤ hi2 →
    ∃ f', ∃ m2', ∃ b2,
    alloc m2 lo2 hi2 = (m2', b2)
    ∧ inject f' m1' m2'
    ∧ Values.inject_incr f f'
    ∧ f' b1 = some (b2, 0)
    ∧ (∀ b, b ≠ b1 → f' b = f b)

  free_inject :
    ∀ f m1 l m1' m2 b lo hi m2',
    inject f m1 m2 →
    free_list m1 l = some m1' →
    free m2 b lo hi = some m2' →
    (∀ b1 delta ofs k p,
      f b1 = some (b, delta) → perm m1 b1 ofs k p → lo ≤ ofs + delta ∧ ofs + delta < hi →
      ∃ lo1, ∃ hi1, (b1, lo1, hi1) ∈ l ∧ lo1 ≤ ofs ∧ ofs < hi1) →
    inject f m1' m2'

  free_parallel_inject :
    ∀ f m1 m2 b lo hi m1' b' delta,
    inject f m1 m2 →
    free m1 b lo hi = some m1' →
    f b = some (b', delta) →
    ∃ m2',
       free m2 b' (lo + delta) (hi + delta) = some m2'
    ∧ inject f m1' m2'

  drop_outside_inject :
    ∀ f m1 m2 b lo hi p m2',
    inject f m1 m2 →
    drop_perm m2 b lo hi p = some m2' →
    (∀ b' delta ofs k p,
      f b' = some (b, delta) →
      perm m1 b' ofs k p → lo ≤ ofs + delta ∧ ofs + delta < hi → False) →
    inject f m1 m2'

  /-- Memory states that inject into themselves. -/
  flat_inj : ∀ (thr : Values.block), meminj
  -- Lean: pins Rocq's `Definition flat_inj` (a structure cannot hold a definition).
  flat_inj_def : ∀ thr, flat_inj thr =
    fun (b : Values.block) => if b < thr then some (b, 0) else none

  inject_neutral : ∀ (thr : Values.block) (m : mem), Prop

  neutral_inject :
    ∀ m, inject_neutral (nextblock m) m →
    inject (flat_inj (nextblock m)) m m

  empty_inject_neutral :
    ∀ thr, inject_neutral thr empty

  alloc_inject_neutral :
    ∀ thr m lo hi b m',
    alloc m lo hi = (m', b) →
    inject_neutral thr m →
    nextblock m < thr →
    inject_neutral thr m'

  store_inject_neutral :
    ∀ chunk m b ofs v m' thr,
    store chunk m b ofs v = some m' →
    inject_neutral thr m →
    b < thr →
    Val.inject (flat_inj thr) v v →
    inject_neutral thr m'

  drop_inject_neutral :
    ∀ m b lo hi p m' thr,
    drop_perm m b lo hi p = some m' →
    inject_neutral thr m →
    b < thr →
    inject_neutral thr m'

-- Rocq: End MEM.

end CompCert.Memtype

/-! ### Lean: helpers of `permission`

Rocq's `Memory.v` does `Require Export Memtype`, so `permission`, `perm_order`, ... are visible
unqualified to every file importing `Memory`. A Lean import opens no namespace: importers write
`Memtype.Freeable`, ... or open `CompCert.Memtype`. -/

namespace CompCert

namespace Memtype.permission

-- Lean: the decision procedure of `perm_order` used by the executable permission checks
-- (`Memory.lean`, `perm_order_dec`): `p1` grants at least `p2` iff `rank p1 ≤ rank p2`.

/-- Lean-only: rank in the permission order. -/
def rank : permission → Nat
  | Freeable => 0 | Writable => 1 | Readable => 2 | Nonempty => 3

/-- Lean-only: Rocq's `perm_order p1 p2` as a boolean (`perm_order_dec` in `Memory.lean`). -/
@[inline] def order (p1 p2 : permission) : Bool := p1.rank ≤ p2.rank

end Memtype.permission

end CompCert
