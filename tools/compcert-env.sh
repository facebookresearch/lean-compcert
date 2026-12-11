# Copyright (c) Meta Platforms, Inc. and affiliates.
#
# Licensed under the INRIA Non-Commercial License Agreement (see LICENSE).

# Toolchain for building and running the reference CompCert.
#
#   source tools/compcert-env.sh
#   (cd "$COMPCERT" && make extraction && make -j8 ccomp clightgen)
#
# The opam switch (OCaml 4.14.0, Coq 8.20.1, menhir) is taken from COMPCERT_OPAM_SWITCH,
# default ~/.opam/4.14.0+flambda; the variables are spelled out here rather than relying on
# `opam env`.

_compcertlean_tools=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
_compcertlean_root=$(dirname "$_compcertlean_tools")
_compcertlean_x86="$_compcertlean_root/.lake/compcert-x86"
if [ -f "$_compcertlean_x86/compcert.ini" ]; then
  _compcertlean_default=$_compcertlean_x86
else
  # No isolated x86 reference yet: build it with tools/build-x86-reference.sh, or set COMPCERT
  # to an existing CompCert 3.17 checkout before sourcing this file.
  _compcertlean_default=$_compcertlean_x86
fi
export COMPCERT=${COMPCERT:-$_compcertlean_default}
if [ "$COMPCERT" = "$_compcertlean_x86" ]; then
  export COMPCERT_CSYNTAX_EXPORT=${COMPCERT_CSYNTAX_EXPORT:-$_compcertlean_tools/csyntax2sexp-x86}
  export COMPCERT_PASS_EXPORT=${COMPCERT_PASS_EXPORT:-$_compcertlean_tools/cpass2sexp-x86}
  export COMPCERT_CANON=${COMPCERT_CANON:-$_compcertlean_tools/ccomp-canon-x86}
else
  export COMPCERT_CSYNTAX_EXPORT=${COMPCERT_CSYNTAX_EXPORT:-$_compcertlean_tools/csyntax2sexp}
  export COMPCERT_PASS_EXPORT=${COMPCERT_PASS_EXPORT:-$_compcertlean_tools/cpass2sexp}
  export COMPCERT_CANON=${COMPCERT_CANON:-$_compcertlean_tools/ccomp-canon}
fi

# CompCert's own test suite.  It lives in a separate repository
# (AbsInt/CompCert-small-tests), pulled in as the `test` submodule of a
# CompCert checkout, and is NOT vendored here: it carries its own licence, so
# we read it in place rather than copying it in.  Unset or absent simply means
# the corpus is skipped, loudly.
export COMPCERT_TESTS=${COMPCERT_TESTS:-$COMPCERT/test}
_sw=${COMPCERT_OPAM_SWITCH:-$HOME/.opam/4.14.0+flambda}   # OCaml 4.14.0, Coq 8.20.1, menhir
export PATH=$_sw/bin:$PATH
export OPAM_SWITCH_PREFIX=$_sw
export CAML_LD_LIBRARY_PATH=$_sw/lib/stublibs:$_sw/lib/ocaml/stublibs:$_sw/lib/ocaml
export OCAMLPATH=$_sw/lib
unset _sw
unset _compcertlean_tools _compcertlean_root _compcertlean_x86 _compcertlean_default

# ccomp -interp <file.c>            run the reference interpreter
# ccomp -interp -trace <file.c>     ... printing every reduction rule
# clightgen -csyntax <file.c>       dump the Csyntax AST (as Coq)
alias ccomp="$COMPCERT/ccomp"
alias clightgen="$COMPCERT/clightgen"
