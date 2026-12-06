#!/usr/bin/env bash
set -euo pipefail
script_path=${BASH_SOURCE[0]}
if [[ "$script_path" == */* ]]; then
  script_directory=${script_path%/*}
else
  script_directory=.
fi
export PYTHONHASHSEED=0
export PYTHONUNBUFFERED=1
export PYTHONDONTWRITEBYTECODE=1

if [[ -n "${FORSYTHE_PYTHON:-}" ]]; then
  if [[ "$FORSYTHE_PYTHON" == */* && "$FORSYTHE_PYTHON" != /* && "$FORSYTHE_PYTHON" != ?:/* ]]; then
    FORSYTHE_PYTHON="$PWD/$FORSYTHE_PYTHON"
  fi
elif command -v python3 >/dev/null 2>&1; then
  FORSYTHE_PYTHON=$(command -v python3)
elif command -v python >/dev/null 2>&1; then
  FORSYTHE_PYTHON=$(command -v python)
else
  echo 'missing verification dependency: Python 3' >&2
  exit 2
fi

cd -- "$script_directory"

if ! command -v "$FORSYTHE_PYTHON" >/dev/null 2>&1; then
  echo "Python interpreter not found: $FORSYTHE_PYTHON" >&2
  exit 2
fi

if ! "$FORSYTHE_PYTHON" -c \
  'import sys; sys.exit(0 if __debug__ else 1)' >/dev/null 2>&1; then
  echo 'Verification requires Python assertions (-O/-OO disable them).' >&2
  exit 4
fi

require_sympy() {
  if ! "$FORSYTHE_PYTHON" -c \
    'import mpmath, sympy, sys; sys.exit(0 if sympy.__version__ == "1.14.0" and mpmath.__version__ == "1.3.0" else 1)' \
      >/dev/null 2>&1; then
    echo 'SymPy 1.14.0 and mpmath 1.3.0 are required for this stage.' >&2
    echo "Install the packages using the selected interpreter and $PWD/requirements-verification.txt." >&2
    exit 3
  fi
}

run_stage() {
  case "$1" in
    coupling)
      echo '[coupling] coupling coefficients, derivatives and signs'
      "$FORSYTHE_PYTHON" evidence/launch/all_s_s4_coupling_identity_exact.py ;;
    scalar)
      echo '[scalar] Hopf eigenvector at restart length four'
      "$FORSYTHE_PYTHON" evidence/launch/all_s_s4_scalar_hopf_vector_exact.py ;;
    aggregate)
      echo '[aggregate] bounds for the eight-dimensional counterexample'
      "$FORSYTHE_PYTHON" evidence/launch/all_s_s4_explicit_counterexample_checker.py ;;
    all_s)
      echo '[all_s] identities for larger restart lengths and checks at rational inputs'
      "$FORSYTHE_PYTHON" evidence/launch/independent_all_s_symbolic_checks.py ;;
    mixed)
      echo '[mixed] quartic crossing for Hermitian GMRES and MINRES on an indefinite spectrum'
      "$FORSYTHE_PYTHON" evidence/launch/check_mixed_hopf.py ;;
    *) echo "unknown verification stage: $1" >&2; exit 2 ;;
  esac
}

stage="${1:-all}"
if [[ "$stage" == all || "$stage" == all_s ]]; then
  require_sympy
fi

if [[ "$stage" == all ]]; then
  for s in coupling scalar aggregate all_s mixed; do
    run_stage "$s"
    echo
  done
  echo 'PASS: all five verification stages passed'
else
  run_stage "$stage"
fi
