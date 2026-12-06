# Verification

The Lake manifest fixes Mathlib at 56a005855ea17e0b0958f73ec801ae140b0a1679. The toolchain is Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc). The numerical lemmas use kernel-checked exact arithmetic. [Source attribution](NOTICE)

## Kernel checks

| Comparison | Declarations | Kernels | Evidence |
| --- | ---: | --- | --- |
| Palomar registry Challenge | 8 | Lean and NanoDa | [Comparator output](verification/registry-comparator.txt) · [Axiom report](verification/registry-axioms.txt) |
| Quantitative CG construction | 458 | Lean | [Comparator output](verification/all-comparator.txt) · [Axiom report](verification/all-axioms.txt) |
| Krylov methods, dynamics and supplement | 93 | Lean and NanoDa | [Comparator output](verification/krylov-comparator.txt) · [Axiom report](verification/krylov-axioms.txt) |

The registry Challenge imports only Mathlib. Its eight public theorem signatures match those in the Solution. The proof exports carry SHA-256 fingerprints in the three comparison reports. The axiom reports list the dependencies of each theorem. The proofs use only `propext`, `Classical.choice` and `Quot.sound`. Numerical enclosures used by the proofs are kernel-checked.

Palomar’s pinned con-ron v4.37.0-rc2 accepted the same registry solution export in verified mode. [Independent kernel output](verification/con-ron.txt)

The separate Python certificate passed all five stages on Linux with SymPy 1.14.0 and mpmath 1.3.0. The output of all five stages matched the distributed transcript byte for byte. [Certificate transcript](computer-assisted-proof/verification-transcript.txt)

## Building the proofs

Use the repository root on Linux. Comparator requires bubblewrap and permission to create its sandbox. The registry configuration selects the standalone Challenge. The other two configurations check the supporting proofs, including the prescribed quartic construction and the Krylov and dynamical results.

~~~sh
lake exe cache get
export PATH="$(lean --print-prefix)/bin:$PATH"
python3 scripts/proof-inputs.py
python3 scripts/check-registry-statements.py
lake build +Challenge +Solution +AllChallenge +AllSolution +Krylov.Statements +Krylov.Results
lake comparator
python3 scripts/print-axioms.py
lake comparator --config=comparisons/all.json
python3 scripts/print-axioms.py comparisons/all.json
lake comparator --config=comparisons/krylov.json
python3 scripts/print-axioms.py comparisons/krylov.json
~~~

Each Challenge declares the statements to be checked. Comparator elaborates the corresponding Solution separately. The root Challenge imports only Mathlib. The supporting Krylov Challenge imports the modules containing its mathematical definitions. Comparator inspects proof dependencies in the exported environments. Every configuration permits only `propext`, `Classical.choice` and `Quot.sound`.

All 3,008 Lean modules compiled, including the auxiliary results and the vendored LeanCert modules. The build transcript gives the commands, tool hashes and a reproducible fingerprint of the sources and configurations. The source preflight checks the module policy, the standalone Challenge, the Mathlib revision and the formalization metadata. [Build and source fingerprint](verification/build-summary.txt) · [Local Palomar preflight](verification/palomar-preflight.txt)

## Export on hosts with a low mapping limit

The Lean exporter opens many small module files. On a system where the Linux mapping limit prevents export, the supplied shim reads those files into memory. Export the Challenge and Solution separately and pass the resulting files to the same Comparator and kernels. The kernels read the exports directly. [File reader](verification/read-small-modules.c) · [Export and check script](verification/protected-comparison.py)

~~~sh
mkdir -p .lake/comparator-tmp
export TMPDIR="$PWD/.lake/comparator-tmp"
ulimit -n 65536
cc -Wall -Wextra -O2 -shared -fPIC verification/read-small-modules.c -o .lake/read-small-modules.so -ldl
python3 verification/protected-comparison.py comparator.json comparisons/all.json comparisons/krylov.json
~~~

## Statement review

The authors checked all formal statements against the paper and supplement. The statement checker compares the eight registry theorem signatures in the Challenge and the Solution. [Notes on the mathematical statements](verification/statement-review.md) · [Statement scope](SCOPE.md)
