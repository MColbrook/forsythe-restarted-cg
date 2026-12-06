# Numerical certificates for restarted CG, GMRES and MINRES

The programs here certify two quartic examples in *A Complete Resolution of Forsythe’s Conjecture: Consequences for Restarted Krylov Methods and Discrete Dynamics*. Proposition 8.1 gives an eight-dimensional positive definite system for restarted CG. Lemma 9.5 gives the crossing used for GMRES and MINRES on an indefinite Hermitian system. The programs also check polynomial identities and finite examples for larger restart lengths. The [certificate ledger](CERTIFICATE_LEDGER.md) gives the bounds and their locations in the paper and [quantitative supplement](../supplement/quantitative-supplement.pdf).

## Running the verification

From the repository root, run

~~~sh
bash computer-assisted-proof/reproduce.sh
~~~

This command creates a temporary Python environment, installs the two pinned dependencies and runs all five stages. It requires Bash and Python 3.9 or later with `venv` and `pip`. If the dependencies are already installed, the equivalent command is

~~~sh
bash computer-assisted-proof/verify.sh
~~~

To run a single stage, append its name to the second command, for example `bash computer-assisted-proof/verify.sh coupling`.

| Stage | Computation |
| --- | --- |
| `coupling` | Compares two interval evaluations of the coupling coefficients and their derivatives, and verifies the signs of all four coefficients. |
| `scalar` | Bounds the Hopf eigenvector with its $a$-component normalised to one. |
| `aggregate` | Verifies the finite bounds used in the construction of the periodic orbit and the orbit of the restart map that shadows it. |
| `all_s` | Checks identities for larger restart lengths, including characteristic-polynomial comparisons at fixed integer inputs and Newton-sum bounds for degrees 1 through 8. |
| `mixed` | Isolates a transverse Hopf crossing and verifies the signs of the masses in the indefinite Hermitian example. |

The [environment notes](VERIFICATION_ENVIRONMENT.md) list the dependencies and interpreter options. The [verification transcript](verification-transcript.txt) gives the output of a complete run. To check the distributed files against [their SHA-256 hashes](SHA256SUMS), run `sha256sum -c SHA256SUMS` from this folder, or `shasum -a 256 -c SHA256SUMS` on macOS.
