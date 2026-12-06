# Verification environment

The entry points are `verify.sh` for an existing Python environment and `reproduce.sh` for a temporary virtual environment. Both scripts locate the certificate relative to their own file. They can be invoked from the repository root or from the certificate directory.

## Interpreter and packages

The positive definite and indefinite quartic certificates require only the Python standard library. They compute with integers, `fractions.Fraction`, closed intervals with rational endpoints, polynomial division and root isolation. The positive definite example uses Sturm counts. The indefinite example uses endpoint signs on eight disjoint intervals for each polynomial of degree eight. Terminating decimal inputs are converted directly to rational numbers.

The `all_s` stage also requires SymPy 1.14.0 and mpmath 1.3.0. These versions are listed in [requirements-verification.txt](requirements-verification.txt). [verification-lock.json](verification-lock.json) lists the entry point and dependencies for each stage. The verifier requires Python 3.9 or later and checks that assertions are enabled.

Both shell scripts look for `python3` and then `python`. To select an existing environment, set `FORSYTHE_PYTHON` to its interpreter when calling `verify.sh`. For example, the following command selects a local virtual environment on a Unix-like system.

~~~sh
FORSYTHE_PYTHON=.venv/bin/python bash computer-assisted-proof/verify.sh
~~~

For `reproduce.sh`, `FORSYTHE_BOOTSTRAP_PYTHON` selects the interpreter used to create the virtual environment. The script installs the pinned packages with pip, runs the full verification and removes the temporary environment on exit. Installing the packages requires access to a package index or a local wheel directory.

The [transcript](verification-transcript.txt) identifies the environment used for the distributed results.
