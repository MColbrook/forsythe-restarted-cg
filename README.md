# Restarted Krylov Methods and Discrete Dynamics in Lean: A Complete Resolution of Forsythe’s Conjecture

Matthew J. Colbrook, George Stepaniants, and Alex Townsend

This repository contains the Lean proofs, quantitative supplement and numerical certificates for *A Complete Resolution of Forsythe’s Conjecture: Consequences for Restarted Krylov Methods and Discrete Dynamics*.

## Restarted Krylov methods

Let $s$ be the restart length and $n$ the matrix order. In exact arithmetic, an example in which the even normalized residuals fail to converge exists exactly when $4\le s\le n-4$. This classification holds for CG on Hermitian positive definite matrices and for GMRES and MINRES on nonsingular Hermitian matrices, with arbitrary complex initial data. Outside this range the iteration terminates or its normalized residuals converge separately on the even and odd restarts. For $s\ge2$, the same conclusion holds in any dimension if the initial residual has nonzero projections onto at most $s+3$ eigenspaces. Real diagonal matrices realize the counterexamples. The indefinite examples have eigenvalues of both signs active at every restart. [Classification theorems](Challenge.lean) · [Proofs](Solution.lean)

On every infinite CG trajectory the monic restart polynomials converge coefficientwise on each parity. The proof at $s=2,3$ uses the extreme zeros of an orthogonal polynomial for the dual weights. For every $s\ge4$ there is a single CG trajectory in dimension $s+4$ on which each of the $s+2$ core spectral weights has a nondegenerate closed interval of subsequential limits at even restarts. The other two weights tend to zero on both parities. At $s=4$, two contractions specify the eight-dimensional example, and Chebyshev polynomials give examples at restart lengths $4m$ in dimension $8m$. The supplement gives the root enclosures, the transverse Hopf crossing and the Fourier and Floquet estimates used to construct the orbit. [Quantitative proofs](COVERAGE.md) · [Supplement](supplement/quantitative-supplement.pdf) · [Numerical certificate](computer-assisted-proof/README.md)

Further results cover the following cases.

- **Hermitian minimum residual and Arnoldi iterations.** At lengths one, two and three, GMRES and MINRES on a singular Hermitian matrix reach a least-squares solution or their residual directions converge on each parity. On any complex Hermitian matrix, Arnoldi restarted from the last vector of each cycle and the Arnoldi cross iteration have the same sharp threshold $4\le s\le n-4$. For either iteration, initial grade at most $s+3$ guarantees termination or convergence of the restart vectors on each parity.
- **Nonsingular normal matrices.** At initial grade $s+1$, two GMRES restarts restore every spectral weight. If $L_i$ is the value at zero of the $i$th Lagrange polynomial on the active eigenvalues, the $i$th spectral projection of the unit residual acquires the phase $\overline{L_i}/L_i$. Thus the directions converge on each parity exactly when every $L_i$ is real. The residual norm ratio is constant. For each $s\ge1$, a real normal matrix of order $s+1$ has a circle of subsequential limits on each parity for every real starting residual of full grade.
- **Changes of variables.** The classification applies to fixed positive definite preconditioning, to GMRES in a fixed positive definite metric $W$ with $WA=A^*W$, and to MinAres for real symmetric matrices. For restarted LSQR and LSMR on an inconsistent least-squares problem, the data residual can converge to a nonzero limit even when the even normal residual directions diverge. On positive definite systems, Richardson iteration accelerated by alternating nonlinear GMRES of depth $s-1$ and period $s$ agrees with GMRES($s$) at the period endpoints for the same starting iterate.
- **Symmetry.** Suppose $A$ is nonsingular Hermitian and the initial weights at $a$ and $-a$ agree for every active modulus $a$. Then GMRES reduces to GMRES on the squared eigenvalues with restart length $\lfloor s/2\rfloor$. For a cyclic shift of $d$ blocks coupled by $B^{1/d}$, with $B$ real symmetric positive definite, a residual initially supported in the first block follows GMRES on $B$ with restart length $\lfloor s/d\rfloor$ when $s\ge d$, and is stationary when $s<d$.
- **Residual-dependent weights.** For a real diagonal matrix of order $s+1$ with distinct nonzero eigenvalues and a real initial residual with no zero component, the proofs identify both limiting directions for weights $|r_{k,i}|^\alpha$, $\alpha\ge0$. For $\alpha>0$ the ratio of successive Euclidean residual norms can tend to zero.

The [index of Krylov and dynamical results](KRYLOV.md) gives the Lean declarations for these statements.

## Discrete dynamics

Let $\gamma$ be a periodic solution of a $C^3$ vector field $G$ on a finite-dimensional real normed space. Suppose that, near the orbit, the update maps satisfy $F_n=\mathrm{id}+G/n+O_{C^1}(n^{-1-\alpha})$ for some $\alpha>0$. For every sufficiently large starting index $N$ and every prescribed phase $\varphi$, an exact orbit approaches $\gamma(\log(n/N)+\varphi)$ at a polynomial rate. Its successive increments are $O(1/n)$, and its set of subsequential limits is the entire periodic orbit. If a continuous real observable is nonconstant on the periodic orbit, its values along the discrete orbit have a nondegenerate closed interval of subsequential limits. The supplement also gives a circle rotation for which second-order local errors accumulate and every phase error occurs as a subsequential limit. [Shadowing theorem](Krylov/FlowCompletionContract.lean) · [Scope of the formal statements](SCOPE.md)

## Build and compare

The repository pins the Lean toolchain and Lake dependencies. Install Elan to select the pinned toolchain. Run Comparator on Linux with the `bwrap` executable available and unprivileged user namespaces enabled, or with a setuid installation of bubblewrap. [Elan](https://github.com/leanprover/elan) · [bubblewrap](https://github.com/containers/bubblewrap)

Build the package and run the main comparison from the `forsythe-restarted-cg/` directory.

```sh
lake exe cache get
export PATH="$(lean --print-prefix)/bin:$PATH"
lake build
python3 scripts/check-registry-statements.py
lake comparator
python3 scripts/print-axioms.py
```

The root configuration for Palomar is [comparator.json](comparator.json). The following commands check the quantitative construction and the other Krylov and dynamical results.

~~~sh
lake build +AllChallenge +AllSolution +Krylov.Statements +Krylov.Results
lake comparator --config=comparisons/all.json
python3 scripts/print-axioms.py comparisons/all.json
lake comparator --config=comparisons/krylov.json
python3 scripts/print-axioms.py comparisons/krylov.json
~~~

The three configurations allow only the axioms `propext`, `Classical.choice` and `Quot.sound`. [Verification results](VERIFICATION.md)

GitHub Actions compares the theorem statements on each push. To run all three proof comparisons, start the verification workflow manually and choose a Linux runner. The project build directory used about 17 GiB and the pinned Lake packages about 8 GiB. Exporting proof terms requires additional space.

## Numerical certificate and quantitative supplement

Run the Python certificate from the `forsythe-restarted-cg/` directory with Bash and Python 3.

```sh
bash computer-assisted-proof/reproduce.sh
```

The [certificate instructions](computer-assisted-proof/README.md) describe each verification stage and how to run it with an existing Python environment. The [certificate ledger](computer-assisted-proof/CERTIFICATE_LEDGER.md) identifies the bounds checked by each program and their locations in the paper and supplement.

The `supplement/` directory contains the [compiled PDF](supplement/quantitative-supplement.pdf), the [LaTeX source](supplement/quantitative-supplement.tex), and the [BibTeX bibliography](supplement/forsythe.bib).

To rebuild the supplement, run the following with latexmk, pdfLaTeX, and BibTeX installed.

```sh
cd supplement
latexmk -pdf -outdir=.build quantitative-supplement.tex
```

## Attribution

The authors checked all the formal statements against the paper and its quantitative supplement. They used GPT-5.6 and GPT-6 to help develop the Lean proofs. The source notice credits the proofs and software used in this repository. [Source notice](NOTICE) · [Citation](CITATION.cff)
