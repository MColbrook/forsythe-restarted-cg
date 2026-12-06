# Correspondence between the paper and the Lean statements

The authors checked all formal statements against the paper and the quantitative supplement. The table identifies the LaTeX sources by their SHA-256 hashes.

| Source | SHA-256 |
| --- | --- |
| Main paper | `9c39f13d8a811639247ebeaec331a4fff582f8bfea5f7dbabff80ebe0f78870c` |
| Quantitative supplement | `128e12d9dd3f15a40afb5e285e53d2f0097f90c18aa27fda1295db76bda62e44` |

## Matrix iterations and spectral measures

The matrix statements use complex Krylov spaces. CG requires a Hermitian positive definite matrix. For GMRES and MINRES the dimension criterion also applies to nonsingular indefinite Hermitian matrices. The initial grade counts distinct eigenspaces with nonzero residual projection. Real diagonal matrices realize the counterexamples in every admissible dimension. The one-step minimum-residual statement distinguishes finite termination, eventual stationarity and the two extremal limiting components. The small-dual-degree statement starts directly from the monic recurrence for a finite probability distribution on real nodes. [Registry statements](../Challenge.lean) · [One-step statement](../Krylov/HermitianCompletionContract.lean) · [Finite weight recurrence](../Krylov/SmallDualWeightsContract.lean)

## Dynamics and the prescribed example

For the prescribed phase, one sequence has the approximation rate, the increment bound and the observation limits. In the prescribed quartic example, the amplitude, frequency, starting index, Fourier zero, shadowing orbit and signed matrix residuals refer to the same construction. The closed intervals of core weight limits hold simultaneously for that orbit. The construction at general restart length uses one matrix and one initial condition for all its core nodes. [Prescribed phase](../Krylov/FlowCompletionContract.lean) · [Quartic orbit](../Krylov/PrescribedWeightIntervalsContract.lean) · [General restart length](../Krylov/CoreWeightIntervalsContract.lean)

## Quantitative statements

Each of the sixteen rational boxes isolates one root throughout $[-1.858,-1.851]$. The polynomial has opposite signs at the two ends of each box. The analytic remainder and exact return have representatives on the signed box through scale zero. The scalar field agrees with its intrinsic formula near the critical parameter and continues analytically along the equilibrium branch. At every point of the closed parameter interval the recentered scalar return gives the actual field, the chart has an analytic local inverse, and its differential preserves the first coordinate and intertwines the Jacobians. [Root isolation](../Krylov/WideRootContract.lean) · [Signed return](../Krylov/SupplementWeightAnalyticContract.lean) · [Scalar field](../Krylov/BranchFieldIdentityContract.lean)

The Fourier equation is posed on the normalized periodic Sobolev space. On the prescribed closed balls the sum of the norms of the state Hessian and the mixed state–amplitude derivative is strictly below $2^{70000000}$. The inverse estimate and the uniqueness ball both refer to this operator. For a fixed spectral gap the comparison also checks eventual monotonicity of the extreme root as well as strict separation of its limit from the endpoint. [Fourier equation](../Krylov/FourierHessianContract.lean) · [Fixed spectral gap](../Krylov/FixedGapContract.lean)
