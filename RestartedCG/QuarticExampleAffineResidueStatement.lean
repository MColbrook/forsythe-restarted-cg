module

public import ProofProject.RestartFourFixedSheetReturn

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open Polynomial

noncomputable def prescribedCoreNodalDerivative (nodes : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  (Lagrange.nodal Finset.univ nodes).derivative.eval (nodes i)

noncomputable def prescribedResidueSlope (nodes residues : Fin 6 → ℝ) : ℝ :=
  (residues 1 * prescribedCoreNodalDerivative nodes 1 -
    residues 0 * prescribedCoreNodalDerivative nodes 0) / (nodes 1 - nodes 0)

noncomputable def prescribedResidueIntercept (nodes residues : Fin 6 → ℝ) : ℝ :=
  residues 0 * prescribedCoreNodalDerivative nodes 0 -
    prescribedResidueSlope nodes residues * nodes 0

/-- Four core moment equations on six distinct nodes imply that the
barycentric residue values lie on the indicated affine polynomial. -/
def PrescribedAffineCoreResidue : Prop :=
  ∀ nodes residues : Fin 6 → ℝ, Function.Injective nodes →
    (∀ p : Polynomial ℝ, p.natDegree < 4 → ∑ i, residues i * p.eval (nodes i) = 0) →
    ∀ i, residues i * prescribedCoreNodalDerivative nodes i =
      prescribedResidueSlope nodes residues * nodes i + prescribedResidueIntercept nodes residues

end ForsytheCG