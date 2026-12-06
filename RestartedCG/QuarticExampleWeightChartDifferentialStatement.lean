module

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Normed.Operator.Banach

@[expose] public section


namespace ForsytheCG

/-- The differential of the zero-scale chart (S.5.10b) has the full
off-diagonal derivative and is invertible when its normal block is. -/
def PrescribedWeightChartDifferential : Prop :=
  ∀ (X Y Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z],
    ∀ (K : ℝ → X →L[ℝ] Y) (a : ℝ) (n : X) (e : Z) (K' : X →L[ℝ] Y)
      (N : X ≃L[ℝ] Y),
    N.toContinuousLinearMap = K a →
    HasDerivAt K K' a →
    ∃ L : (ℝ × X × Z) ≃L[ℝ] (ℝ × Y × Z),
      HasFDerivAt (fun p : ℝ × X × Z ↦ (p.1, K p.1 p.2.1, p.2.2))
        L.toContinuousLinearMap (a, n, e) ∧
      (∀ da dn de, L (da, dn, de) = (da, K a dn + da • K' n, de)) ∧
      ∀ da dv de, L.symm (da, dv, de) = (da, N.symm (dv - da • K' n), de)

end ForsytheCG
