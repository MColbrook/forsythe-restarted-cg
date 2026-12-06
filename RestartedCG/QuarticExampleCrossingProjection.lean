module

public import RestartedCG.QuarticExampleCrossingProjectionStatement
public import ProofProject.ShiftedHopfCrossingDerivative

@[expose] public section


open Filter
open scoped Topology

namespace ForsytheCG

open ProofProject

theorem prescribedCrossingProjection : PrescribedCrossingProjection := by
  intro d E _ _ _ _ J V sigma omega ell J' V' ds dw
  dsimp only
  intro hs0 hw0 hJ hV hs hw hBranch hLeft hNorm hScalar
  let t (μ : ℝ) := (sigma μ : ℂ) + (omega μ : ℂ) * Complex.I
  let dt : ℂ := (ds : ℂ) + (dw : ℂ) * Complex.I
  have hσ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hs
  have hω := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hw
  have hT : HasDerivAt t dt 0 := hσ.add (hω.mul_const Complex.I)
  have hL := hJ.clm_apply hV
  have hR := (hT.smul hV).congr_of_eventuallyEq hBranch
  have he := congrArg ell (hL.unique hR)
  have hFirst : ell (J' (V 0)) = dt := by
    simp only [map_add, map_smul, smul_eq_mul, hLeft, hNorm, mul_one] at he
    linear_combination he
  refine ⟨hFirst, ?_⟩
  rw [hFirst]
  have hRe : dt.re = ds := by simp [dt, Complex.mul_re]
  rw [hRe]
  exact realHopfSpectral_realPartDeriv_eq_shiftedCrossingQuotient
    (restartFourHopfFunctional d) sigma omega d.qStar d.omegaStar ds dw hs hw hs0 hw0 hScalar

end ForsytheCG

#print axioms ForsytheCG.prescribedCrossingProjection
