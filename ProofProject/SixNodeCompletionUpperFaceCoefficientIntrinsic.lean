module

public import ProofProject.SixNodeCompletionUpperFaceCoefficientUniformRaw
public import ProofProject.SixNodeFaceCoefficientRawToIntrinsic

@[expose] public section


/-! # The upper intrinsic provider, with no local analytic premises -/

namespace ProofProject

noncomputable section

theorem sixNodeCompletion_upperFaceCoefficientIntrinsicProvider
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) :
    SixNodeCompletionUpperFaceCoefficientIntrinsicProvider hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn data external hneutral _hleft _hside hsigma
  obtain ⟨c, M, F, K, hc, hM, hF, hK, hraw⟩ :=
    data.exists_completion_upperFaceCoefficient_uniform_raw_bounds
      hlam hblock hnonzero completion hcard hneutral hsigma
  exact data.upperFaceCoefficientIntrinsicData_of_uniform_raw_bounds
    hlam completion hcard hc hM hF hK hraw

end

end ProofProject
