module
public import Krylov.FourierHessianSmooth
public import Krylov.FourierDerivativeBoundsInverse
public import Krylov.FourierDerivativeBoundsZero
public import RestartedCG.PrescribedPeriodicSourceFromJet
import all RestartedCG.PrescribedPeriodicSourceFromJet

/-! Quantitative ray data for the unnormalised periodic L² space. The
Sobolev representatives and their bounds follow the Fourier construction
of Colbrook, Stepaniants and Townsend in `RestartedCG.PrescribedPeriodicSourceFromJet`. -/
@[expose] public section
noncomputable section
namespace KrylovAnalysis.FourierHessian
open ForsytheCG ProofProject Set Filter MeasureTheory Metric
open scoped Topology ContDiff

def QuantitativeRays {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (G : ℝ → Z → Z) (z : ℝ → Z) (q₀ omega : ℝ)
    (profiles : PrescribedHopfProfiles X Z) : Prop :=
  let Y := PrescribedStateL2 Z
  let S := closedBall (0 : Variables X) (supplementDyadic (-350000000))
  let W := fun (x : Variables X) θ ↦ profiles.mode θ + profiles.perturbation x.1.1 θ
  let q := fun x : Variables X ↦ q₀+x.1.2.1
  let φ := fun x θ (s:ℝ) ↦ (q x,z (q x)+(s*x.2) • W x θ)
  ∃ (E₀ : X →L[ℝ] C(PrescribedPeriodCircle,Z)) (E' : X →L[ℝ] Y) (ψ' : Y) (z₁ z₂ : ℝ → Z),
    ‖E₀‖ ≤ 1 ∧ ‖E'‖ ≤ 1 ∧ (∀ θ h, E₀ h θ = profiles.perturbation h θ) ∧
    Continuous profiles.mode ∧ (ψ' : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.modeDerivative ∧
    (∀ h, (E' h : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.perturbationDerivative h) ∧
    (∀ x ∈ S, ∀ θ, ‖W x θ‖ ≤ supplementDyadic 30002) ∧
    (∀ x ∈ S, HasDerivAt z (z₁ (q x)) (q x) ∧ ‖z₁ (q x)‖ ≤ supplementDyadic 21200000 ∧
      HasDerivAt z₁ (z₂ (q x)) (q x) ∧ ‖z₂ (q x)‖ ≤ supplementDyadic 64000000) ∧
    (∀ x ∈ S, ∀ θ s, s ∈ Icc (0:ℝ) 1 → ContDiffAt ℝ 3 (Function.uncurry G) (φ x θ s) ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ‖iteratedFDeriv ℝ k (Function.uncurry G) (φ x θ s)‖ ≤ supplementDyadic 3000010) ∧
    let H := prescribedHopfOperator G z q₀ omega profiles
    H 0 0 = 0 ∧
    (∃ D₀ : (X × ℝ × ℝ) ≃L[ℝ] Y, HasFDerivAt (fun u ↦ H u 0) D₀.toContinuousLinearMap 0 ∧
      ‖D₀.symm.toContinuousLinearMap‖ < supplementDyadic 60800001 ∧
      supplementDyadic 60800001 < supplementDyadic 70000000) ∧
    ∃! u : X × ℝ × ℝ, ‖u‖ ≤ prescribedHopfRadius ∧ H u prescribedAmplitude = 0

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem raysFromJointField : PrescribedPeriodicSourceFromJetInput fun C F c a G z ↦
    ∃ profiles, PrescribedExactPeriodicProfiles 7 C F c a profiles ∧
      QuantitativeRays G z c.d.qStar c.d.omegaStar profiles := by
  unfold PrescribedPeriodicSourceFromJetInput
  intro Z E C F c a G z z₁ z₂ J J' X q₀ omega r w D ε field
    hConj ha hA hJConj hJ hJ' hDer hJ₁ hSize hJSize hBranch hField
  let Y := PrescribedStateL2 Z
  let U := (X × ℝ × ℝ) × ℝ
  let S := closedBall (0 : U) r
  let normalizedSpace : NormedSpace ℝ ↥X := Submodule.normedSpace X
  let completeNormalizedSpace : CompleteSpace ↥X := (periodicFirstModeComplete E C.conj a).2
  obtain ⟨profiles,E₀,E₁,E',ψ,ψ',D₀,hE₀,hE',hProfile,hMode,hModeNorm,hψRep,hψ'Rep,
      hERep,hE'Rep,hψ,hψ',hE,hE'Coeff,hInv,hLin,hZero⟩ :=
    FourierDerivativeBounds.sharpLiteralOperatorBundle 7 C F c a G z J J' hConj ha hJConj hJ hJ' hDer hJ₁ hSize hJSize
  let H := prescribedHopfOperator G z q₀ omega profiles
  let W (x : U) (θ : PrescribedPeriodCircle) := profiles.mode θ+profiles.perturbation x.1.1 θ
  have hPos (j : ℤ) : 0 < supplementDyadic j := zpow_pos (by norm_num) _
  have hr1 : r ≤ 1 := by
    calc
      r ≤ supplementDyadic 0 := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = 1 := by norm_num [supplementDyadic]
  have hNorm (x : U) (hx : x ∈ S) : ‖x‖ ≤ r := by
    exact (mem_closedBall_zero_iff : x ∈ closedBall (0 : U) r ↔ ‖x‖ ≤ r).mp hx
  have hMu (x : U) (hx : x ∈ S) : |x.1.2.1| ≤ r :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hNorm x hx)))
  have hW (x : U) (hx : x ∈ S) (θ : PrescribedPeriodCircle) : ‖W x θ‖ ≤ w := by
    have hh : ‖x.1.1‖ ≤ 1 :=
      (le_max_left _ _).trans ((le_max_left _ _).trans ((hNorm x hx).trans hr1))
    have hSmall : ‖profiles.perturbation x.1.1 θ‖ ≤ 1 := by
      rw [← hProfile x.1.1 θ]
      exact (@ForsytheCG.contractiveEvaluation (↥X) Z inferInstance normalizedSpace inferInstance
        inferInstance E₀ hE₀ x.1.1 θ).trans hh
    calc
      _ ≤ ‖profiles.mode θ‖+‖profiles.perturbation x.1.1 θ‖ := norm_add_le _ _
      _ ≤ 2*supplementDyadic 30000+1 :=
        add_le_add ((hModeNorm θ).trans (mul_le_mul_of_nonneg_left hSize (by norm_num))) hSmall
      _ ≤ _ := by
        have hp : 1 ≤ supplementDyadic 30000 := by
          change (1 : ℝ) ≤ (2 : ℝ) ^ (30000 : ℤ)
          rw [← zpow_zero (2 : ℝ)]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have hq : w = 4*supplementDyadic 30000 := by
          change supplementDyadic 30002 = _
          rw [show (4 : ℝ) = supplementDyadic 2 by norm_num [supplementDyadic]]
          exact (ForsytheCG.dyadicMul 2 30000).symm
        rw [hq]
        linarith only [hp]
  have hRay (x : U) (hx : x ∈ S) (θ : PrescribedPeriodCircle) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖(s*x.2) • W x θ‖ ≤ r*w := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hs.1]
    have he : |x.2| ≤ r := (le_max_right _ _).trans (hNorm x hx)
    exact mul_le_mul ((mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)).trans (by rwa [one_mul]))
      (hW x hx θ) (norm_nonneg _) (hPos _).le
  have hUnique := @FourierDerivativeBounds.uniqueForField (↥X) Z inferInstance
    normalizedSpace completeNormalizedSpace inferInstance inferInstance inferInstance
    G z z₁ z₂ q₀ omega profiles E₀ E' ψ' D₀ hE₀ hE' (fun θ h ↦ hProfile h θ)
    hMode hψ'Rep hE'Rep hW (fun x hx ↦ (hBranch x.1.2.1 (hMu x hx)).2)
    (fun x hx θ s hs ↦ hField x.1.2.1 (hMu x hx) _ (hRay x hx θ s hs))
    (hInv.trans supplementHopfInverseScalars.2) hLin hZero
  refine ⟨profiles,⟨E₀,E₁,E',ψ,ψ',hE₀,hE',hProfile,hMode,hModeNorm,hψRep,hψ'Rep,
    hERep,hE'Rep,hψ,hψ',hE,hE'Coeff⟩,E₀,E',ψ',z₁,z₂,hE₀,hE',fun θ x ↦ hProfile x θ,
    hMode,hψ'Rep,hE'Rep,hW,fun x hx ↦ (hBranch x.1.2.1 (hMu x hx)).2,
    fun x hx θ s hs ↦ hField x.1.2.1 (hMu x hx) _ (hRay x hx θ s hs),
    hZero,⟨D₀,hLin,hInv,supplementHopfInverseScalars.2⟩,?_⟩
  have hRadius : prescribedHopfRadius = supplementDyadic (-359999999) :=
    supplementHopfContractionScalars.1
  rw [hRadius]
  exact hUnique

end KrylovAnalysis.FourierHessian
