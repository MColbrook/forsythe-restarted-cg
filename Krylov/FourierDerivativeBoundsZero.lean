module
public import RestartedCG.PrescribedHopfNewtonForField

@[expose] public section
noncomputable section
open ForsytheCG Set Metric MeasureTheory
open scoped ContDiff
namespace KrylovAnalysis.FourierDerivativeBounds

def UniqueForField : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z],
  ∀ (G : ℝ → Z → Z) (z z₁ z₂ : ℝ → Z) (q₀ omega : ℝ)
    (profiles : PrescribedHopfProfiles X Z),
    let E := X × ℝ × ℝ
    let U := E × ℝ
    let Y := PrescribedStateL2 Z
    let S := closedBall (0 : U) (supplementDyadic (-350000000))
    let H := prescribedHopfOperator G z q₀ omega profiles
    let field := fun p : ℝ × Z ↦ G p.1 p.2
    let q := fun x : U ↦ q₀+x.1.2.1
    let W := fun (x : U) θ ↦ profiles.mode θ + profiles.perturbation x.1.1 θ
    let φ := fun (x : U) θ (s : ℝ) ↦ (q x, z (q x) + (s*x.2) • W x θ)
    let D := supplementDyadic 3000010
    ∀ (E₀ : X →L[ℝ] C(PrescribedPeriodCircle,Z))
      (E' : X →L[ℝ] Y) (ψ' : Y) (D₀ : E ≃L[ℝ] Y),
      ‖E₀‖ ≤ 1 → ‖E'‖ ≤ 1 →
      (∀ θ h, E₀ h θ = profiles.perturbation h θ) → Continuous profiles.mode →
      (ψ' : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.modeDerivative →
      (∀ h : X, (E' h : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.perturbationDerivative h) →
      (∀ x ∈ S, ∀ θ, ‖W x θ‖ ≤ supplementDyadic 30002) →
      (∀ x ∈ S, HasDerivAt z (z₁ (q x)) (q x) ∧ ‖z₁ (q x)‖ ≤ supplementDyadic 21200000 ∧
        HasDerivAt z₁ (z₂ (q x)) (q x) ∧ ‖z₂ (q x)‖ ≤ supplementDyadic 64000000) →
      (∀ x ∈ S, ∀ θ s, s ∈ Icc (0 : ℝ) 1 →
        ContDiffAt ℝ 3 field (φ x θ s) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ‖iteratedFDeriv ℝ k field (φ x θ s)‖ ≤ D) →
      ‖D₀.symm.toContinuousLinearMap‖ < supplementDyadic 70000000 →
      HasFDerivAt (fun u ↦ H u 0) D₀.toContinuousLinearMap 0 → H 0 0 = 0 →
      ∃! u : E, ‖u‖ ≤ supplementDyadic (-359999999) ∧ H u prescribedAmplitude = 0

/-- The residual on the closed ball agrees almost everywhere with its pointwise formula. The
uniqueness proof uses the prescribed Newton contraction of Colbrook, Stepaniants and Townsend
in `RestartedCG.PrescribedHopfNewtonForField`. -/
theorem uniqueForField : UniqueForField := by
  intro X Z _ _ _ _ _ _ G z z₁ z₂ q₀ omega profiles E U Y S H field q W φ D E₀ E' ψ' D₀
    hE₀ hE' hProfile hMode hψ' hE'rep hW hEq hField hInv hLin hZero
  obtain ⟨hMem,u,hu,hUnique⟩ := prescribedHopfNewtonForField X Z G z z₁ z₂ q₀ omega profiles
    E₀ E' ψ' D₀ hE₀ hE' hProfile hMode hψ' hE'rep hW hEq hField hInv.le hLin hZero
  have hR : prescribedHopfRadius = supplementDyadic (-359999999) :=
    supplementHopfContractionScalars.1
  rw [← hR]
  refine ⟨u,⟨hu.1,hu.2.1⟩,?_⟩
  rintro v ⟨hv,hv0⟩
  have hε : 0 < prescribedAmplitude := zpow_pos (by norm_num) _
  have hεr : prescribedAmplitude ≤ supplementDyadic (-350000000) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hS : (v,prescribedAmplitude) ∈ S := by
    rw [mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hε]
    exact max_le (hv.trans supplementHopfContractionScalars.2.2.1.le) hεr
  have hM := hMem _ hS
  have hL : hM.toLp _ = (0 : Y) := by
    simpa only [H,prescribedHopfOperator,dite_eq_left hM] using hv0
  have hAE := hM.coeFn_toLp
  rw [hL] at hAE
  exact hUnique v ⟨hv,hv0,hAE.symm.trans (Lp.coeFn_zero Z 2 (volume : Measure PrescribedPeriodCircle))⟩
end KrylovAnalysis.FourierDerivativeBounds

#print axioms KrylovAnalysis.FourierDerivativeBounds.uniqueForField
