module

public import RestartedCG.QuarticExamplePhaseStatement
public import RestartedCG.HarmonicPhase
public import RestartedCG.QuarticExampleContractions

@[expose] public section


open Polynomial Filter
open scoped Topology

namespace ForsytheCG

theorem prescribedPhaseVisibleNonconvergence : PrescribedPhaseVisibleNonconvergence := by
  intro a aObs y error T q ξ Δ' hT ha haPeriod hFourier hroot hΔ haObs herr hy
  have hvar : ∃ φ, a φ ≠ a 0 := by
    by_contra! hconst
    have hInt : (∫ θ in (0 : ℝ)..(2 * Real.pi), a (T * θ / (2 * Real.pi)) * Real.cos θ) = 0 := by
      simp only [hconst]
      rw [intervalIntegral.integral_const_mul]
      simp
    rw [hInt, mul_zero] at hFourier
    exact (ne_of_gt prescribedCGScales.1) hFourier.symm
  obtain ⟨φ, hφ⟩ := hvar
  let N := prescribedStart - 1
  let profile (j : ℕ) := a (prescribedHarmonicTime j)
  obtain ⟨j₁, hj₁, ha₁⟩ := harmonicPhaseAccumulation N aObs profile a T hT ha haPeriod
    (fun _ ↦ rfl) haObs 0
  obtain ⟨j₂, hj₂, ha₂⟩ := harmonicPhaseAccumulation N aObs profile a T hT ha haPeriod
    (fun _ ↦ rfl) haObs φ
  let F := prescribedCoreWeight q ξ Δ'
  have hF : Continuous F := by
    change Continuous (fun x : ℝ ↦ (ξ - x) * (ProofProject.restartFourQ q).eval ξ / Δ')
    fun_prop
  have hQ : (ProofProject.restartFourQ q).eval ξ ≠ 0 := by
    rw [ProofProject.restartFourFminus, eval_sub, eval_mul, eval_C, sub_eq_zero] at hroot
    intro hz
    rw [hz, mul_zero] at hroot
    have hC : 0 < ProofProject.restartFourC := by norm_num [ProofProject.restartFourC]
    exact hC.ne' hroot.symm
  have hdiff : F (a 0) ≠ F (a φ) := by
    intro he
    dsimp only [F, prescribedCoreWeight] at he
    have hc := (div_left_inj' hΔ).mp he
    have hd : (a φ - a 0) * (ProofProject.restartFourQ q).eval ξ = 0 := by
      nlinarith only [hc]
    exact hφ (sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_right hQ))
  have hlim (θ : ℝ) (j : ℕ → ℕ) (hj : Tendsto j atTop atTop)
      (ha' : Tendsto (aObs ∘ j) atTop (𝓝 (a θ))) :
      Tendsto (fun n ↦ (y (j n)) ^ 2) atTop (𝓝 (F (a θ))) := by
    have h₁ : Tendsto (fun n ↦ F (aObs (j n))) atTop (𝓝 (F (a θ))) :=
      hF.continuousAt.tendsto.comp ha'
    have h₂ : Tendsto (fun n ↦ error (j n)) atTop (𝓝 0) := herr.comp hj
    have h₃ := h₁.add h₂
    simpa only [F, ← hy, add_zero] using h₃
  exact ⟨F (a 0), F (a φ), hdiff, j₁, j₂, hj₁, hj₂, hlim 0 j₁ hj₁ ha₁, hlim φ j₂ hj₂ ha₂⟩

end ForsytheCG