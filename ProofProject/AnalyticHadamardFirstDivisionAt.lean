module

public import ProofProject.AnalyticCoordinateHadamard
public import ProofProject.AnalyticUniformC1Tube

@[expose] public section


/-!
# First-order analytic Hadamard division at an arbitrary passive base

The distinguished scalar coordinate is centred at zero, while the passive
variables may be centred at any point. This is the form used by the real
scale: a moving-face defect which vanishes at scale zero has one
analytic factor of the scale. A compact-ball corollary records the uniform
`O(|t|)` estimate used by the visible-coordinate shadow.
-/

namespace ProofProject

noncomputable section

open Filter Set

variable {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Analytic first-order division in the last coordinate when the passive
variables are centred at an arbitrary point. -/
theorem exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero_at
    {f : P × ℝ → ℝ} {p₀ : P}
    (hf : AnalyticAt ℝ f (p₀, 0))
    (hface : ∀ᶠ p in nhds p₀, f (p, 0) = 0) :
    ∃ q : P × ℝ → ℝ,
      AnalyticAt ℝ q (p₀, 0) ∧
      ∀ᶠ x in nhds (p₀, 0), f x = x.2 * q x := by
  let translate : P × ℝ → P × ℝ := fun x ↦ (p₀ + x.1, x.2)
  let untranslate : P × ℝ → P × ℝ := fun x ↦ (x.1 - p₀, x.2)
  let g : P × ℝ → ℝ := f ∘ translate
  have htranslateAnalytic : AnalyticAt ℝ translate 0 := by
    dsimp only [translate]
    exact (analyticAt_const.add analyticAt_fst).prod analyticAt_snd
  have htranslateZero : translate 0 = (p₀, 0) := by
    simp [translate]
  have hg : AnalyticAt ℝ g 0 :=
    hf.comp_of_eq htranslateAnalytic htranslateZero
  have hbaseTendsto : Tendsto (fun p : P ↦ p₀ + p)
      (nhds 0) (nhds p₀) := by
    have h : ContinuousAt (fun p : P ↦ p₀ + p) 0 := by fun_prop
    simpa using h.tendsto
  have hgface : ∀ᶠ p in nhds (0 : P), g (p, 0) = 0 := by
    filter_upwards [hbaseTendsto.eventually hface] with p hp
    simpa only [g, Function.comp_apply, translate] using hp
  obtain ⟨q₀, hq₀, hdiv₀⟩ :=
    exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero hg hgface
  let q : P × ℝ → ℝ := q₀ ∘ untranslate
  have huntranslateAnalytic : AnalyticAt ℝ untranslate (p₀, 0) := by
    dsimp only [untranslate]
    exact (analyticAt_fst.sub analyticAt_const).prod analyticAt_snd
  have huntranslateBase : untranslate (p₀, 0) = 0 := by
    simp [untranslate]
  have hq : AnalyticAt ℝ q (p₀, 0) :=
    hq₀.comp_of_eq huntranslateAnalytic huntranslateBase
  have huntranslateTendsto : Tendsto untranslate
      (nhds (p₀, 0)) (nhds 0) := by
    rw [← huntranslateBase]
    exact huntranslateAnalytic.continuousAt
  refine ⟨q, hq, ?_⟩
  filter_upwards [huntranslateTendsto.eventually hdiv₀] with x hx
  have htranslateInverse : translate (untranslate x) = x := by
    apply Prod.ext
    · simp [translate, untranslate]
    · rfl
  change f x = x.2 * q₀ (untranslate x)
  have hx' : g (untranslate x) =
      (untranslate x).2 * q₀ (untranslate x) := hx
  simpa only [g, Function.comp_apply, htranslateInverse, untranslate] using hx'

/-- A moving-face analytic defect is uniformly `O(|t|)` on one closed ball
about its passive base and zero distinguished coordinate. -/
theorem exists_closedBall_abs_le_const_mul_last_of_analyticAt_face_zero
    [FiniteDimensional ℝ P]
    {f : P × ℝ → ℝ} {p₀ : P}
    (hf : AnalyticAt ℝ f (p₀, 0))
    (hface : ∀ᶠ p in nhds p₀, f (p, 0) = 0) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 ≤ C ∧
      ∀ x ∈ Metric.closedBall (p₀, (0 : ℝ)) ρ,
        |f x| ≤ C * |x.2| := by
  obtain ⟨q, hq, hdiv⟩ :=
    exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero_at hf hface
  obtain ⟨ρq, C, hρq, hC, hqBound, _hqLipschitz⟩ :=
    AnalyticAt.exists_uniform_value_fderiv_closedBall hq
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhds_iff.mp hdiv
  let ρ := min ρq (ε / 2)
  have hρ : 0 < ρ := lt_min hρq (by linarith)
  have hρε : ρ < ε := (min_le_right ρq (ε / 2)).trans_lt (by linarith)
  have hρq' : ρ ≤ ρq := min_le_left _ _
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro x hx
  have hxε : x ∈ Metric.ball (p₀, (0 : ℝ)) ε :=
    Metric.closedBall_subset_ball hρε hx
  have hxq : x ∈ Metric.closedBall (p₀, (0 : ℝ)) ρq :=
    Metric.closedBall_subset_closedBall hρq' hx
  have hfx : f x = x.2 * q x := hεball hxε
  rw [hfx, abs_mul]
  calc
    |x.2| * |q x| ≤ |x.2| * C :=
      mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using
        (hqBound x hxq).2.1) (abs_nonneg x.2)
    _ = C * |x.2| := mul_comm _ _

end

end ProofProject
