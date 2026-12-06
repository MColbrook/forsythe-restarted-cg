module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section


/-!
# Analyticity of a uniquely selected inverse branch

This module gives a small glue lemma used for algebraic root branches. A
branch is selected by unique existence in an open collar. At a simple root,
the inverse function theorem supplies a local analytic inverse; injectivity on
the collar identifies that local inverse with the selected branch.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped Topology

/-- The unique preimage of `y` lying in `s`, with an arbitrary fallback when
there is no unique such preimage. -/
def uniqueInverseIn (phi : ℝ → ℝ) (s : Set ℝ) (y : ℝ) : ℝ :=
  by
    classical
    exact if h : ∃! x, x ∈ s ∧ phi x = y then h.choose else 0

theorem uniqueInverseIn_spec
    {phi : ℝ → ℝ} {s : Set ℝ} {y : ℝ}
    (h : ∃! x, x ∈ s ∧ phi x = y) :
    uniqueInverseIn phi s y ∈ s ∧ phi (uniqueInverseIn phi s y) = y := by
  classical
  rw [uniqueInverseIn, dif_pos h]
  exact h.choose_spec.1

theorem uniqueInverseIn_eq_of_injOn
    {phi : ℝ → ℝ} {s : Set ℝ} (hinj : Set.InjOn phi s)
    {y x : ℝ} (hx : x ∈ s) (hxy : phi x = y) :
    uniqueInverseIn phi s y = x := by
  classical
  have hu : ∃! z, z ∈ s ∧ phi z = y := by
    refine ⟨x, ⟨hx, hxy⟩, ?_⟩
    intro z hz
    exact hinj hz.1 hx (hz.2.trans hxy.symm)
  rw [uniqueInverseIn, dif_pos hu]
  exact (hu.choose_spec.2 x ⟨hx, hxy⟩).symm

/-- A uniquely selected inverse branch is analytic at every simple preimage
inside its open collar. -/
theorem analyticAt_uniqueInverseIn_of_injOn
    {phi : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (hinj : Set.InjOn phi s) {y x : ℝ}
    (hx : x ∈ s) (hxy : phi x = y)
    (hphi : AnalyticAt ℝ phi x) (hderiv : deriv phi x ≠ 0) :
    AnalyticAt ℝ (uniqueInverseIn phi s) y := by
  let r := hphi.hasStrictDerivAt.localInverse phi (deriv phi x) x hderiv
  have hrAnalytic : AnalyticAt ℝ r y := by
    simpa [r, hxy] using hphi.analyticAt_localInverse hderiv
  have hrRight : ∀ᶠ z in 𝓝 y, phi (r z) = z := by
    simpa [r, hxy] using
      (hphi.hasStrictDerivAt.eventually_right_inverse hderiv)
  have hrTendsto : Tendsto r (𝓝 y) (𝓝 x) := by
    have hry : r y = x := by
      rw [← hxy]
      exact HasStrictFDerivAt.localInverse_apply_image _
    rw [← hry]
    exact hrAnalytic.continuousAt
  have hrMem : ∀ᶠ z in 𝓝 y, r z ∈ s :=
    hrTendsto.eventually (hs.mem_nhds hx)
  apply hrAnalytic.congr
  filter_upwards [hrRight, hrMem] with z hz hzs
  exact (uniqueInverseIn_eq_of_injOn hinj hzs hz).symm

/-- Pointwise version on a parameter set. -/
theorem analyticOnNhd_uniqueInverseIn_of_injOn
    {phi : ℝ → ℝ} {s t : Set ℝ} (hs : IsOpen s)
    (hinj : Set.InjOn phi s)
    (hpreimage : ∀ y ∈ t, ∃ x ∈ s, phi x = y)
    (hanalytic : ∀ x ∈ s, AnalyticAt ℝ phi x)
    (hderiv : ∀ x ∈ s, deriv phi x ≠ 0) :
    AnalyticOnNhd ℝ (uniqueInverseIn phi s) t := by
  intro y hy
  obtain ⟨x, hx, hxy⟩ := hpreimage y hy
  exact analyticAt_uniqueInverseIn_of_injOn hs hinj hx hxy
    (hanalytic x hx) (hderiv x hx)

end

end ProofProject
