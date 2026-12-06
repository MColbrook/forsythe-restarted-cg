module

public import ProofProject.SixNodeOneFaceEndpointTransverseProductCoprime

@[expose] public section


/-!
# Signed one-face paths from quadratic-order weight allocations

A collision allocation is most useful at a one-face endpoint after its
parameter has been squared. The resulting weight curve has zero first jet,
while the missing weight is the square of the signed amplitude. This file
packages the elementary passage from such a weight curve to the one-face chart path used by the endpoint continuation argument.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators
open Asymptotics

/-- A mass-one weight curve with zero first jet lifts to the signed one-face
chart with pure vertical first jet.  At every parameter where its deleted
coordinate is `q²`, the lift reconstructs the weight exactly. -/
theorem exists_sixNodeOneFaceSignedPath_of_weightCurve_raw
    {base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (W : ℝ → Fin 6 → ℝ)
    (hWSum : ∀ q, ∑ i : Fin 6, W q i = 1)
    (hWzero : W 0 = base)
    (hWderiv : HasDerivAt W 0 0) :
    ∃ p : ℝ → SixNodeOneFaceWeightChartSpace alpha,
      p 0 = sixNodeOneFaceWeightChartOrigin alpha ∧
      HasDerivAt p (0, 1) 0 ∧
      (∀ q, (p q).2 = q) ∧
      ∀ q, W q alpha = q ^ 2 →
        sixNodeOneFaceWeight base alpha pivot (p q) = W q := by
  let retained : ℝ → sixNodeOneFaceRetainedTangent alpha := fun q ↦
    sixNodeOneFaceRetainedOfWeight base alpha pivot hbaseAlpha hap
      hbaseSum (W q) (hWSum q)
  let p : ℝ → SixNodeOneFaceWeightChartSpace alpha := fun q ↦
    (retained q, q)
  have hWalphaDeriv : HasDerivAt (fun q : ℝ ↦ W q alpha) 0 0 := by
    simpa using hasDerivAt_pi.1 hWderiv alpha
  have hsingleAlpha : HasDerivAt
      (fun q ↦ (Pi.single alpha (W q alpha) : Fin 6 → ℝ))
        (0 : Fin 6 → ℝ) (0 : ℝ) := by
    apply hasDerivAt_pi.2
    intro i
    simp only [Pi.single_apply]
    split_ifs
    · exact hWalphaDeriv
    · exact hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))
  have hsinglePivot : HasDerivAt
      (fun q ↦ (Pi.single pivot (W q alpha) : Fin 6 → ℝ))
        (0 : Fin 6 → ℝ) (0 : ℝ) := by
    apply hasDerivAt_pi.2
    intro i
    simp only [Pi.single_apply]
    split_ifs
    · exact hWalphaDeriv
    · exact hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))
  have hraw : HasDerivAt
      (fun q ↦ sixNodeOneFaceRetainedRaw base alpha pivot (W q)) 0 0 := by
    apply hasDerivAt_pi.2
    intro i
    have hWi := hasDerivAt_pi.1 hWderiv i
    have hAi := hasDerivAt_pi.1 hsingleAlpha i
    have hPi := hasDerivAt_pi.1 hsinglePivot i
    unfold sixNodeOneFaceRetainedRaw
    convert
      ((hWi.sub (hasDerivAt_const (x := (0 : ℝ)) (c := base i))).sub hAi).add hPi
        using 1 <;>
      simp [Pi.sub_apply, Pi.add_apply]
  have hretained : HasDerivAt retained 0 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero] at hraw ⊢
    apply IsLittleO.of_norm_left
    have hn := hraw.norm_left
    change (fun x ↦ ‖((retained (0 + x) - retained 0 - x • 0 :
      sixNodeOneFaceRetainedTangent alpha) : Fin 6 → ℝ)‖) =o[nhds 0]
        fun h : ℝ ↦ h
    simpa only [retained, sixNodeOneFaceRetainedOfWeight,
      Submodule.coe_sub, Submodule.coe_zero, Submodule.coe_smul,
      Pi.zero_apply, sub_zero, smul_zero] using hn
  refine ⟨p, ?_, hretained.prodMk (hasDerivAt_id (x := (0 : ℝ))),
    fun _ ↦ rfl, ?_⟩
  · apply Prod.ext
    · apply Subtype.ext
      funext i
      simp [p, retained, sixNodeOneFaceRetainedOfWeight,
        sixNodeOneFaceRetainedRaw, sixNodeOneFaceWeightChartOrigin,
        hWzero, hbaseAlpha]
    · rfl
  · intro q hq
    funext i
    unfold p retained sixNodeOneFaceRetainedOfWeight
      sixNodeOneFaceRetainedRaw sixNodeOneFaceWeight
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hq]
    simp only [Pi.single_apply]
    split_ifs <;> ring

/-- Global-coordinate specialization of the raw signed lift. -/
theorem exists_sixNodeOneFaceSignedPath_of_weightCurve
    {base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (W : ℝ → Fin 6 → ℝ)
    (hWSum : ∀ q, ∑ i : Fin 6, W q i = 1)
    (hWzero : W 0 = base)
    (hWalpha : ∀ q, W q alpha = q ^ 2)
    (hWderiv : HasDerivAt W 0 0) :
    ∃ p : ℝ → SixNodeOneFaceWeightChartSpace alpha,
      p 0 = sixNodeOneFaceWeightChartOrigin alpha ∧
      HasDerivAt p (0, 1) 0 ∧
      (∀ q, (p q).2 = q) ∧
      ∀ q, sixNodeOneFaceWeight base alpha pivot (p q) = W q := by
  obtain ⟨p, hpzero, hpderiv, hpsnd, hweight⟩ :=
    exists_sixNodeOneFaceSignedPath_of_weightCurve_raw
      hbaseAlpha hap hbaseSum W hWSum hWzero hWderiv
  exact ⟨p, hpzero, hpderiv, hpsnd, fun q ↦ hweight q (hWalpha q)⟩

/-- Germ-coordinate specialization: a locally normalized deleted coordinate
gives a locally exact signed lift. -/
theorem exists_sixNodeOneFaceSignedPath_of_weightCurve_eventually
    {base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (W : ℝ → Fin 6 → ℝ)
    (hWSum : ∀ q, ∑ i : Fin 6, W q i = 1)
    (hWzero : W 0 = base)
    (hWalpha : ∀ᶠ q in nhds 0, W q alpha = q ^ 2)
    (hWderiv : HasDerivAt W 0 0) :
    ∃ p : ℝ → SixNodeOneFaceWeightChartSpace alpha,
      p 0 = sixNodeOneFaceWeightChartOrigin alpha ∧
      HasDerivAt p (0, 1) 0 ∧
      (∀ q, (p q).2 = q) ∧
      ∀ᶠ q in nhds 0,
        sixNodeOneFaceWeight base alpha pivot (p q) = W q := by
  obtain ⟨p, hpzero, hpderiv, hpsnd, hweight⟩ :=
    exists_sixNodeOneFaceSignedPath_of_weightCurve_raw
      hbaseAlpha hap hbaseSum W hWSum hWzero hWderiv
  refine ⟨p, hpzero, hpderiv, hpsnd, ?_⟩
  filter_upwards [hWalpha] with q hq
  exact hweight q hq

end

end ProofProject
