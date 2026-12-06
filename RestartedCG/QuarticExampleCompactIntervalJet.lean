module

public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Comp

@[expose] public section


open Set Filter MeasureTheory
open scoped ContDiff Topology

namespace ForsytheCG

/-- A joint C¹ integrand on the compact unit strip can be differentiated
in the state variable. The estimates use the bounds on the central strip. -/
theorem prescribedCompactIntervalJet
    {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (f : ℝ × X → Y) (x : X) (C : ℝ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 1 f (t, x))
    (hvalue : ∀ t ∈ Icc (0 : ℝ) 1, ‖f (t, x)‖ ≤ C)
    (hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(fderiv ℝ f (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ X)‖ ≤ C) :
    let g := fun y : X ↦ ∫ t in (0 : ℝ)..1, f (t, y)
    ‖g x‖ ≤ C ∧ DifferentiableAt ℝ g x ∧ ‖fderiv ℝ g x‖ ≤ C := by
  let I := ContinuousLinearMap.inr ℝ ℝ X
  let P := (ContinuousLinearMap.compL ℝ X (ℝ × X) Y).flip I
  let D (y : X) (t : ℝ) := P (fderiv ℝ f (t, y))
  let H : Set (ℝ × X) := {p | ContDiffAt ℝ 1 f p ∧ ‖D p.2 p.1‖ < C + 1}
  have hstrip : Icc (0 : ℝ) 1 ×ˢ ({x} : Set X) ⊆ interior H := by
    intro p hp
    obtain ⟨t, y⟩ := p
    have ht := hp.1
    have hy : y = x := hp.2
    subst y
    apply mem_interior_iff_mem_nhds.mpr
    obtain ⟨U, hU, htx, hFU⟩ := (hf t ht).contDiffOn' (le_refl _) (by simp)
    have hF : ContDiffOn ℝ 1 f U := by simpa using hFU
    have hD := (P.continuous.continuousAt.comp ((hf t ht).continuousAt_fderiv (by norm_num))).norm
    have hLt : ‖D x t‖ < C + 1 := (hderiv t ht).trans_lt (by linarith)
    filter_upwards [hU.mem_nhds htx, hD.preimage_mem_nhds (Iio_mem_nhds hLt)] with y hy hd
    exact ⟨(hF y hy).contDiffAt (hU.mem_nhds hy), hd⟩
  obtain ⟨u, v, hu, hv, hsu, hxv, huv⟩ := generalized_tube_lemma isCompact_Icc
    isCompact_singleton isOpen_interior hstrip
  have hx : x ∈ v := hxv (mem_singleton x)
  have hreg (y : X) (hy : y ∈ v) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ 1 f (t, y) ∧ ‖D y t‖ < C + 1 :=
    show (t, y) ∈ H from (interior_subset : interior H ⊆ H) (huv ⟨hsu ht, hy⟩)
  have hFct (y : X) (hy : y ∈ v) :
      ContinuousOn (fun t : ℝ ↦ f (t, y)) (Icc 0 1) := by
    intro t ht
    have he : ContinuousAt (fun s : ℝ ↦ (s, y)) t := by fun_prop
    exact (((hreg y hy t ht).1.continuousAt).comp (x := t) he).continuousWithinAt
  have hDct (y : X) (hy : y ∈ v) : ContinuousOn (D y) (Icc 0 1) := by
    intro t ht
    have he : ContinuousAt (fun s : ℝ ↦ (s, y)) t := by fun_prop
    have hfD := ((hreg y hy t ht).1.continuousAt_fderiv (by norm_num)).comp (x := t) he
    exact (P.continuous.continuousAt.comp hfD).continuousWithinAt
  have hFint (y : X) (hy : y ∈ v) : IntervalIntegrable (fun t ↦ f (t, y)) volume 0 1 :=
    (hFct y hy).intervalIntegrable_of_Icc zero_le_one
  have hDint : IntervalIntegrable (D x) volume 0 1 := (hDct x hx).intervalIntegrable_of_Icc zero_le_one
  have hFmeas : ∀ᶠ y in 𝓝 x, AEStronglyMeasurable (fun t ↦ f (t, y)) (volume.restrict (uIoc 0 1)) := by
    filter_upwards [hv.mem_nhds hx] with y hy
    simpa only [uIoc_of_le zero_le_one] using (hFint y hy).1.aestronglyMeasurable
  have hDmeas : AEStronglyMeasurable (D x) (volume.restrict (uIoc 0 1)) := by
    simpa only [uIoc_of_le zero_le_one] using hDint.1.aestronglyMeasurable
  have hDiff (t : ℝ) (ht : t ∈ Icc 0 1) (y : X) (hy : y ∈ v) :
      HasFDerivAt (fun y ↦ f (t, y)) (D y t) y := by
    have hEmb : HasFDerivAt (fun y : X ↦ (t, y)) I y := by
      have h := (I.hasFDerivAt (x := y)).const_add (t, (0 : X))
      simpa only [I, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using h
    exact ((hreg y hy t ht).1.differentiableAt (by norm_num)).hasFDerivAt.comp y hEmb
  have hIoc (t : ℝ) (ht : t ∈ uIoc (0 : ℝ) 1) : t ∈ Icc (0 : ℝ) 1 := by
    simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht
  have hG := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun y t ↦ f (t, y)) (F' := D) (μ := volume) (bound := fun _ ↦ C + 1)
    (hv.mem_nhds hx) hFmeas (hFint x hx) hDmeas
    (Filter.Eventually.of_forall fun t ht y hy ↦ (hreg y hy t (hIoc t ht)).2.le)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t ht y hy ↦ hDiff t (hIoc t ht) y hy)
  refine ⟨?_, hG.differentiableAt, ?_⟩
  · have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := C)
      (fun t ht ↦ hvalue t (hIoc t ht))
    simpa only [sub_zero, abs_one, mul_one] using h
  · rw [hG.fderiv]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1) (C := C)
            (f := D x) (fun t ht ↦ show ‖D x t‖ ≤ C from hderiv t (hIoc t ht))
    simpa only [sub_zero, abs_one, mul_one] using h

end ForsytheCG