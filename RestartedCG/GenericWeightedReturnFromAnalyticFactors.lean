module

public import RestartedCG.GenericWeightedReturnFromAnalyticFactorsStatement
public import RestartedCG.GenericWeightedReturn

@[expose] public section


namespace RestartedCG

open Filter ProofProject
open scoped Topology

theorem genericWeightedReturnFromAnalyticFactors : GenericWeightedReturnFromAnalyticFactors := by
  intro m q₀ z₀ raw factors g base hFactors hG hFace hRaw
  let difference (x : GenericWeightedPoint m) := factors x - g x.1
  have hFst : AnalyticAt ℝ (Prod.fst : GenericWeightedPoint m → ℝ × GenericWeightedState m) base :=
    analyticAt_fst
  have hG' : AnalyticAt ℝ g base.1 := hG
  have hDiff : AnalyticAt ℝ difference base := hFactors.sub (hG'.comp hFst)
  have hZero : ∀ᶠ y in 𝓝 (q₀, z₀), difference (y, 0) = 0 := hFace.mono fun y h ↦ by
    simp only [difference, h, sub_self]
  have hFirst : AnalyticAt ℝ (fun x ↦ (difference x).1) base := analyticAt_fst.comp hDiff
  have hMid : AnalyticAt ℝ (fun x ↦ (difference x).2.1) base :=
    analyticAt_fst.comp (analyticAt_snd.comp hDiff)
  have hLast : AnalyticAt ℝ (fun x ↦ (difference x).2.2) base :=
    analyticAt_snd.comp (analyticAt_snd.comp hDiff)
  obtain ⟨r₁, hr₁, h₁⟩ := exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero_at hFirst
    (hZero.mono fun y hy ↦ by rw [hy]; rfl)
  choose r₂ hr₂ h₂ using fun j : Fin m ↦
    exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero_at ((analyticAt_pi_iff.mp hMid) j)
      (hZero.mono fun y hy ↦ by rw [hy]; rfl)
  choose r₃ hr₃ h₃ using fun h : Fin 2 ↦
    exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero_at ((analyticAt_pi_iff.mp hLast) h)
      (hZero.mono fun y hy ↦ by rw [hy]; rfl)
  let r (x : GenericWeightedPoint m) : GenericWeightedState m :=
    (r₁ x, fun j ↦ r₂ j x, fun h ↦ r₃ h x)
  have hr : AnalyticAt ℝ r base := hr₁.prod ((AnalyticAt.pi hr₂).prod (AnalyticAt.pi hr₃))
  apply genericWeightedReturnCommonDomain m q₀ z₀ raw r g hr hG
  filter_upwards [hRaw, h₁, eventually_all.mpr h₂, eventually_all.mpr h₃] with x hx h1 h2 h3
  have hR : difference x = x.2 • r x := by
    refine Prod.ext h1 (Prod.ext ?_ ?_)
    · funext j
      exact h2 j
    · funext h
      exact h3 h
  have hF : factors x = g x.1 + x.2 • r x :=
    sub_eq_iff_eq_add.mp hR |>.trans (add_comm _ _)
  rw [hx, hF]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change x.1.2.1 + x.2 * ((g x.1).1 + x.2 * (r x).1) = _
    ring
  · funext j
    change x.2 * x.1.2.2.1 j + x.2^2 * ((g x.1).2.1 j + x.2 * (r x).2.1 j) =
      x.2 * x.1.2.2.1 j + x.2^2 * (g x.1).2.1 j + x.2^3 * (r x).2.1 j
    ring
  · funext h
    change x.2^2 * x.1.2.2.2 h + x.2^3 * ((g x.1).2.2 h + x.2 * (r x).2.2 h) =
      x.2^2 * x.1.2.2.2 h + x.2^3 * (g x.1).2.2 h + x.2^4 * (r x).2.2 h
    ring

end RestartedCG
