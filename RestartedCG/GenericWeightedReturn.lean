module

public import RestartedCG.GenericWeightedReturnStatement

@[expose] public section


namespace RestartedCG

open Filter ProofProject
open scoped Topology

theorem genericWeightedReturnExpansion : genericWeightedReturnStatement := by
  intro m q₀ z₀ raw r g
  dsimp only
  intro hr hg hraw
  let base : GenericWeightedPoint m := ((q₀, z₀), 0)
  let v : GenericWeightedPoint m → GenericWeightedState m := g ∘ Prod.fst
  let R (x : GenericWeightedPoint m) : GenericWeightedState m :=
    ((r x).1, (1 + x.2) • (r x).2.1 + (v x).2.1,
      x.1.2.2.2 + (2 + x.2) • (v x).2.2 + (1 + x.2) ^ 2 • (r x).2.2)
  have hproj : AnalyticAt ℝ (Prod.fst : GenericWeightedPoint m → ℝ × GenericWeightedState m) base :=
    analyticAt_fst
  have hg' : AnalyticAt ℝ g base.1 := hg
  have hv : AnalyticAt ℝ v base := hg'.comp hproj
  have hscale : AnalyticAt ℝ (fun x : GenericWeightedPoint m ↦ x.2) base := analyticAt_snd
  have hstate : AnalyticAt ℝ (fun x : GenericWeightedPoint m ↦ x.1.2) base :=
    analyticAt_snd.comp analyticAt_fst
  have hscale₁ : AnalyticAt ℝ (fun x : GenericWeightedPoint m ↦ 1 + x.2) base :=
    analyticAt_const.add hscale
  have hscale₂ : AnalyticAt ℝ (fun x : GenericWeightedPoint m ↦ 2 + x.2) base :=
    analyticAt_const.add hscale
  have hR : AnalyticAt ℝ R base := by
    have hr' : AnalyticAt ℝ r base := hr
    have hA : AnalyticAt ℝ (fun x ↦ (r x).1) base := analyticAt_fst.comp hr'
    have hN₁ : AnalyticAt ℝ (fun x ↦ (r x).2.1) base := analyticAt_fst.comp (analyticAt_snd.comp hr')
    have hN₂ : AnalyticAt ℝ (fun x ↦ (v x).2.1) base := analyticAt_fst.comp (analyticAt_snd.comp hv)
    have hE₀ : AnalyticAt ℝ (fun x ↦ x.1.2.2.2) base := analyticAt_snd.comp (analyticAt_snd.comp hstate)
    have hE₁ : AnalyticAt ℝ (fun x ↦ (v x).2.2) base := analyticAt_snd.comp (analyticAt_snd.comp hv)
    have hE₂ : AnalyticAt ℝ (fun x ↦ (r x).2.2) base := analyticAt_snd.comp (analyticAt_snd.comp hr')
    exact hA.prod (((hscale₁.smul hN₁).add hN₂).prod
      ((hE₀.add (hscale₂.smul hE₁)).add ((hscale₁.pow 2).smul hE₂)))
  obtain ⟨ρ, C, hρ, hC, hbound, _⟩ := hR.exists_uniform_value_fderiv_closedBall
  refine ⟨R, ρ, C, hρ, hC, hR, hbound, ?_⟩
  filter_upwards [hraw] with x hx
  intro n hn ht
  have hnreal : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  simp only [genericWeightedReturn, hx, R, v, Function.comp_def, Prod.add_def, Prod.smul_def,
    smul_eq_mul, ht]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hnreal]
    ring
  · funext g
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hnreal]
    ring

theorem genericWeightedReturnCommonDomain : genericWeightedReturnCommonDomainStatement := by
  intro m q₀ z₀ raw r g
  dsimp only
  intro hr hg hraw
  let Center := (q₀, z₀)
  let Base : GenericWeightedPoint m := (Center, 0)
  obtain ⟨R, ρ₀, C, hρ₀, hC, _, hB, hExp⟩ := genericWeightedReturnExpansion m q₀ z₀ raw r g hr hg hraw
  obtain ⟨δ, hδ, hDomain⟩ := Metric.mem_nhds_iff.mp hExp
  let d := min ρ₀ δ
  let ρ := d / 2
  have hd : 0 < d := lt_min hρ₀ hδ
  have hρ : 0 < ρ := by dsimp only [ρ]; linarith
  have hρd : ρ < d := by dsimp only [ρ]; linarith
  have hdρ : d ≤ ρ₀ := min_le_left _ _
  have hdδ : d ≤ δ := min_le_right _ _
  have hInv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hInvNear⟩ := eventually_atTop.mp
    (hInv.eventually (Metric.ball_mem_nhds 0 hρ))
  let N := max 1 N₀
  refine ⟨ρ, C, N, hρ, hC, le_max_left _ _, ?_⟩
  intro n hn y hy
  let t : ℝ := (n : ℝ)⁻¹
  have hN₁ : 1 ≤ n := (le_max_left 1 N₀).trans hn
  have htNear : t ∈ Metric.ball (0 : ℝ) ρ := hInvNear n ((le_max_right 1 N₀).trans hn)
  let V := Metric.ball Center d
  have hyV : y ∈ V := Metric.closedBall_subset_ball hρd hy
  have hPoint : (y, t) ∈ Metric.closedBall Base ρ₀ := by
    change (y, t) ∈ Metric.closedBall (Center, (0 : ℝ)) ρ₀
    rw [← closedBall_prod_same]
    exact ⟨Metric.closedBall_subset_closedBall (hρd.le.trans hdρ) hy,
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (hρd.le.trans hdρ) htNear)⟩
  have hLocal (q : ℝ × GenericWeightedState m) (hq : q ∈ V) :
      genericWeightedDefect m raw g n q = t ^ 2 • R (q, t) := by
    have hpoint : (q, t) ∈ Metric.ball Base δ := by
      change (q, t) ∈ Metric.ball (Center, (0 : ℝ)) δ
      rw [← ball_prod_same]
      exact ⟨Metric.ball_subset_ball hdδ hq, Metric.ball_subset_ball (hρd.le.trans hdδ) htNear⟩
    have h := (hDomain hpoint) n hN₁ rfl
    unfold genericWeightedDefect genericWeightedLeading
    rw [h, add_sub_cancel_left]
  have hEq : genericWeightedDefect m raw g n =ᶠ[𝓝 y] (fun q ↦ t ^ 2 • R (q, t)) :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hyV) hLocal
  have hAnalytic : AnalyticAt ℝ (fun q : ℝ × GenericWeightedState m ↦ R (q, t)) y := by
    exact ((hB _ hPoint).1.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl)
  have hAnalytic' : AnalyticAt ℝ (fun q : ℝ × GenericWeightedState m ↦ t ^ 2 • R (q, t)) y := by
    have hconst : AnalyticAt ℝ (fun _ : ℝ × GenericWeightedState m ↦ t ^ 2) y := analyticAt_const
    exact hconst.smul hAnalytic
  have hRval : ‖R (y, t)‖ ≤ C := (hB _ hPoint).2.1
  let E := ℝ × GenericWeightedState m
  let inc := ContinuousLinearMap.inl ℝ E ℝ
  have hinc : HasFDerivAt (fun q : E ↦ (q, t)) inc y :=
    (hasFDerivAt_id y).prodMk (hasFDerivAt_const (x := y) (c := t))
  have hder : fderiv ℝ (fun q : E ↦ t ^ 2 • R (q, t)) y =
      t ^ 2 • (fderiv ℝ R (y, t)).comp inc :=
    (((hB _ hPoint).1.differentiableAt.hasFDerivAt.comp y hinc).const_smul (t ^ 2)).fderiv
  have hIncNorm : ‖inc‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp [inc]
  have hderBound : ‖(fderiv ℝ R (y, t)).comp inc‖ ≤ C := by
    calc
      _ ≤ ‖fderiv ℝ R (y, t)‖ * ‖inc‖ := (fderiv ℝ R (y, t)).opNorm_comp_le inc
      _ ≤ C * 1 := mul_le_mul (hB _ hPoint).2.2 hIncNorm (norm_nonneg _) hC
      _ = C := mul_one C
  have hScale (M : ℝ) (hM : M ≤ C) : t ^ 2 * M ≤ C / (n : ℝ) ^ 2 := by
    rw [div_eq_mul_inv, mul_comm C, ← inv_pow]
    exact mul_le_mul_of_nonneg_left hM (sq_nonneg t)
  refine ⟨hAnalytic'.congr hEq.symm, ?_, ?_⟩
  · rw [hEq.self_of_nhds, norm_smul, Real.norm_of_nonneg (sq_nonneg t)]
    exact hScale _ hRval
  · rw [hEq.fderiv_eq]
    change ‖fderiv ℝ (fun q : E ↦ t ^ 2 • R (q, t)) y‖ ≤ _
    rw [hder, norm_smul, Real.norm_of_nonneg (sq_nonneg t)]
    exact hScale _ hderBound

end RestartedCG

#print axioms RestartedCG.genericWeightedReturnExpansion
#print axioms RestartedCG.genericWeightedReturnCommonDomain
