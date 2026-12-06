module

public import RestartedCG.AnalyticScaleDivisionStatement

@[expose] public section


namespace RestartedCG

open Filter Asymptotics ProofProject
open scoped Topology

theorem analyticScaleDivision : analyticScaleDivisionStatement := by
  intro E _ _ _ m
  induction m with
  | zero =>
    intro f p₀ hf _
    exact ⟨f, hf, Eventually.of_forall fun x ↦ by rw [pow_zero, one_mul]⟩
  | succ m ih =>
    intro f p₀ hf hO
    let punctured := 𝓝[≠] (0 : ℝ)
    have hInsert : Tendsto (fun p : E ↦ (p, (0 : ℝ))) (𝓝 p₀) (𝓝 (p₀, (0 : ℝ))) :=
      continuousAt_id.prodMk continuousAt_const
    have ht : Tendsto (fun t : ℝ ↦ t ^ (m + 1)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have ht₀ : ContinuousAt (fun t : ℝ ↦ t ^ (m + 1)) 0 := continuousAt_id.pow _
      simpa only [zero_pow (by omega : m + 1 ≠ 0)] using ht₀.tendsto
    have hFace : ∀ᶠ p in 𝓝 p₀, f (p, 0) = 0 := by
      filter_upwards [hO, hInsert.eventually hf.eventually_analyticAt] with p hOp hfp
      have hSmall : (fun t : ℝ ↦ t ^ (m + 1)) =o[punctured] (fun _ : ℝ ↦ (1 : ℝ)) :=
        (isLittleO_one_iff ℝ).2 (ht.mono_left inf_le_left)
      have hZero : Tendsto (fun t : ℝ ↦ f (p, t)) punctured (𝓝 0) :=
        (isLittleO_one_iff ℝ).1 (hOp.trans_isLittleO hSmall)
      have hValue : ContinuousAt (fun t : ℝ ↦ f (p, t)) 0 :=
        hfp.continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
      have hpos : 𝓝[>] (0 : ℝ) ≤ punctured :=
        nhdsWithin_mono _ (fun _ hx ↦ ne_of_gt hx)
      exact tendsto_nhds_unique (hValue.tendsto.mono_left (hpos.trans inf_le_left)) (hZero.mono_left hpos)
    obtain ⟨q, hq, hDiv⟩ := exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero_at hf hFace
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hDiv
    have hqOrder : ∀ᶠ p in 𝓝 p₀, (fun t : ℝ ↦ q (p, t)) =O[punctured] (fun t ↦ t ^ m) := by
      filter_upwards [hO, hU] with p hp hpU
      have hSlice : ∀ᶠ t in punctured, f (p, t) = t * q (p, t) := by
        have hV' : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ V := hV
        filter_upwards [hV'.filter_mono (show punctured ≤ 𝓝 0 from inf_le_left)] with t ht
        exact hUV ⟨hpU, ht⟩
      have hne : ∀ᶠ t : ℝ in punctured, t ≠ 0 := self_mem_nhdsWithin
      have hMul : (fun t : ℝ ↦ t * q (p, t)) =O[punctured] (fun t ↦ t ^ (m + 1)) :=
        hp.congr' hSlice (Eventually.of_forall fun _ ↦ rfl)
      have hQuot := (isBigO_mul_iff_isBigO_div hne).mp hMul
      apply hQuot.congr' (Eventually.of_forall fun _ ↦ rfl)
      filter_upwards [hne] with t ht
      rw [pow_succ', mul_div_cancel_left₀ _ ht]
    obtain ⟨g, hg, hqDiv⟩ := ih q p₀ hq hqOrder
    refine ⟨g, hg, ?_⟩
    filter_upwards [hDiv, hqDiv] with x hx hqx
    rw [hx, hqx, pow_succ']
    ring

end RestartedCG

#print axioms RestartedCG.analyticScaleDivision
