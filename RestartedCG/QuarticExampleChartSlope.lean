module

public import RestartedCG.QuarticExampleChartSlopeStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject Polynomial

set_option maxHeartbeats 1000000 in
theorem prescribedRawChartSlope : PrescribedRawChartSlope := by
  intro α c v qStar ω d q hq
  let x : Fin 6 → ℝ := restartFourCoreRoot d q
  let g (j : Fin 5) := x j.succ - x 0
  let b : Fin 5 → ℝ := ![3/2, 7/2, 9/2, 61/10, 82/10]
  have hg (j : Fin 5) : 0 < g j :=
    sub_pos.mpr ((restartFourDataOf_coreRoot_strictMono α c v qStar ω hq) (Fin.succ_pos j))
  have h0 := (restartFourMinusRootBranch_spec hq 0).1
  have hgb (j : Fin 5) : g j ≤ b j := by
    have hj := (restartFourMinusRootBranch_spec hq (restartFourCoreIndex j.succ)).1
    change x j.succ ∈ restartFourMinusRootCollar (restartFourCoreIndex j.succ) at hj
    have h0' : x 0 ∈ restartFourMinusRootCollar (0 : Fin 8) := h0
    have hjhi := hj.2
    have h0lo := h0'.1
    norm_num [restartFourMinusRootLower] at h0lo
    fin_cases j
    · change x 1 < -1250789296801233 / 536870912000000 at hjhi
      change x 1 - x 0 ≤ 3/2
      linarith only [hjhi, h0lo]
    · change x 2 < -1457962811952159 / 4294967296000000 at hjhi
      change x 2 - x 0 ≤ 7/2
      linarith only [hjhi, h0lo]
    · change x 3 < 72093321107677 / 107374182400000 at hjhi
      change x 3 - x 0 ≤ 9/2
      linarith only [hjhi, h0lo]
    · change x 4 < 940726388770311 / 429496729600000 at hjhi
      change x 4 - x 0 ≤ 61/10
      linarith only [hjhi, h0lo]
    · change x 5 < 37138187121005241 / 8589934592000000 at hjhi
      change x 5 - x 0 ≤ 82/10
      linarith only [hjhi, h0lo]
  let D := ∏ j : Fin 5, g j
  have hDpos : 0 < D := Finset.prod_pos (fun j _ ↦ hg j)
  have hDb : D ≤ (3/2 : ℝ) * (7/2) * (9/2) * (61/10) * (82/10) := by
    apply (Finset.prod_le_prod₀ (fun j _ ↦ (hg j).le) (fun j _ ↦ hgb j)).trans
    norm_num [b, Fin.prod_univ_succ]
  have hΔ : (restartFourDelta d q).derivative.eval (x 0) = -D := by
    simp [D, g, restartFourDelta, ← show x = restartFourCoreRoot d q from rfl,
      Fin.prod_univ_succ, derivative_mul, eval_mul]
    ring
  let f : Fin 4 → ℝ :=
    ![q - x 0, restartFourQFixedRoot 0 - x 0, restartFourQFixedRoot 1 - x 0, restartFourQFixedRoot 2 - x 0]
  let l : Fin 4 → ℝ := ![19/10, 14/10, 44/10, 8]
  have h0' : x 0 ∈ restartFourMinusRootCollar (0 : Fin 8) := h0
  have h0hi := h0'.2
  have hql := hq.1
  change -1851888497035 / 1000000000000 ≤ q at hql
  norm_num [restartFourMinusRootUpper] at h0hi
  have hl (j : Fin 4) : l j ≤ f j := by
    fin_cases j
    · change (19/10 : ℝ) ≤ q - x 0
      linarith only [h0hi, hql]
    · change (14/10 : ℝ) ≤ -23304189906225 / 10000000000000 - x 0
      linarith only [h0hi]
    · change (44/10 : ℝ) ≤ 6733921795528344 / 10000000000000000 - x 0
      linarith only [h0hi]
    · change (8 : ℝ) ≤ 4323444838404325 / 1000000000000000 - x 0
      linarith only [h0hi]
  have hl₀ (j : Fin 4) : 0 ≤ l j := by fin_cases j <;> norm_num [l]
  have hQ : (restartFourQ q).eval (x 0) = ∏ j, f j := by
    simp [restartFourQ, f, Fin.prod_univ_succ, eval_prod]
    ring
  have hQlo : (19/10 : ℝ) * (14/10) * (44/10) * 8 ≤ (restartFourQ q).eval (x 0) := by
    rw [hQ]
    apply le_trans _ (Finset.prod_le_prod₀ (fun j _ ↦ hl₀ j) (fun j _ ↦ hl j))
    norm_num [l, Fin.prod_univ_succ]
  let s := (restartFourQ q).eval (x 0) / D
  have hs : 1 / 16 < s := by
    apply (lt_div_iff₀ hDpos).mpr
    linarith only [hDb, hQlo]
  refine ⟨s, hs, fun a ↦ ?_⟩
  have h := (((hasDerivAt_const a (x 0)).sub (hasDerivAt_id a)).mul_const
    ((restartFourQ q).eval (x 0))).div_const ((restartFourDelta d q).derivative.eval (x 0))
  change HasDerivAt (fun y ↦ (x 0 - y) * (restartFourQ q).eval (x 0) /
    (restartFourDelta d q).derivative.eval (x 0)) s a
  simpa [s, hΔ, id] using h

end ForsytheCG