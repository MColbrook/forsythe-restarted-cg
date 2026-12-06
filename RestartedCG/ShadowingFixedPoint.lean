module

public import RestartedCG.ShadowingFixedPointStatement

@[expose] public section


namespace RestartedCG

open scoped ENNReal NNReal

theorem shadowingFixedPoint : shadowingFixedPointStatement := by
  intro E _ _ _ B L p ρ r δ C η K hρ hρ₁ hr hδ hK hc hball hright hzero hlip
  let Y := ShadowingSequence E
  let S : Set Y := Metric.closedBall 0 r
  let R := shadowingDefect B L p
  have hS (u : S) : ‖(u : Y)‖ ≤ r := by
    simpa only [S, Metric.mem_closedBall, dist_zero_right] using u.property
  have hcoord (u : Y) (j : ℕ) : ‖shadowingCoordinate ρ u j‖ ≤ ‖u‖ * ρ ^ j := by
    rw [shadowingCoordinate, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hρ j), mul_comm ‖u‖]
    exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm ENNReal.top_ne_zero u j)
      (pow_pos hρ j).le
  have hcoordBall (u : S) (j : ℕ) : ‖shadowingCoordinate ρ u.val j‖ ≤ r * ρ ^ j :=
    (hcoord u.val j).trans (mul_le_mul_of_nonneg_right (hS u) (pow_pos hρ j).le)
  have hR (u : S) (j : ℕ) :
      ‖R j (shadowingCoordinate ρ u.val j)‖ ≤ (δ + (η : ℝ) * r) * ρ ^ j := by
    let x := shadowingCoordinate ρ u.val j
    have hbase : ‖(0 : E)‖ ≤ r * ρ ^ j := by
      rw [norm_zero]
      exact mul_nonneg hr (pow_pos hρ j).le
    have hdiff := hlip j x 0 (hcoordBall u j) hbase
    rw [sub_zero] at hdiff
    calc
      ‖R j x‖ ≤ ‖R j x - R j 0‖ + ‖R j 0‖ := norm_le_norm_sub_add _ _
      _ ≤ (η : ℝ) * ‖x‖ + δ * ρ ^ j := add_le_add hdiff (hzero j)
      _ ≤ (η : ℝ) * (r * ρ ^ j) + δ * ρ ^ j :=
        add_le_add (mul_le_mul_of_nonneg_left (hcoordBall u j) η.coe_nonneg) le_rfl
      _ = _ := by ring
  let n (u : S) (j : ℕ) := (ρ ^ j)⁻¹ • R j (shadowingCoordinate ρ u.val j)
  have hn (u : S) (j : ℕ) : ‖n u j‖ ≤ δ + (η : ℝ) * r := by
    have hj := pow_pos hρ j
    dsimp only [n]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hj)]
    calc
      _ ≤ (ρ ^ j)⁻¹ * ((δ + (η : ℝ) * r) * ρ ^ j) :=
        mul_le_mul_of_nonneg_left (hR u j) (inv_nonneg.mpr hj.le)
      _ = _ := by field_simp
  let N (u : S) : Y := ⟨n u, memℓp_infty ⟨δ + (η : ℝ) * r, by
    rintro _ ⟨j, rfl⟩
    exact hn u j⟩⟩
  have hN (u : S) : ‖N u‖ ≤ δ + (η : ℝ) * r :=
    lp.norm_le_of_forall_le' _ (hn u)
  have hNdiff (u v : S) : ‖N u - N v‖ ≤ (η : ℝ) * ‖u.val - v.val‖ := by
    apply lp.norm_le_of_forall_le'
    intro j
    have hj := pow_pos hρ j
    have hdiff := hlip j _ _ (hcoordBall u j) (hcoordBall v j)
    have hcoordSub : shadowingCoordinate ρ u.val j - shadowingCoordinate ρ v.val j =
        shadowingCoordinate ρ (u.val - v.val) j := by
      simp [shadowingCoordinate, smul_sub]
    rw [hcoordSub] at hdiff
    change ‖n u j - n v j‖ ≤ _
    dsimp only [n]
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hj)]
    calc
      _ ≤ (ρ ^ j)⁻¹ * ((η : ℝ) * ‖shadowingCoordinate ρ (u.val - v.val) j‖) :=
        mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hj.le)
      _ ≤ (ρ ^ j)⁻¹ * ((η : ℝ) * (‖u.val - v.val‖ * ρ ^ j)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcoord _ j) η.coe_nonneg)
          (inv_nonneg.mpr hj.le)
      _ = _ := by field_simp
  have hOp (y : Y) : ‖K y‖ ≤ (C : ℝ) * ‖y‖ :=
    (K.le_opNorm y).trans (mul_le_mul_of_nonneg_right hK (norm_nonneg y))
  let T (u : S) : S := ⟨K (N u), by
    change dist (K (N u)) 0 ≤ r
    rw [dist_zero_right]
    exact ((hOp (N u)).trans
      (mul_le_mul_of_nonneg_left (hN u) C.coe_nonneg)).trans hball⟩
  have hcontract : ContractingWith (C * η) T := by
    refine ⟨hc, LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    change dist (K (N u)) (K (N v)) ≤ ((C * η : ℝ≥0) : ℝ) * dist u.val v.val
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_mul, mul_assoc]
    exact (hOp (N u - N v)).trans (mul_le_mul_of_nonneg_left (hNdiff u v) C.coe_nonneg)
  have : CompleteSpace S := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  have : Nonempty S := ⟨⟨0, Metric.mem_closedBall_self hr⟩⟩
  let u := hcontract.fixedPoint
  have hfix : K (N u) = u.val := congrArg Subtype.val hcontract.fixedPoint_isFixedPt
  have hd (j : ℕ) : shadowingCoordinate ρ (N u) j = R j (shadowingCoordinate ρ u.val j) := by
    change ρ ^ j • ((ρ ^ j)⁻¹ • R j (shadowingCoordinate ρ u.val j)) = _
    rw [smul_smul, mul_inv_cancel₀ (pow_pos hρ j).ne', one_smul]
  refine ⟨fun j ↦ p + shadowingCoordinate ρ u.val j, ?_, ?_⟩
  · intro j
    have he := hright (N u) j
    rw [hfix, hd] at he
    calc
      p + shadowingCoordinate ρ u.val (j + 1) =
          p + L (shadowingCoordinate ρ u.val j) +
            (shadowingCoordinate ρ u.val (j + 1) - L (shadowingCoordinate ρ u.val j)) := by abel
      _ = B j (p + shadowingCoordinate ρ u.val j) := by
        rw [he]
        dsimp [R, shadowingDefect]
        abel
  · intro j
    rw [add_sub_cancel_left]
    exact hcoordBall u j

end RestartedCG