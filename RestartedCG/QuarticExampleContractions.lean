module

public import RestartedCG.QuarticExampleContractionsStatement
public import RestartedCG.SupplementDyadic

@[expose] public section


namespace ForsytheCG

open scoped NNReal ENNReal

private theorem symbolicNatScales (a b : ℕ) (hindex : b = a * 2) :
    PrescribedNatScaleFacts a b := by
  unfold PrescribedNatScaleFacts prescribedNatDyadic
  have htwo : ((2 : ℕ) : ℝ) = (2 : ℝ) := by norm_num
  have hcast (k : ℕ) : (((2 : ℕ) ^ k : ℕ) : ℝ) = supplementDyadic (k : ℤ) := by
    calc
      _ = ((2 : ℕ) : ℝ) ^ k := Nat.cast_pow _ _
      _ = (2 : ℝ) ^ k := congrArg (fun x : ℝ ↦ x ^ k) htwo
      _ = _ := (zpow_natCast (2 : ℝ) k).symm
  refine ⟨Nat.pow_pos (by decide), Nat.pow_pos (by decide), ?_, hcast a, hcast b⟩
  rw [hindex, pow_mul]

theorem prescribedCGScales : PrescribedCGScales := by
  exact ⟨zpow_pos (by norm_num : (0 : ℝ) < 2) (-500000000),
    symbolicNatScales 600000000 1200000000 (by decide)⟩

private theorem closedBallContractionUnique {E : Type}
    [NormedAddCommGroup E] [CompleteSpace E] (T : E → E) (r c : ℝ)
    (hr : 0 ≤ r) (hc : 0 ≤ c) (hc' : c < 1)
    (hmap : ∀ u, ‖u‖ ≤ r → ‖T u‖ ≤ r)
    (hlip : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖T u - T v‖ ≤ c * ‖u - v‖) :
    ∃! u : E, ‖u‖ ≤ r ∧ T u = u := by
  let S : Set E := Metric.closedBall 0 r
  have hmem (u : E) : u ∈ S ↔ ‖u‖ ≤ r := by
    simp [S, Metric.mem_closedBall, dist_zero_right]
  let T' (u : S) : S := ⟨T u.val, (hmem _).mpr (hmap u.val ((hmem _).mp u.property))⟩
  let c' : ℝ≥0 := ⟨c, hc⟩
  have hT : ContractingWith c' T' := by
    refine ⟨hc', LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    change dist (T u.val) (T v.val) ≤ c * dist u.val v.val
    exact (by
      simp only [dist_eq_norm]
      exact hlip _ _ ((hmem _).mp u.property) ((hmem _).mp v.property))
  have : CompleteSpace S := Metric.isClosed_closedBall.isComplete.completeSpace_coe
  have : Nonempty S := ⟨⟨0, Metric.mem_closedBall_self hr⟩⟩
  let u := hT.fixedPoint
  refine ⟨u.val, ⟨(hmem _).mp u.property, congrArg Subtype.val hT.fixedPoint_isFixedPt⟩, ?_⟩
  intro v hv
  let v' : S := ⟨v, (hmem _).mpr hv.1⟩
  have hv' : Function.IsFixedPt T' v' := Subtype.ext hv.2
  exact congrArg Subtype.val (hT.fixedPoint_unique hv')

theorem prescribedHopfNewtonContraction : PrescribedHopfNewtonContraction := by
  intro E F _ _ _ _ _ H D₀ hD hvalue hdef
  let T := prescribedNewtonMap H D₀
  let r := prescribedHopfRadius
  let B := supplementDyadic 70000000
  let e := prescribedAmplitude
  let c := B * B * (r + e)
  have hB : 0 < B := zpow_pos (by norm_num) _
  have he : 0 < e := prescribedCGScales.1
  have hr : 0 ≤ r := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hB.le) hB.le) he.le
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg hB.le hB.le) (add_nonneg hr he.le)
  have hc_quarter : c < 1 / 4 := by
    obtain ⟨_, _, _, _, h, hsmall⟩ := supplementHopfContractionScalars
    have hcalc : c = B * B * (2 * B * B + 1) * e := by
      dsimp only [c, r, prescribedHopfRadius, B, e]
      ring
    rw [hcalc]
    exact h.trans hsmall
  have hbound (x : F) : ‖D₀.symm x‖ ≤ B * ‖x‖ :=
    (D₀.symm.toContinuousLinearMap.le_opNorm x).trans
      (mul_le_mul_of_nonneg_right hD (norm_nonneg x))
  have hzero : ‖T 0‖ ≤ r / 2 := by
    change ‖0 - D₀.symm (H 0 e)‖ ≤ r / 2
    rw [zero_sub, norm_neg]
    calc
      _ ≤ B * ‖H 0 e‖ := hbound _
      _ ≤ B * (B * e) := mul_le_mul_of_nonneg_left hvalue hB.le
      _ = _ := by dsimp only [r, prescribedHopfRadius, B, e]; ring
  have hestimate (u v : E) (hu : ‖u‖ ≤ r) (hv : ‖v‖ ≤ r) :
      ‖T u - T v‖ ≤ c * ‖u - v‖ := by
    have heq : T u - T v = -D₀.symm (H u e - H v e - D₀ (u - v)) := by
      dsimp only [T, prescribedNewtonMap, e]
      rw [map_sub, map_sub, ContinuousLinearEquiv.symm_apply_apply]
      abel
    rw [heq, norm_neg]
    calc
      _ ≤ B * ‖H u e - H v e - D₀ (u - v)‖ := hbound _
      _ ≤ B * (B * (r + e) * ‖u - v‖) :=
        mul_le_mul_of_nonneg_left (hdef u v hu hv) hB.le
      _ = _ := by dsimp only [c]; ring
  have hmap (u : E) (hu : ‖u‖ ≤ r) : ‖T u‖ ≤ r := by
    have hlocal := hestimate u 0 hu (by simpa using hr)
    rw [sub_zero] at hlocal
    calc
      ‖T u‖ ≤ ‖T u - T 0‖ + ‖T 0‖ := norm_le_norm_sub_add _ _
      _ ≤ c * ‖u‖ + r / 2 := add_le_add hlocal hzero
      _ ≤ c * r + r / 2 := add_le_add (mul_le_mul_of_nonneg_left hu hc) le_rfl
      _ ≤ r := by
        have hprod := mul_le_mul_of_nonneg_right (show c ≤ 1 / 2 by linarith) hr
        linarith only [hprod]
  have hequiv (u : E) : T u = u ↔ H u e = 0 := by
    change u - D₀.symm (H u e) = u ↔ H u e = 0
    constructor
    · intro hu
      have hp : D₀.symm (H u e) = 0 := by simpa using sub_eq_self.mp hu
      exact D₀.symm.injective (by simpa using hp)
    · intro hu
      rw [hu, map_zero, sub_zero]
  obtain ⟨u, hu, huniq⟩ := closedBallContractionUnique T r c hr hc (by linarith) hmap hestimate
  exact ⟨u, ⟨hu.1, (hequiv u).mp hu.2⟩, fun v hv ↦ huniq v ⟨hv.1, (hequiv v).mpr hv.2⟩⟩

theorem prescribedGreenContraction : PrescribedGreenContraction := by
  intro E _ _ _ st cu nonlinear remainder
  dsimp only
  intro _hsumm hvalue hdiff
  let Y := RestartedCG.ShadowingSequence E
  let M := (prescribedScale : ℝ)
  let C := 44 * supplementDyadic 100000000 / 3
  let L := supplementDyadic 250000000
  let R := supplementDyadic 410000000
  let d := C * (L + R) / M
  let c := 2 * C * L / M + C * R / M ^ 2
  have hM : 0 < M := Nat.cast_pos.mpr prescribedCGScales.2.1
  have hL : 0 < L := zpow_pos (by norm_num) _
  have hR : 0 < R := zpow_pos (by norm_num) _
  have hK : 0 < supplementDyadic 100000000 := zpow_pos (by norm_num) _
  have hC : 0 < C := div_pos (mul_pos (by norm_num) hK) (by norm_num)
  have hd : 0 ≤ d := (div_pos (mul_pos hC (add_pos hL hR)) hM).le
  have hc : 0 ≤ c := by
    exact add_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.le) hL.le) hM.le)
      (div_nonneg (mul_nonneg hC.le hR.le) (sq_nonneg _))
  have hsmall : d < 1 ∧ c < 1 / 2 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hD, hC⟩ := supplementShadowingContractionScalars
    dsimp only [d, c, M]
    have hMcast : (prescribedScale : ℝ) = supplementDyadic 600000000 := prescribedCGScales.2.2.2.2.1
    rw [hMcast]
    exact ⟨hD, hC⟩
  let T (u : Y) : Y := if hu : ‖u‖ ≤ 1 then
    ⟨prescribedGreenOutput st cu nonlinear remainder u, memℓp_infty ⟨d, by
      rintro _ ⟨k, rfl⟩
      exact hvalue u hu k⟩⟩ else 0
  have hT (u : Y) (hu : ‖u‖ ≤ 1) (k : ℕ) :
      T u k = prescribedGreenOutput st cu nonlinear remainder u k := by
    simp [T, dif_pos hu]
  have hmap (u : Y) (hu : ‖u‖ ≤ 1) : ‖T u‖ ≤ 1 := by
    refine (lp.norm_le_of_forall_le hd (fun k ↦ ?_)).trans hsmall.1.le
    rw [hT u hu]
    exact hvalue u hu k
  have hLip (u v : Y) (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
      ‖T u - T v‖ ≤ c * ‖u - v‖ := by
    apply lp.norm_le_of_forall_le (mul_nonneg hc (norm_nonneg _))
    intro k
    change ‖T u k - T v k‖ ≤ _
    rw [hT u hu, hT v hv]
    exact hdiff u v hu hv k
  have hequiv (u : Y) (hu : ‖u‖ ≤ 1) :
      T u = u ↔ ∀ k, u k = prescribedGreenOutput st cu nonlinear remainder u k := by
    constructor
    · intro hx k
      rw [← hT u hu, hx]
    · intro hx
      apply lp.ext
      funext k
      rw [hT u hu, hx k]
  obtain ⟨u, hu, huniq⟩ := closedBallContractionUnique T 1 c zero_le_one hc (by linarith) hmap hLip
  exact ⟨u, ⟨hu.1, (hequiv u hu.1).mp hu.2⟩,
    fun v hv ↦ huniq v ⟨hv.1, (hequiv v hv.1).mpr hv.2⟩⟩

end ForsytheCG