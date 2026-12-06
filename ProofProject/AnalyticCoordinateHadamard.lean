module

public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Module.Multilinear.Curry

@[expose] public section


namespace ProofProject

noncomputable section

set_option maxHeartbeats 2000000

open Filter Set

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Projection onto the horizontal slice with last coordinate zero. -/
def coordinateZeroProjection : P × ℝ →L[ℝ] P × ℝ :=
  (ContinuousLinearMap.fst ℝ P ℝ).prod 0

@[simp]
theorem coordinateZeroProjection_apply (x : P × ℝ) :
    coordinateZeroProjection x = (x.1, 0) := rfl

/-- Unit vector in the distinguished scalar coordinate. -/
def coordinateUnit : P × ℝ := (0, 1)

@[simp]
theorem coordinateUnit_smul (t : ℝ) : t • (coordinateUnit : P × ℝ) = (0, t) := by
  simp [coordinateUnit]

@[simp]
theorem sub_coordinateZeroProjection (x : P × ℝ) :
    x - coordinateZeroProjection x = x.2 • coordinateUnit := by
  ext <;> simp [coordinateUnit]

/-- The degree-`n` coefficient obtained by factoring the distinguished
coordinate from the difference between a multilinear coefficient at `x`
and at its horizontal projection. -/
def coordinateHadamardCoeff
    (p : FormalMultilinearSeries ℝ (P × ℝ) ℝ) (n : ℕ) :
    (P × ℝ) [×n]→L[ℝ] ℝ :=
  ∑ i : Fin (n + 1),
    ((p (n + 1)).curryMid i coordinateUnit).compContinuousLinearMap
      (fun k ↦ if i.succAbove k < i then
        ContinuousLinearMap.id ℝ (P × ℝ)
      else coordinateZeroProjection)

/-- Formal series for the analytic quotient by the distinguished scalar
coordinate. -/
def coordinateHadamardSeries
    (p : FormalMultilinearSeries ℝ (P × ℝ) ℝ) :
    FormalMultilinearSeries ℝ (P × ℝ) ℝ :=
  fun n ↦ coordinateHadamardCoeff p n

theorem coordinateHadamardCoeff_apply (p : FormalMultilinearSeries ℝ (P × ℝ) ℝ)
    (n : ℕ) (x : P × ℝ) :
    coordinateHadamardCoeff p n (fun _ ↦ x) =
      ∑ i : Fin (n + 1), (p (n + 1)) (fun j ↦
        if j < i then x else if i = j then coordinateUnit else coordinateZeroProjection x) := by
  simp only [coordinateHadamardCoeff, ContinuousMultilinearMap.sum_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.curryMid_apply]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  funext j
  by_cases hji : j < i
  · rw [if_pos hji]
    have hpre : ∃ k, i.succAbove k = j :=
      Fin.exists_succAbove_eq hji.ne
    rcases hpre with ⟨k, rfl⟩
    simp only [Fin.insertNth_apply_succAbove, if_pos hji,
      ContinuousLinearMap.id_apply]
  · rw [if_neg hji]
    by_cases hij : i = j
    · subst j
      simp
    · have hpre : ∃ k, i.succAbove k = j :=
        Fin.exists_succAbove_eq (Ne.symm hij)
      rcases hpre with ⟨k, rfl⟩
      simp only [Fin.insertNth_apply_succAbove, if_neg hji]
      rw [if_neg (Fin.ne_succAbove _ _)]

theorem coordinateHadamardCoeff_mul_coordinate
    (p : FormalMultilinearSeries ℝ (P × ℝ) ℝ)
    (n : ℕ) (x : P × ℝ) :
    x.2 * coordinateHadamardCoeff p n (fun _ ↦ x) =
      p (n + 1) (fun _ ↦ x) -
        p (n + 1) (fun _ ↦ coordinateZeroProjection x) := by
  rw [coordinateHadamardCoeff_apply, Finset.mul_sum]
  have htel := (p (n + 1)).toMultilinearMap.map_sub_map_piecewise
    (fun _ ↦ x) (fun _ ↦ coordinateZeroProjection x) Finset.univ
  simp only [Finset.piecewise_univ, Finset.mem_univ, true_implies] at htel
  have htel' :
      p (n + 1) (fun _ ↦ x) -
          p (n + 1) (fun _ ↦ coordinateZeroProjection x) =
        ∑ i : Fin (n + 1), p (n + 1) (fun j ↦
          if j < i then x else if i = j then
            x - coordinateZeroProjection x else coordinateZeroProjection x) := htel
  rw [htel']
  apply Finset.sum_congr rfl
  intro i hi
  let m : Fin n → P × ℝ := fun k ↦
    if i.succAbove k < i then x else coordinateZeroProjection x
  have hunit : (fun j : Fin (n + 1) ↦
      if j < i then x else if i = j then coordinateUnit else coordinateZeroProjection x) =
      i.insertNth coordinateUnit m := by
    rw [Fin.eq_insertNth_iff]
    constructor
    · simp
    · funext k
      simp [Fin.removeNth, m, Fin.ne_succAbove]
  have hdiff : (fun j : Fin (n + 1) ↦
      if j < i then x else if i = j then
        x - coordinateZeroProjection x else coordinateZeroProjection x) =
      i.insertNth (x - coordinateZeroProjection x) m := by
    rw [Fin.eq_insertNth_iff]
    constructor
    · simp
    · funext k
      simp [Fin.removeNth, m, Fin.ne_succAbove]
  rw [hunit, hdiff, sub_coordinateZeroProjection, ← smul_eq_mul]
  exact ((p (n + 1)).toMultilinearMap.map_insertNth_smul i m x.2 coordinateUnit).symm

theorem norm_coordinateZeroProjection_le_one :
    ‖(coordinateZeroProjection : P × ℝ →L[ℝ] P × ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound
    (f := (coordinateZeroProjection : P × ℝ →L[ℝ] P × ℝ)) zero_le_one ?_
  intro x
  change max ‖x.1‖ ‖0‖ ≤ 1 * max ‖x.1‖ ‖x.2‖
  simp only [norm_zero, one_mul]
  exact max_le_max le_rfl (norm_nonneg _)

@[simp]
theorem norm_coordinateUnit : ‖(coordinateUnit : P × ℝ)‖ = 1 := by
  simp [coordinateUnit]

theorem norm_coordinateHadamardCoeff_le
    (p : FormalMultilinearSeries ℝ (P × ℝ) ℝ) (n : ℕ) :
    ‖coordinateHadamardCoeff p n‖ ≤ (n + 1 : ℝ) * ‖p (n + 1)‖ := by
  unfold coordinateHadamardCoeff
  calc
    ‖∑ i : Fin (n + 1),
        ((p (n + 1)).curryMid i coordinateUnit).compContinuousLinearMap
          (fun k ↦ if i.succAbove k < i then
            ContinuousLinearMap.id ℝ (P × ℝ)
          else coordinateZeroProjection)‖ ≤
        ∑ _i : Fin (n + 1), ‖p (n + 1)‖ := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro i hi
      calc
        ‖((p (n + 1)).curryMid i coordinateUnit).compContinuousLinearMap
            (fun k ↦ if i.succAbove k < i then
              ContinuousLinearMap.id ℝ (P × ℝ)
            else coordinateZeroProjection)‖ ≤
            ‖(p (n + 1)).curryMid i coordinateUnit‖ *
              ∏ k, ‖if i.succAbove k < i then
                ContinuousLinearMap.id ℝ (P × ℝ)
              else coordinateZeroProjection‖ :=
          ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ ‖p (n + 1)‖ * 1 := by
          apply mul_le_mul
          · calc
              ‖(p (n + 1)).curryMid i coordinateUnit‖ ≤
                  ‖(p (n + 1)).curryMid i‖ * ‖(coordinateUnit : P × ℝ)‖ :=
                ((p (n + 1)).curryMid i).le_opNorm coordinateUnit
              _ = ‖p (n + 1)‖ := by simp
          · apply Finset.prod_le_one₀
            · intro k hk
              exact norm_nonneg _
            · intro k hk
              split_ifs
              · simp
              · exact norm_coordinateZeroProjection_le_one
          · positivity
          · positivity
        _ = ‖p (n + 1)‖ := mul_one _
    _ = (n + 1 : ℝ) * ‖p (n + 1)‖ := by simp [Nat.cast_add]

theorem coordinateHadamardSeries_radius_pos
    (p : FormalMultilinearSeries ℝ (P × ℝ) ℝ)
    (hp : 0 < p.radius) :
    0 < (coordinateHadamardSeries p).radius := by
  obtain ⟨C, r, hC, hr, hbound⟩ := p.le_mul_pow_of_radius_pos hp
  let s : NNReal := ⟨(2 * r)⁻¹, by positivity⟩
  have hs : 0 < (s : ℝ) := by
    dsimp [s]
    exact inv_pos.mpr (mul_pos zero_lt_two hr)
  have hsval : (s : ℝ) = (2 * r)⁻¹ := rfl
  have hsRadius : (s : ENNReal) ≤ (coordinateHadamardSeries p).radius := by
    apply (coordinateHadamardSeries p).le_radius_of_bound (C * r)
    intro n
    have hsucc : (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by
      exact_mod_cast n.lt_two_pow_self.succ_le
    calc
      ‖coordinateHadamardSeries p n‖ * (s : ℝ) ^ n ≤
          ((n + 1 : ℝ) * ‖p (n + 1)‖) * (s : ℝ) ^ n := by
        apply mul_le_mul_of_nonneg_right (norm_coordinateHadamardCoeff_le p n)
        positivity
      _ ≤ ((n + 1 : ℝ) * (C * r ^ (n + 1))) * (s : ℝ) ^ n := by
        gcongr
        exact hbound (n + 1)
      _ = C * r * ((n + 1 : ℝ) / (2 : ℝ) ^ n) := by
        rw [hsval]
        field_simp [pow_succ, hr.ne']
        rw [pow_succ, one_div, mul_inv_rev, mul_pow]
        have hrpow : r ^ n * r⁻¹ ^ n = 1 := by
          rw [← mul_pow, mul_inv_cancel₀ hr.ne', one_pow]
        have htwoPow : (2 : ℝ)⁻¹ ^ n * 2 ^ n = 1 := by
          rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
        calc
          r ^ n * r * (r⁻¹ ^ n * (2 : ℝ)⁻¹ ^ n) * 2 ^ n =
              r * (r ^ n * r⁻¹ ^ n) * ((2 : ℝ)⁻¹ ^ n * 2 ^ n) := by ring
          _ = r := by rw [hrpow, htwoPow]; ring
      _ ≤ C * r * 1 := by
        apply mul_le_mul_of_nonneg_left
        · exact (div_le_one (by positivity)).mpr hsucc
        · positivity
      _ = C * r := mul_one _
  exact lt_of_lt_of_le (by simpa using hs) hsRadius

theorem eventually_coordinateHadamardSeries_sum_mul_coordinate
    {f : P × ℝ → ℝ}
    {p : FormalMultilinearSeries ℝ (P × ℝ) ℝ}
    (hp : HasFPowerSeriesAt f p 0) :
    ∀ᶠ x in nhds 0,
      x.2 * (coordinateHadamardSeries p).sum x =
        f x - f (coordinateZeroProjection x) := by
  have hpRadius : 0 < p.radius := hp.radius_pos
  have hqRadius : 0 < (coordinateHadamardSeries p).radius :=
    coordinateHadamardSeries_radius_pos p hpRadius
  have hpx : ∀ᶠ x in nhds 0,
      HasSum (fun n : ℕ ↦ p n (fun _ ↦ x)) (f x) := by
    simpa only [zero_add] using hp.eventually_hasSum
  have hproj : Tendsto (coordinateZeroProjection : P × ℝ → P × ℝ)
      (nhds 0) (nhds 0) :=
    (coordinateZeroProjection : P × ℝ →L[ℝ] P × ℝ).continuous.continuousAt
  have hppx : ∀ᶠ x in nhds 0,
      HasSum (fun n : ℕ ↦ p n (fun _ ↦ coordinateZeroProjection x))
        (f (coordinateZeroProjection x)) :=
    hproj.eventually hpx
  have hqx : ∀ᶠ x in nhds 0,
      HasSum (fun n : ℕ ↦ coordinateHadamardSeries p n (fun _ ↦ x))
        ((coordinateHadamardSeries p).sum x) := by
    simpa only [zero_add] using
      ((coordinateHadamardSeries p).hasFPowerSeriesOnBall hqRadius).eventually_hasSum
  filter_upwards [hpx, hppx, hqx] with x hx hpx0 hqx0
  have htailXSum :
      ∑' n : ℕ, p (n + 1) (fun _ ↦ x) =
        f x - p 0 (fun _ ↦ x) := by
    have hsplit := hx.summable.sum_add_tsum_nat_add 1
    rw [hx.tsum_eq] at hsplit
    have hsplit' : p 0 (fun _ ↦ x) +
        ∑' n : ℕ, p (n + 1) (fun _ ↦ x) = f x := by
      simpa only [Finset.sum_range_one, Nat.zero_add] using hsplit
    linarith
  have htailPXSum :
      ∑' n : ℕ, p (n + 1) (fun _ ↦ coordinateZeroProjection x) =
        f (coordinateZeroProjection x) -
          p 0 (fun _ ↦ coordinateZeroProjection x) := by
    have hsplit := hpx0.summable.sum_add_tsum_nat_add 1
    rw [hpx0.tsum_eq] at hsplit
    have hsplit' : p 0 (fun _ ↦ coordinateZeroProjection x) +
        ∑' n : ℕ, p (n + 1) (fun _ ↦ coordinateZeroProjection x) =
          f (coordinateZeroProjection x) := by
      simpa only [Finset.sum_range_one, Nat.zero_add] using hsplit
    linarith
  have htailX : HasSum (fun n : ℕ ↦ p (n + 1) (fun _ ↦ x))
      (f x - p 0 (fun _ ↦ x)) := by
    rw [← htailXSum]
    exact ((summable_nat_add_iff 1).mpr hx.summable).hasSum
  have htailPX : HasSum
      (fun n : ℕ ↦ p (n + 1) (fun _ ↦ coordinateZeroProjection x))
      (f (coordinateZeroProjection x) -
        p 0 (fun _ ↦ coordinateZeroProjection x)) := by
    rw [← htailPXSum]
    exact ((summable_nat_add_iff 1).mpr hpx0.summable).hasSum
  have hqMul := hqx0.mul_left x.2
  have hqMul' : HasSum
      (fun n : ℕ ↦ p (n + 1) (fun _ ↦ x) -
        p (n + 1) (fun _ ↦ coordinateZeroProjection x))
      (x.2 * (coordinateHadamardSeries p).sum x) := by
    apply hqMul.congr_fun
    intro n
    exact (coordinateHadamardCoeff_mul_coordinate p n x).symm
  have htailSub := htailX.sub htailPX
  have heq := hqMul'.unique htailSub
  have hp0 : p 0 (fun _ ↦ x) =
      p 0 (fun _ ↦ coordinateZeroProjection x) := by
    congr 1
    funext i
    exact Fin.elim0 i
  rw [hp0] at heq
  linarith

/-- Analytic Hadamard division in one distinguished scalar coordinate.
The quotient is constructed coefficientwise from a convergent formal
multilinear series, so it remains analytic rather than merely smooth. -/
theorem exists_analyticAt_coordinate_hadamard_quotient
    {f : P × ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    ∃ q : P × ℝ → ℝ,
      AnalyticAt ℝ q 0 ∧
      ∀ᶠ x in nhds 0,
        f x - f (coordinateZeroProjection x) = x.2 * q x := by
  rcases hf with ⟨p, hp⟩
  let q : P × ℝ → ℝ := (coordinateHadamardSeries p).sum
  have hqRadius : 0 < (coordinateHadamardSeries p).radius :=
    coordinateHadamardSeries_radius_pos p hp.radius_pos
  refine ⟨q, ?_, ?_⟩
  · exact ((coordinateHadamardSeries p).hasFPowerSeriesOnBall
      hqRadius).analyticAt
  · filter_upwards [eventually_coordinateHadamardSeries_sum_mul_coordinate hp] with x hx
    exact hx.symm

/-- If an analytic function vanishes on the horizontal face, it is
analytically divisible by the distinguished scalar coordinate. -/
theorem exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero
    {f : P × ℝ → ℝ} (hf : AnalyticAt ℝ f 0)
    (hface : ∀ᶠ p in nhds (0 : P), f (p, 0) = 0) :
    ∃ q : P × ℝ → ℝ,
      AnalyticAt ℝ q 0 ∧
      ∀ᶠ x in nhds 0, f x = x.2 * q x := by
  obtain ⟨q, hq, hdiv⟩ := exists_analyticAt_coordinate_hadamard_quotient hf
  have hfst : Tendsto (fun x : P × ℝ ↦ x.1) (nhds 0) (nhds 0) :=
    (ContinuousLinearMap.fst ℝ P ℝ).continuous.continuousAt
  have hface' : ∀ᶠ x : P × ℝ in nhds 0,
      f (coordinateZeroProjection x) = 0 := by
    simpa only [coordinateZeroProjection_apply] using hfst.eventually hface
  refine ⟨q, hq, ?_⟩
  filter_upwards [hdiv, hface'] with x hx hzx
  linarith

/-- Coordinate Hadamard division transported through a continuous linear
equivalence.  This is the convenient form for an arbitrary split scalar
coordinate: `e` puts that coordinate last. -/
theorem exists_analyticAt_eq_equiv_lastCoordinate_mul_of_eventually_face_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : E ≃L[ℝ] P × ℝ)
    {f : E → ℝ} (hf : AnalyticAt ℝ f 0)
    (hface : ∀ᶠ p in nhds (0 : P), f (e.symm (p, 0)) = 0) :
    ∃ q : E → ℝ,
      AnalyticAt ℝ q 0 ∧
      ∀ᶠ x in nhds 0, f x = (e x).2 * q x := by
  let f' : P × ℝ → ℝ := f ∘ e.symm
  have he0 : e (0 : E) = 0 := e.map_zero
  have hes0 : e.symm (0 : P × ℝ) = 0 := e.symm.map_zero
  have hf' : AnalyticAt ℝ f' 0 := by
    have houter : AnalyticAt ℝ f (e.symm 0) := by
      rw [hes0]
      exact hf
    exact houter.comp (e.symm.toContinuousLinearMap.analyticAt 0)
  obtain ⟨q', hq', hdiv⟩ :=
    exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero hf' hface
  let q : E → ℝ := q' ∘ e
  have hq : AnalyticAt ℝ q 0 := by
    have houter : AnalyticAt ℝ q' (e 0) := by
      rw [he0]
      exact hq'
    exact houter.comp (e.toContinuousLinearMap.analyticAt 0)
  refine ⟨q, hq, ?_⟩
  have heT : Tendsto e (nhds (0 : E)) (nhds (0 : P × ℝ)) := by
    convert e.continuous.continuousAt.tendsto using 1 <;> simp
  filter_upwards [heT.eventually hdiv] with x hx
  change f x = (e x).2 * q' (e x)
  have hx' : f' (e x) = (e x).2 * q' (e x) := hx
  simpa only [f', Function.comp_apply, e.symm_apply_apply] using hx'

end

end ProofProject
