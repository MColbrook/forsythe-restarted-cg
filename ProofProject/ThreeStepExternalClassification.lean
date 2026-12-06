module

public import ProofProject.ThreeStepLimitFactors

@[expose] public section


/-!
# Classification by the limiting two-block multiplier

For one fixed coordinate, the even squared weights satisfy a scalar exact
recurrence. This module treats the elementary recurrence argument and
then applies it to the convergent restart-three cubics and energy.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

/-- A recurrence whose multiplier tends below one is eventually bounded by
an explicit geometric progression. -/
theorem nonnegative_recurrence_geometric_of_abs_limit_lt_one
    {w r : ℕ → ℝ} {m : ℝ}
    (hw : ∀ n, 0 ≤ w n)
    (hrec : ∀ n, w (n + 1) = r n * w n)
    (hr : Tendsto r atTop (nhds (m ^ 2)))
    (hm : |m| < 1) :
    let q := (m ^ 2 + 1) / 2
    0 ≤ q ∧ q < 1 ∧
      ∃ N, ∀ n, w (N + n) ≤ w N * q ^ n := by
  let q := (m ^ 2 + 1) / 2
  have hmSq : m ^ 2 < 1 := by
    nlinarith [sq_abs m, abs_nonneg m, sq_nonneg (1 - |m|)]
  have hq0 : 0 ≤ q := by
    dsimp [q]
    nlinarith [sq_nonneg m]
  have hq1 : q < 1 := by
    dsimp [q]
    linarith
  have hmSqQ : m ^ 2 < q := by
    dsimp [q]
    linarith
  have hevent : ∀ᶠ n in atTop, r n < q :=
    hr.eventually (eventually_lt_nhds hmSqQ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  refine ⟨hq0, hq1, N, ?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      calc
        w (N + (n + 1)) = r (N + n) * w (N + n) := by
          simpa [Nat.add_assoc] using hrec (N + n)
        _ ≤ q * w (N + n) :=
          mul_le_mul_of_nonneg_right (hN (N + n) (by omega)).le (hw _)
        _ ≤ q * (w N * q ^ n) :=
          mul_le_mul_of_nonneg_left ih hq0
        _ = w N * q ^ (n + 1) := by rw [pow_succ]; ring

/-- If the limiting multiplier has modulus greater than one, a bounded
nonnegative exact recurrence must hit zero at a finite time. -/
theorem nonnegative_bounded_recurrence_deleted_of_one_lt_abs_limit
    {w r : ℕ → ℝ} {m : ℝ}
    (hw : ∀ n, 0 ≤ w n) (hwle : ∀ n, w n ≤ 1)
    (hrec : ∀ n, w (n + 1) = r n * w n)
    (hr : Tendsto r atTop (nhds (m ^ 2)))
    (hm : 1 < |m|) :
    ∃ n, w n = 0 := by
  let q := (m ^ 2 + 1) / 2
  have hmSq : 1 < m ^ 2 := by
    nlinarith [sq_abs m, abs_nonneg m, sq_nonneg (|m| - 1)]
  have hq1 : 1 < q := by
    dsimp [q]
    linarith
  have hqSq : q < m ^ 2 := by
    dsimp [q]
    linarith
  have hevent : ∀ᶠ n in atTop, q < r n :=
    hr.eventually (eventually_gt_nhds hqSq)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hevent
  by_contra hdelete
  have hwne : ∀ n, w n ≠ 0 := by
    intro n hn
    exact hdelete ⟨n, hn⟩
  have hwpos : ∀ n, 0 < w n := by
    intro n
    exact lt_of_le_of_ne (hw n) (Ne.symm (hwne n))
  have hgrowth : ∀ n, w N * q ^ n ≤ w (N + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        calc
          w N * q ^ (n + 1) = q * (w N * q ^ n) := by
            rw [pow_succ]
            ring
          _ ≤ q * w (N + n) :=
            mul_le_mul_of_nonneg_left ih (zero_le_one.trans hq1.le)
          _ ≤ r (N + n) * w (N + n) :=
            mul_le_mul_of_nonneg_right (hN (N + n) (by omega)).le (hw _)
          _ = w (N + (n + 1)) := by
            simpa [Nat.add_assoc] using (hrec (N + n)).symm
  have hpow := tendsto_pow_atTop_atTop_of_one_lt hq1
  have hpEventually : ∀ᶠ n in atTop, 1 / w N < q ^ n :=
    hpow.eventually (eventually_gt_atTop (1 / w N))
  obtain ⟨n, hn⟩ := hpEventually.exists
  have hone : 1 < w N * q ^ n := by
    calc
      1 = w N * (1 / w N) := by field_simp [hwne N]
      _ < w N * q ^ n := mul_lt_mul_of_pos_left hn (hwpos N)
  linarith [hgrowth n, hwle (N + n)]

/-- A real unit-modulus signed multiplier is exactly `1` or `-1`. -/
theorem real_eq_one_or_neg_one_of_abs_eq_one {m : ℝ} (hm : |m| = 1) :
    m = 1 ∨ m = -1 := by
  apply sq_eq_one_iff.mp
  calc
    m ^ 2 = |m| ^ 2 := (sq_abs m).symm
    _ = 1 := by rw [hm]; norm_num

/-- The signed multiplier in one exact two-block recurrence. -/
def threeStepSignedTwoBlockMultiplier
    (lam : ι → ℝ) (y : ℕ → ι → ℝ) (i : ι) (k : ℕ) : ℝ :=
  threeStepBlockProduct lam (y k) (y (k + 1)) (lam i) /
    Real.sqrt
      (threeStepOrbitEnergy lam y k * threeStepOrbitEnergy lam y (k + 1))

/-- Exact squared-weight recurrence at an arbitrary block boundary. -/
theorem threeStepOrbit_squaredWeight_twoBlock_recurrence
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (i : ι) (k : ℕ) :
    spectralWeight (y (k + 2)) i =
      threeStepSignedTwoBlockMultiplier lam y i k ^ 2 *
        spectralWeight (y k) i := by
  have hrec := threeStep_two_block_recurrence
    (hblock k) (hblock (k + 1)) i
  unfold spectralWeight
  rw [show y (k + 2) i =
      threeStepBlockProduct lam (y k) (y (k + 1)) (lam i) * y k i /
        Real.sqrt
          (threeStepOrbitEnergy lam y k *
            threeStepOrbitEnergy lam y (k + 1)) by
    simpa [threeStepOrbitEnergy] using hrec]
  unfold threeStepSignedTwoBlockMultiplier
  ring

/-- The even two-block signed multiplier converges to the quotient of the
limiting cubic product by the limiting energy. -/
theorem threeStepOrbit_even_signedMultiplier_tendsto
    {lam : ι → ℝ} {y : ℕ → ι → ℝ} (i : ι)
    {L H : ℝ} (hHpos : 0 < H)
    (hq : Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1))
        (lam i)) atTop (nhds L))
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H)) :
    Tendsto (fun n ↦ threeStepSignedTwoBlockMultiplier lam y i (2 * n))
      atTop (nhds (L / H)) := by
  have he : Tendsto
      (fun n ↦ threeStepOrbitEnergy lam y (2 * n)) atTop (nhds H) :=
    hH.comp (strictMono_id.const_mul (by omega : 0 < 2)).tendsto_atTop
  have ho : Tendsto
      (fun n ↦ threeStepOrbitEnergy lam y (2 * n + 1)) atTop (nhds H) :=
    hH.comp
      ((strictMono_id.const_mul (by omega : 0 < 2)).add_const 1).tendsto_atTop
  have hden0 : Tendsto
      (fun n ↦ Real.sqrt
        (threeStepOrbitEnergy lam y (2 * n) *
          threeStepOrbitEnergy lam y (2 * n + 1)))
      atTop (nhds (Real.sqrt (H * H))) :=
    (Real.continuous_sqrt.tendsto (H * H)).comp (he.mul ho)
  have hsqrt : Real.sqrt (H * H) = H := by
    rw [show H * H = H ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_pos hHpos]
  have hden : Tendsto
      (fun n ↦ Real.sqrt
        (threeStepOrbitEnergy lam y (2 * n) *
          threeStepOrbitEnergy lam y (2 * n + 1)))
      atTop (nhds H) := by simpa [hsqrt] using hden0
  change Tendsto
    ((fun n ↦ threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1))
        (lam i)) /
      (fun n ↦ Real.sqrt
        (threeStepOrbitEnergy lam y (2 * n) *
          threeStepOrbitEnergy lam y (2 * n + 1))))
    atTop (nhds (L / H))
  exact hq.div hden hHpos.ne'

/-- Explicit eventual geometric decay of one even squared weight when the
limiting signed multiplier has modulus below one. -/
theorem threeStepOrbit_even_weight_geometric_of_abs_multiplier_lt_one
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (i : ι) {L H : ℝ} (hHpos : 0 < H)
    (hq : Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1))
        (lam i)) atTop (nhds L))
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H))
    (hm : |L / H| < 1) :
    let q := ((L / H) ^ 2 + 1) / 2
    0 ≤ q ∧ q < 1 ∧
      ∃ N, ∀ n,
        spectralWeight (y (2 * (N + n))) i ≤
          spectralWeight (y (2 * N)) i * q ^ n := by
  let w : ℕ → ℝ := fun n ↦ spectralWeight (y (2 * n)) i
  let r : ℕ → ℝ := fun n ↦
    threeStepSignedTwoBlockMultiplier lam y i (2 * n) ^ 2
  have hw : ∀ n, 0 ≤ w n := fun n ↦ by
    dsimp [w, spectralWeight]
    positivity
  have hrec : ∀ n, w (n + 1) = r n * w n := by
    intro n
    dsimp [w, r]
    simpa [Nat.mul_add, Nat.add_assoc] using
      threeStepOrbit_squaredWeight_twoBlock_recurrence hblock i (2 * n)
  have hr : Tendsto r atTop (nhds ((L / H) ^ 2)) :=
    (threeStepOrbit_even_signedMultiplier_tendsto i hHpos hq hH).pow 2
  simpa [w] using
    nonnegative_recurrence_geometric_of_abs_limit_lt_one hw hrec hr hm

/-- If the limiting even signed multiplier has modulus greater than one, the
coordinate is exactly deleted at a finite even time. -/
theorem threeStepOrbit_even_coordinate_deleted_of_one_lt_abs_multiplier
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (i : ι) {L H : ℝ} (hHpos : 0 < H)
    (hq : Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1))
        (lam i)) atTop (nhds L))
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H))
    (hm : 1 < |L / H|) :
    ∃ n, y (2 * n) i = 0 := by
  let w : ℕ → ℝ := fun n ↦ spectralWeight (y (2 * n)) i
  let r : ℕ → ℝ := fun n ↦
    threeStepSignedTwoBlockMultiplier lam y i (2 * n) ^ 2
  have hw : ∀ n, 0 ≤ w n := fun n ↦ by
    dsimp [w, spectralWeight]
    positivity
  have hwle : ∀ n, w n ≤ 1 := by
    intro n
    dsimp [w]
    have hunit := isThreeStepSpectralBlock_source_unit (hblock (2 * n))
    calc
      spectralWeight (y (2 * n)) i ≤
          ∑ j, spectralWeight (y (2 * n)) j :=
        Finset.single_le_sum (fun j _ ↦ sq_nonneg (y (2 * n) j))
          (Finset.mem_univ i)
      _ = 1 := by simpa [spectralWeight] using hunit
  have hrec : ∀ n, w (n + 1) = r n * w n := by
    intro n
    dsimp [w, r]
    simpa [Nat.mul_add, Nat.add_assoc] using
      threeStepOrbit_squaredWeight_twoBlock_recurrence hblock i (2 * n)
  have hr : Tendsto r atTop (nhds ((L / H) ^ 2)) :=
    (threeStepOrbit_even_signedMultiplier_tendsto i hHpos hq hH).pow 2
  obtain ⟨n, hn⟩ :=
    nonnegative_bounded_recurrence_deleted_of_one_lt_abs_limit
      hw hwle hrec hr hm
  refine ⟨n, ?_⟩
  exact sq_eq_zero_iff.mp (by simpa [w, spectralWeight] using hn)

/-- Unit modulus splits into the completion equation and the unique signed
neutral alternative. -/
theorem threeStep_limitingMultiplier_unit_split
    {L H : ℝ} (hH : H ≠ 0) (hm : |L / H| = 1) :
    ((L / H = 1) ∧ L = H) ∨ ((L / H = -1) ∧ L = -H) := by
  rcases real_eq_one_or_neg_one_of_abs_eq_one hm with hplus | hminus
  · left
    refine ⟨hplus, ?_⟩
    exact (div_eq_one_iff_eq hH).mp hplus
  · right
    refine ⟨hminus, ?_⟩
    have heq := (div_eq_iff hH).mp hminus
    linarith

/-- Odd-parity version of signed multiplier convergence.  The scalar
recurrence lemmas above can therefore be applied verbatim to odd weights. -/
theorem threeStepOrbit_odd_signedMultiplier_tendsto
    {lam : ι → ℝ} {y : ℕ → ι → ℝ} (i : ι)
    {L H : ℝ} (hHpos : 0 < H)
    (hq : Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n + 1)) (y (2 * n + 2))
        (lam i)) atTop (nhds L))
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H)) :
    Tendsto (fun n ↦
      threeStepSignedTwoBlockMultiplier lam y i (2 * n + 1))
      atTop (nhds (L / H)) := by
  have ho : Tendsto
      (fun n ↦ threeStepOrbitEnergy lam y (2 * n + 1)) atTop (nhds H) :=
    hH.comp
      ((strictMono_id.const_mul (by omega : 0 < 2)).add_const 1).tendsto_atTop
  have he : Tendsto
      (fun n ↦ threeStepOrbitEnergy lam y (2 * n + 2)) atTop (nhds H) :=
    hH.comp
      ((strictMono_id.const_mul (by omega : 0 < 2)).add_const 2).tendsto_atTop
  have hden0 : Tendsto
      (fun n ↦ Real.sqrt
        (threeStepOrbitEnergy lam y (2 * n + 1) *
          threeStepOrbitEnergy lam y (2 * n + 2)))
      atTop (nhds (Real.sqrt (H * H))) :=
    (Real.continuous_sqrt.tendsto (H * H)).comp (ho.mul he)
  have hsqrt : Real.sqrt (H * H) = H := by
    rw [show H * H = H ^ 2 by ring, Real.sqrt_sq_eq_abs, abs_of_pos hHpos]
  have hden : Tendsto
      (fun n ↦ Real.sqrt
        (threeStepOrbitEnergy lam y (2 * n + 1) *
          threeStepOrbitEnergy lam y (2 * n + 2)))
      atTop (nhds H) := by simpa [hsqrt] using hden0
  change Tendsto
    ((fun n ↦ threeStepBlockProduct lam (y (2 * n + 1)) (y (2 * n + 2))
        (lam i)) /
      (fun n ↦ Real.sqrt
        (threeStepOrbitEnergy lam y (2 * n + 1) *
          threeStepOrbitEnergy lam y (2 * n + 2))))
    atTop (nhds (L / H))
  exact hq.div hden hHpos.ne'

/-- Completion-polynomial spelling of the even geometric-decay theorem. -/
theorem threeStepOrbit_even_weight_geometric_of_limit_cubics
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {cEven cOdd : Fin 3 → ℝ} {H : ℝ} (hHpos : 0 < H)
    (hqEven : ∀ t : ℝ, Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) t)
      atTop
      (nhds (threeStepLimitEval cEven t * threeStepLimitEval cOdd t)))
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H))
    (i : ι)
    (hm : |(threeStepLimitEval cEven (lam i) *
        threeStepLimitEval cOdd (lam i)) / H| < 1) :
    let m := (threeStepLimitEval cEven (lam i) *
      threeStepLimitEval cOdd (lam i)) / H
    let q := (m ^ 2 + 1) / 2
    0 ≤ q ∧ q < 1 ∧
      ∃ N, ∀ n,
        spectralWeight (y (2 * (N + n))) i ≤
          spectralWeight (y (2 * N)) i * q ^ n := by
  exact threeStepOrbit_even_weight_geometric_of_abs_multiplier_lt_one
    hblock i hHpos (hqEven (lam i)) hH hm

/-- Completion-polynomial spelling of the finite-deletion theorem. -/
theorem threeStepOrbit_even_coordinate_deleted_of_limit_cubics
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    {cEven cOdd : Fin 3 → ℝ} {H : ℝ} (hHpos : 0 < H)
    (hqEven : ∀ t : ℝ, Tendsto
      (fun n ↦ threeStepBlockProduct lam (y (2 * n)) (y (2 * n + 1)) t)
      atTop
      (nhds (threeStepLimitEval cEven t * threeStepLimitEval cOdd t)))
    (hH : Tendsto (threeStepOrbitEnergy lam y) atTop (nhds H))
    (i : ι)
    (hm : 1 < |(threeStepLimitEval cEven (lam i) *
        threeStepLimitEval cOdd (lam i)) / H|) :
    ∃ n, y (2 * n) i = 0 := by
  exact threeStepOrbit_even_coordinate_deleted_of_one_lt_abs_multiplier
    hblock i hHpos (hqEven (lam i)) hH hm

/-- At unit modulus, a limiting spectral node is either a completion node
or has the unique signed neutral multiplier `-1`. -/
theorem threeStep_limit_cubics_unit_multiplier_split
    {lam : ι → ℝ} {cEven cOdd : Fin 3 → ℝ} {H : ℝ}
    (hHpos : 0 < H) (i : ι)
    (hm : |(threeStepLimitEval cEven (lam i) *
        threeStepLimitEval cOdd (lam i)) / H| = 1) :
    (((threeStepLimitEval cEven (lam i) *
          threeStepLimitEval cOdd (lam i)) / H = 1) ∧
        threeStepLimitEval cEven (lam i) *
          threeStepLimitEval cOdd (lam i) = H) ∨
      (((threeStepLimitEval cEven (lam i) *
          threeStepLimitEval cOdd (lam i)) / H = -1) ∧
        threeStepLimitEval cEven (lam i) *
          threeStepLimitEval cOdd (lam i) = -H) := by
  exact threeStep_limitingMultiplier_unit_split hHpos.ne' hm

end

end ProofProject
