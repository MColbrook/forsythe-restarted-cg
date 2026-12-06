module

public import RestartedCG.BlockTrackingStatement

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

private theorem blockErrorGrowth_nonneg {L : ℝ} (hL : 0 ≤ L) (k : ℕ) :
    0 ≤ blockErrorGrowth L k :=
  Finset.sum_nonneg fun i _ ↦ pow_nonneg hL i

private theorem blockErrorGrowth_succ (L : ℝ) (k : ℕ) :
    blockErrorGrowth L (k + 1) = L * blockErrorGrowth L k + 1 := by
  unfold blockErrorGrowth
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, pow_succ']

theorem finiteStepErrorPropagation.{u} : FiniteStepErrorPropagation.{u} := by
  intro E _ G x y n l L C θ hL hC hθ hθone hLip hdef k hk
  induction k with
  | zero => simp [blockErrorGrowth]
  | succ k ih =>
    have hkl : k < l := Nat.lt_of_succ_le hk
    have hpower : C * θ ^ (n + k) ≤ C * θ ^ n := by
      rw [pow_add, ← mul_assoc]
      exact mul_le_of_le_one_right (mul_nonneg hC (pow_nonneg hθ n))
        (pow_le_one₀ hθ hθone)
    rw [Function.iterate_succ_apply', Nat.add_succ]
    calc
      _ ≤ dist (G ((G^[k]) y)) (G (x (n + k))) +
          dist (G (x (n + k))) (x (n + k + 1)) := dist_triangle _ _ _
      _ ≤ L * dist ((G^[k]) y) (x (n + k)) + C * θ ^ n :=
        add_le_add (hLip k hkl) ((hdef k hkl).trans hpower)
      _ ≤ L * (L ^ k * dist y (x n) + C * θ ^ n * blockErrorGrowth L k) + C * θ ^ n :=
        add_le_add (mul_le_mul_of_nonneg_left (ih hkl.le) hL) le_rfl
      _ = _ := by rw [blockErrorGrowth_succ, pow_succ']; ring

theorem finiteBlockDefectFromStepDefect.{u} : FiniteBlockDefectFromStepDefect.{u} := by
  intro E _ G x l L C θ hL hC hθ hθone hLip hdef n
  have h := finiteStepErrorPropagation E G x (x n) n l L C θ hL hC hθ hθone
    (hLip n) (fun k _ ↦ hdef (n + k)) l le_rfl
  simpa only [dist_self, mul_zero, zero_add, mul_right_comm] using h

theorem geometricTrackingBetweenBlocks.{u} : GeometricTrackingBetweenBlocks.{u} := by
  intro E _ G x y l L C A θ hl hL hC hA hθ hθone hLip hdef hblock
  have htrack (j : ℕ) : dist ((G^[j * l]) y) (x (j * l)) ≤ A * θ ^ (j * l) := by
    simpa only [← Function.iterate_mul, ← pow_mul, Nat.mul_comm l j] using hblock j
  let D (r : ℕ) := L ^ r * A + C * blockErrorGrowth L r
  have hD (r : ℕ) : 0 ≤ D r :=
    add_nonneg (mul_nonneg (pow_nonneg hL r) hA)
      (mul_nonneg hC (blockErrorGrowth_nonneg hL r))
  let B : ℝ := ∑ r ∈ Finset.range l, D r / θ ^ r
  refine ⟨B, Finset.sum_nonneg (fun r _ ↦ div_nonneg (hD r) (pow_nonneg hθ.le r)), ?_⟩
  intro n
  let j := n / l
  let r := n % l
  let t := j * l
  have hr : r < l := Nat.mod_lt n hl
  have hn : t + r = n := by
    dsimp only [t, j, r]
    rw [Nat.mul_comm (n / l) l]
    exact Nat.div_add_mod n l
  have hiter (k : ℕ) : (G^[k]) ((G^[t]) y) = (G^[t + k]) y := by
    rw [Nat.add_comm t k, Function.iterate_add_apply]
  have h₁ := finiteStepErrorPropagation E G x ((G^[t]) y) t l L C θ
    hL hC hθ.le hθone (fun k _ ↦ by rw [hiter]; exact hLip (t + k))
    (fun k _ ↦ hdef (t + k)) r hr.le
  rw [hiter, hn] at h₁
  have h₂ : dist ((G^[n]) y) (x n) ≤ D r * θ ^ t := by
    refine h₁.trans ?_
    calc
      _ ≤ L ^ r * (A * θ ^ t) + C * θ ^ t * blockErrorGrowth L r :=
        add_le_add (mul_le_mul_of_nonneg_left (htrack j) (pow_nonneg hL r)) le_rfl
      _ = _ := by dsimp only [D]; ring
  have hterm : D r / θ ^ r ≤ B :=
    Finset.single_le_sum (fun k _ ↦ div_nonneg (hD k) (pow_nonneg hθ.le k))
      (Finset.mem_range.mpr hr)
  refine h₂.trans ?_
  calc
    D r * θ ^ t = (D r / θ ^ r) * θ ^ n := by
      rw [← hn, pow_add]
      field_simp [pow_ne_zero r hθ.ne']
    _ ≤ B * θ ^ n := mul_le_mul_of_nonneg_right hterm (pow_nonneg hθ.le n)

end ForsytheCG
