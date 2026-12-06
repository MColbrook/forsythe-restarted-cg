module

public import RestartedCG.QuarticExampleRootJetBoundsStatement
public import RestartedCG.QuarticExampleRootJetRelations
public import RestartedCG.QuarticExampleRootPolynomialDerivative
public import RestartedCG.QuarticExampleRootJetArithmetic

@[expose] public section


namespace ForsytheCG

open Polynomial ProofProject

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 5000 in
private theorem boundImplicitDerivatives (a b v : ℕ → ℝ)
    (ha₀ : supplementDyadic (-14) < |a 0|)
    (ha : ∀ k ≤ 4, |a k| ≤ supplementDyadic 44)
    (hb : ∀ k ≤ 4, |b k| ≤ supplementDyadic 44)
    (hv₁ : |v 1| ≤ supplementDyadic 58)
    (hE2 : rootJetEquation2 a b v = 0) (hE3 : rootJetEquation3 a b v = 0)
    (hE4 : rootJetEquation4 a b v = 0) (hE5 : rootJetEquation5 a b v = 0) :
    |v 2| < supplementDyadic 175 ∧ |v 3| < supplementDyadic 294 ∧
      |v 4| < supplementDyadic 420 ∧ |v 5| < supplementDyadic 550 := by
  let D := supplementDyadic 44
  have hA (k : ℕ) (hk : k ≤ 4) : |a k| ≤ D := ha k hk
  have hB (k : ℕ) (hk : k ≤ 4) : |b k| ≤ D := hb k hk
  have hDen : 0 < supplementDyadic (-14) := zpow_pos (by norm_num) _
  have hmul : supplementDyadic (-14) * supplementDyadic 58 = D := by norm_num [D, supplementDyadic]
  have hA2_1 : |a 1 * (v 1) ^ 2| ≤ D * |v 1| ^ 2 := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hA 1 (by norm_num)
  have hASum2 : |a 1 * (v 1) ^ 2| ≤ D * |v 1| ^ 2 := by
    calc
      _ ≤ |a 1 * (v 1) ^ 2| := le_rfl
      _ ≤ _ := hA2_1
  have hB2_1 : |b 1 * v 1| ≤ D * |v 1| := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hB 1 (by norm_num)
  have hBSum2 : |b 1 * v 1| ≤ D * |v 1| := by
    calc
      _ ≤ |b 1 * v 1| := le_rfl
      _ ≤ _ := hB2_1
  have hrel2 : a 0 * v 2 = (2 : ℝ) * (b 1 * v 1) - (a 1 * (v 1) ^ 2) := by
    unfold rootJetEquation2 at hE2
    linear_combination hE2
  have h2 : |v 2| ≤ supplementDyadic 58 * rootJetPositiveMajorant2 |v 1| := by
    apply (mul_le_mul_iff_right₀ hDen).mp
    apply (mul_le_mul_of_nonneg_right ha₀.le (abs_nonneg _)).trans
    rw [← abs_mul, hrel2, ← mul_assoc (supplementDyadic (-14)) (supplementDyadic 58), hmul]
    apply (abs_sub _ _).trans
    rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    calc
      _ ≤ (2 : ℝ) * (D * |v 1|) + (D * |v 1| ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hBSum2 (by norm_num)) hASum2
      _ = D * rootJetPositiveMajorant2 |v 1| := by unfold rootJetPositiveMajorant2; ring
  have hA3_1 : |a 2 * (v 1) ^ 3| ≤ D * |v 1| ^ 3 := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hA 2 (by norm_num)
  have hA3_2 : |(3 : ℝ) * a 1 * v 1 * v 2| ≤ (3 : ℝ) * D * |v 1| * |v 2| := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hA 1 (by norm_num)
  have hASum3 : |a 2 * (v 1) ^ 3 + (3 : ℝ) * a 1 * v 1 * v 2| ≤ D * |v 1| ^ 3 + (3 : ℝ) * D * |v 1| * |v 2| := by
    calc
      _ ≤ |a 2 * (v 1) ^ 3| + |(3 : ℝ) * a 1 * v 1 * v 2| := (abs_add_le _ _).trans (add_le_add (le_rfl) le_rfl)
      _ ≤ _ := add_le_add (hA3_1) hA3_2
  have hB3_1 : |b 2 * (v 1) ^ 2| ≤ D * |v 1| ^ 2 := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hB 2 (by norm_num)
  have hB3_2 : |b 1 * v 2| ≤ D * |v 2| := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hB 1 (by norm_num)
  have hBSum3 : |b 2 * (v 1) ^ 2 + b 1 * v 2| ≤ D * |v 1| ^ 2 + D * |v 2| := by
    calc
      _ ≤ |b 2 * (v 1) ^ 2| + |b 1 * v 2| := (abs_add_le _ _).trans (add_le_add (le_rfl) le_rfl)
      _ ≤ _ := add_le_add (hB3_1) hB3_2
  have hrel3 : a 0 * v 3 = (3 : ℝ) * (b 2 * (v 1) ^ 2 + b 1 * v 2) - (a 2 * (v 1) ^ 3 + (3 : ℝ) * a 1 * v 1 * v 2) := by
    unfold rootJetEquation3 at hE3
    linear_combination hE3
  have h3 : |v 3| ≤ supplementDyadic 58 * rootJetPositiveMajorant3 |v 1| |v 2| := by
    apply (mul_le_mul_iff_right₀ hDen).mp
    apply (mul_le_mul_of_nonneg_right ha₀.le (abs_nonneg _)).trans
    rw [← abs_mul, hrel3, ← mul_assoc (supplementDyadic (-14)) (supplementDyadic 58), hmul]
    apply (abs_sub _ _).trans
    rw [abs_mul, show |(3 : ℝ)| = 3 by norm_num]
    calc
      _ ≤ (3 : ℝ) * (D * |v 1| ^ 2 + D * |v 2|) + (D * |v 1| ^ 3 + (3 : ℝ) * D * |v 1| * |v 2|) :=
        add_le_add (mul_le_mul_of_nonneg_left hBSum3 (by norm_num)) hASum3
      _ = D * rootJetPositiveMajorant3 |v 1| |v 2| := by unfold rootJetPositiveMajorant3; ring
  have hA4_1 : |a 3 * (v 1) ^ 4| ≤ D * |v 1| ^ 4 := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hA 3 (by norm_num)
  have hA4_2 : |(6 : ℝ) * a 2 * (v 1) ^ 2 * v 2| ≤ (6 : ℝ) * D * |v 1| ^ 2 * |v 2| := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hA 2 (by norm_num)
  have hA4_3 : |(3 : ℝ) * a 1 * (v 2) ^ 2| ≤ (3 : ℝ) * D * |v 2| ^ 2 := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hA 1 (by norm_num)
  have hA4_4 : |(4 : ℝ) * a 1 * v 1 * v 3| ≤ (4 : ℝ) * D * |v 1| * |v 3| := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hA 1 (by norm_num)
  have hASum4 : |a 3 * (v 1) ^ 4 + (6 : ℝ) * a 2 * (v 1) ^ 2 * v 2 + (3 : ℝ) * a 1 * (v 2) ^ 2 + (4 : ℝ) * a 1 * v 1 * v 3| ≤ D * |v 1| ^ 4 + (6 : ℝ) * D * |v 1| ^ 2 * |v 2| + (3 : ℝ) * D * |v 2| ^ 2 + (4 : ℝ) * D * |v 1| * |v 3| := by
    calc
      _ ≤ |a 3 * (v 1) ^ 4| + |(6 : ℝ) * a 2 * (v 1) ^ 2 * v 2| + |(3 : ℝ) * a 1 * (v 2) ^ 2| + |(4 : ℝ) * a 1 * v 1 * v 3| := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (le_rfl) le_rfl)) le_rfl)) le_rfl)
      _ ≤ _ := add_le_add (add_le_add (add_le_add (hA4_1) hA4_2) hA4_3) hA4_4
  have hB4_1 : |b 3 * (v 1) ^ 3| ≤ D * |v 1| ^ 3 := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hB 3 (by norm_num)
  have hB4_2 : |(3 : ℝ) * b 2 * v 1 * v 2| ≤ (3 : ℝ) * D * |v 1| * |v 2| := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hB 2 (by norm_num)
  have hB4_3 : |b 1 * v 3| ≤ D * |v 3| := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hB 1 (by norm_num)
  have hBSum4 : |b 3 * (v 1) ^ 3 + (3 : ℝ) * b 2 * v 1 * v 2 + b 1 * v 3| ≤ D * |v 1| ^ 3 + (3 : ℝ) * D * |v 1| * |v 2| + D * |v 3| := by
    calc
      _ ≤ |b 3 * (v 1) ^ 3| + |(3 : ℝ) * b 2 * v 1 * v 2| + |b 1 * v 3| := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (le_rfl) le_rfl)) le_rfl)
      _ ≤ _ := add_le_add (add_le_add (hB4_1) hB4_2) hB4_3
  have hrel4 : a 0 * v 4 = (4 : ℝ) * (b 3 * (v 1) ^ 3 + (3 : ℝ) * b 2 * v 1 * v 2 + b 1 * v 3) - (a 3 * (v 1) ^ 4 + (6 : ℝ) * a 2 * (v 1) ^ 2 * v 2 + (3 : ℝ) * a 1 * (v 2) ^ 2 + (4 : ℝ) * a 1 * v 1 * v 3) := by
    unfold rootJetEquation4 at hE4
    linear_combination hE4
  have h4 : |v 4| ≤ supplementDyadic 58 * rootJetPositiveMajorant4 |v 1| |v 2| |v 3| := by
    apply (mul_le_mul_iff_right₀ hDen).mp
    apply (mul_le_mul_of_nonneg_right ha₀.le (abs_nonneg _)).trans
    rw [← abs_mul, hrel4, ← mul_assoc (supplementDyadic (-14)) (supplementDyadic 58), hmul]
    apply (abs_sub _ _).trans
    rw [abs_mul, show |(4 : ℝ)| = 4 by norm_num]
    calc
      _ ≤ (4 : ℝ) * (D * |v 1| ^ 3 + (3 : ℝ) * D * |v 1| * |v 2| + D * |v 3|) + (D * |v 1| ^ 4 + (6 : ℝ) * D * |v 1| ^ 2 * |v 2| + (3 : ℝ) * D * |v 2| ^ 2 + (4 : ℝ) * D * |v 1| * |v 3|) :=
        add_le_add (mul_le_mul_of_nonneg_left hBSum4 (by norm_num)) hASum4
      _ = D * rootJetPositiveMajorant4 |v 1| |v 2| |v 3| := by unfold rootJetPositiveMajorant4; ring
  have hA5_1 : |a 4 * (v 1) ^ 5| ≤ D * |v 1| ^ 5 := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hA 4 (by norm_num)
  have hA5_2 : |(10 : ℝ) * a 3 * (v 1) ^ 3 * v 2| ≤ (10 : ℝ) * D * |v 1| ^ 3 * |v 2| := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hA 3 (by norm_num)
  have hA5_3 : |(15 : ℝ) * a 2 * v 1 * (v 2) ^ 2| ≤ (15 : ℝ) * D * |v 1| * |v 2| ^ 2 := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hA 2 (by norm_num)
  have hA5_4 : |(10 : ℝ) * a 2 * (v 1) ^ 2 * v 3| ≤ (10 : ℝ) * D * |v 1| ^ 2 * |v 3| := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hA 2 (by norm_num)
  have hA5_5 : |(10 : ℝ) * a 1 * v 2 * v 3| ≤ (10 : ℝ) * D * |v 2| * |v 3| := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hA 1 (by norm_num)
  have hA5_6 : |(5 : ℝ) * a 1 * v 1 * v 4| ≤ (5 : ℝ) * D * |v 1| * |v 4| := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hA 1 (by norm_num)
  have hASum5 : |a 4 * (v 1) ^ 5 + (10 : ℝ) * a 3 * (v 1) ^ 3 * v 2 + (15 : ℝ) * a 2 * v 1 * (v 2) ^ 2 + (10 : ℝ) * a 2 * (v 1) ^ 2 * v 3 + (10 : ℝ) * a 1 * v 2 * v 3 + (5 : ℝ) * a 1 * v 1 * v 4| ≤ D * |v 1| ^ 5 + (10 : ℝ) * D * |v 1| ^ 3 * |v 2| + (15 : ℝ) * D * |v 1| * |v 2| ^ 2 + (10 : ℝ) * D * |v 1| ^ 2 * |v 3| + (10 : ℝ) * D * |v 2| * |v 3| + (5 : ℝ) * D * |v 1| * |v 4| := by
    calc
      _ ≤ |a 4 * (v 1) ^ 5| + |(10 : ℝ) * a 3 * (v 1) ^ 3 * v 2| + |(15 : ℝ) * a 2 * v 1 * (v 2) ^ 2| + |(10 : ℝ) * a 2 * (v 1) ^ 2 * v 3| + |(10 : ℝ) * a 1 * v 2 * v 3| + |(5 : ℝ) * a 1 * v 1 * v 4| := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (le_rfl) le_rfl)) le_rfl)) le_rfl)) le_rfl)) le_rfl)
      _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (hA5_1) hA5_2) hA5_3) hA5_4) hA5_5) hA5_6
  have hB5_1 : |b 4 * (v 1) ^ 4| ≤ D * |v 1| ^ 4 := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hB 4 (by norm_num)
  have hB5_2 : |(6 : ℝ) * b 3 * (v 1) ^ 2 * v 2| ≤ (6 : ℝ) * D * |v 1| ^ 2 * |v 2| := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hB 3 (by norm_num)
  have hB5_3 : |(3 : ℝ) * b 2 * (v 2) ^ 2| ≤ (3 : ℝ) * D * |v 2| ^ 2 := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hB 2 (by norm_num)
  have hB5_4 : |(4 : ℝ) * b 2 * v 1 * v 3| ≤ (4 : ℝ) * D * |v 1| * |v 3| := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hB 2 (by norm_num)
  have hB5_5 : |b 1 * v 4| ≤ D * |v 4| := by
    norm_num [abs_mul, abs_pow]
    gcongr <;> exact hB 1 (by norm_num)
  have hBSum5 : |b 4 * (v 1) ^ 4 + (6 : ℝ) * b 3 * (v 1) ^ 2 * v 2 + (3 : ℝ) * b 2 * (v 2) ^ 2 + (4 : ℝ) * b 2 * v 1 * v 3 + b 1 * v 4| ≤ D * |v 1| ^ 4 + (6 : ℝ) * D * |v 1| ^ 2 * |v 2| + (3 : ℝ) * D * |v 2| ^ 2 + (4 : ℝ) * D * |v 1| * |v 3| + D * |v 4| := by
    calc
      _ ≤ |b 4 * (v 1) ^ 4| + |(6 : ℝ) * b 3 * (v 1) ^ 2 * v 2| + |(3 : ℝ) * b 2 * (v 2) ^ 2| + |(4 : ℝ) * b 2 * v 1 * v 3| + |b 1 * v 4| := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (le_rfl) le_rfl)) le_rfl)) le_rfl)) le_rfl)
      _ ≤ _ := add_le_add (add_le_add (add_le_add (add_le_add (hB5_1) hB5_2) hB5_3) hB5_4) hB5_5
  have hrel5 : a 0 * v 5 = (5 : ℝ) * (b 4 * (v 1) ^ 4 + (6 : ℝ) * b 3 * (v 1) ^ 2 * v 2 + (3 : ℝ) * b 2 * (v 2) ^ 2 + (4 : ℝ) * b 2 * v 1 * v 3 + b 1 * v 4) - (a 4 * (v 1) ^ 5 + (10 : ℝ) * a 3 * (v 1) ^ 3 * v 2 + (15 : ℝ) * a 2 * v 1 * (v 2) ^ 2 + (10 : ℝ) * a 2 * (v 1) ^ 2 * v 3 + (10 : ℝ) * a 1 * v 2 * v 3 + (5 : ℝ) * a 1 * v 1 * v 4) := by
    unfold rootJetEquation5 at hE5
    linear_combination hE5
  have h5 : |v 5| ≤ supplementDyadic 58 * rootJetPositiveMajorant5 |v 1| |v 2| |v 3| |v 4| := by
    apply (mul_le_mul_iff_right₀ hDen).mp
    apply (mul_le_mul_of_nonneg_right ha₀.le (abs_nonneg _)).trans
    rw [← abs_mul, hrel5, ← mul_assoc (supplementDyadic (-14)) (supplementDyadic 58), hmul]
    apply (abs_sub _ _).trans
    rw [abs_mul, show |(5 : ℝ)| = 5 by norm_num]
    calc
      _ ≤ (5 : ℝ) * (D * |v 1| ^ 4 + (6 : ℝ) * D * |v 1| ^ 2 * |v 2| + (3 : ℝ) * D * |v 2| ^ 2 + (4 : ℝ) * D * |v 1| * |v 3| + D * |v 4|) + (D * |v 1| ^ 5 + (10 : ℝ) * D * |v 1| ^ 3 * |v 2| + (15 : ℝ) * D * |v 1| * |v 2| ^ 2 + (10 : ℝ) * D * |v 1| ^ 2 * |v 3| + (10 : ℝ) * D * |v 2| * |v 3| + (5 : ℝ) * D * |v 1| * |v 4|) :=
        add_le_add (mul_le_mul_of_nonneg_left hBSum5 (by norm_num)) hASum5
      _ = D * rootJetPositiveMajorant5 |v 1| |v 2| |v 3| |v 4| := by unfold rootJetPositiveMajorant5; ring
  exact prescribedRootJetArithmetic _ _ _ _ _ (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
    (abs_nonneg _) hv₁ h2 h3 h4 h5

theorem prescribedRootHigherDerivativeBounds : PrescribedRootHigherDerivativeBounds := by
  intro q hq i x hx
  let a (k : ℕ) := rootXDerivativeCoefficient k q (x q)
  let b (k : ℕ) := rootQDerivativeCoefficient k (x q)
  let v (k : ℕ) := rootJet x k q
  obtain ⟨hE2, hE3, hE4, hE5⟩ := prescribedRootHigherDerivativeEquations q hq i x hx
  have hbox : x q ∈ Set.Icc (-5 : ℝ) 5 := by
    rcases hx with rfl | rfl
    · have hh := (restartFourMinusRootBranch_spec hq i).1
      have hcond : (-5 : ℝ) ≤ restartFourMinusRootLower i ∧ restartFourMinusRootUpper i ≤ 5 := by
        fin_cases i <;> norm_num [restartFourMinusRootLower, restartFourMinusRootUpper]
      exact ⟨hcond.1.trans hh.1.le, hh.2.le.trans hcond.2⟩
    · have hh := (restartFourPlusRootBranch_spec hq i).1
      have hcond : (-5 : ℝ) ≤ restartFourPlusRootLower i ∧ restartFourPlusRootUpper i ≤ 5 := by
        fin_cases i <;> norm_num [restartFourPlusRootLower, restartFourPlusRootUpper]
      exact ⟨hcond.1.trans hh.1.le, hh.2.le.trans hcond.2⟩
  have hcoef := prescribedRootPolynomialDerivativeBounds q hq (x q) hbox
  have ha₀ : supplementDyadic (-14) < |a 0| := by
    have heq (f : ℝ[X]) (c : ℝ) (hf : f = restartFourR * (X - C q) + C c) :
        f.derivative.eval (x q) = a 0 := by
      rw [hf]
      simp [a, rootXDerivativeCoefficient, rootQDerivativeCoefficient, derivative_mul, derivative_sub]
    rcases hx with rfl | rfl
    · rw [← heq (restartFourFminus q) (-restartFourC)
        (by simp [restartFourFminus, restartFourR, restartFourQbar, restartFourQ, sub_eq_add_neg]; ring)]
      exact (prescribedRootDerivativeDenominator q hq i).1
    · rw [← heq (restartFourFplus q) restartFourC
        (by simp [restartFourFplus, restartFourR, restartFourQbar, restartFourQ]; ring)]
      exact (prescribedRootDerivativeDenominator q hq i).2
  have hv₁ : |v 1| ≤ supplementDyadic 58 := by
    rcases hx with rfl | rfl
    · simpa only [v, rootJet, Function.iterate_one] using (prescribedRootFirstDerivative q hq i).2.2.1.le
    · simpa only [v, rootJet, Function.iterate_one] using (prescribedRootFirstDerivative q hq i).2.2.2.le
  exact boundImplicitDerivatives a b v ha₀
    (fun k hk ↦ (hcoef.2 k hk).le)
    (fun k hk ↦ (hcoef.1 k (by omega)).trans (by norm_num [supplementDyadic]))
    hv₁ hE2 hE3 hE4 hE5

end ForsytheCG