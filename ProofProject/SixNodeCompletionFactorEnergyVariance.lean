module

public import ProofProject.SixNodeCompletionExceptionalTailEnergy

@[expose] public section


/-!
# Exact factor-quotient variance for a six-node block

The phase-energy increment in the exceptional omitted-mass expansion is
exactly the weighted square of the first factor quotient.  This is the
two-coordinate form needed before making any endpoint estimate.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

namespace SixNodeCanonicalThreeStepData

/-- Exact variance identity for the first factor quotient of one canonical
six-node block. -/
theorem factorQuotient_sq_sum_eq_phaseOne_mul_energyIncrement
    {lam w : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (data : SixNodeCanonicalThreeStepData lam w) :
    ∑ i : Fin 6, w i *
        (((sixNodeNodalPolynomial lam * data.normal0) /ₘ
          data.phase0.secondKind).eval (lam i)) ^ 2 =
      data.phase1.energy * (data.phase1.energy - data.phase0.energy) := by
  let product : Fin 6 → ℝ := fun i ↦
    data.phase0.cubic.eval (lam i) * data.phase1.cubic.eval (lam i)
  have hsum : ∑ i : Fin 6, w i = 1 := by
    simpa [sixNodeCanonicalWeightOrbit] using data.weight_sum (0 : Fin 4)
  have hmean : ∑ i : Fin 6, w i * product i = data.phase0.energy := by
    have hc0 (i : Fin 6) :
        threeStepWeightEval lam w (lam i) =
          data.phase0.cubic.eval (lam i) := by
      rw [← sixNodeCanonicalCubic_eval,
        data.phase0_canonical.cubic_eq]
      rfl
    have hc1 (i : Fin 6) :
        threeStepWeightEval lam (threeStepWeightMap lam w) (lam i) =
          data.phase1.cubic.eval (lam i) := by
      rw [← sixNodeCanonicalCubic_eval,
        data.phase1_canonical.cubic_eq]
      rfl
    calc
      ∑ i : Fin 6, w i * product i =
          ∑ i : Fin 6, w i *
            threeStepWeightEval lam w (lam i) *
              threeStepWeightEval lam (threeStepWeightMap lam w) (lam i) := by
            apply Finset.sum_congr rfl
            intro i _
            rw [hc0, hc1]
            simp only [product]
            ring
      _ = threeStepWeightEnergy lam w :=
        sixNode_weightProduct_mean hord.injective
          (fun i ↦ by
            simpa [sixNodeCanonicalWeightOrbit] using
              data.weight_positive (0 : Fin 4) i)
      _ = data.phase0.energy := data.phase0_canonical.energy_eq.symm
  have hsecond : ∑ i : Fin 6, w i * (product i) ^ 2 =
      data.phase0.energy * data.phase1.energy := by
    have hc0 (i : Fin 6) :
        threeStepWeightEval lam w (lam i) =
          data.phase0.cubic.eval (lam i) := by
      rw [← sixNodeCanonicalCubic_eval,
        data.phase0_canonical.cubic_eq]
      rfl
    have hc1 (i : Fin 6) :
        threeStepWeightEval lam (threeStepWeightMap lam w) (lam i) =
          data.phase1.cubic.eval (lam i) := by
      rw [← sixNodeCanonicalCubic_eval,
        data.phase1_canonical.cubic_eq]
      rfl
    have hE0 : threeStepWeightEnergy lam w = data.phase0.energy := by
      simpa [sixNodeCanonicalWeightOrbit] using
        data.phase0_canonical.energy_eq.symm
    have hE1 :
        threeStepWeightEnergy lam (threeStepWeightMap lam w) =
          data.phase1.energy := by
      simpa [sixNodeCanonicalWeightOrbit] using
        data.phase1_canonical.energy_eq.symm
    have hH : threeStepWeightEnergy lam w ≠ 0 := by
      rw [hE0]
      exact (data.phaseZero_energy_pos hord).ne'
    have hraw := sixNode_weightProduct_secondMoment
      (lam := lam) (w := w) hH
    rw [hE0, hE1] at hraw
    simpa only [product, hc0, hc1] using hraw
  have hvariance :
      ∑ i : Fin 6, w i * (product i - data.phase1.energy) ^ 2 =
        data.phase1.energy *
          (data.phase1.energy - data.phase0.energy) := by
    rw [weighted_centered_sq_sum, hsecond, hmean, hsum]
    ring
  calc
    ∑ i : Fin 6, w i *
          (((sixNodeNodalPolynomial lam * data.normal0) /ₘ
            data.phase0.secondKind).eval (lam i)) ^ 2 =
        ∑ i : Fin 6, w i *
          (product i - data.phase1.energy) ^ 2 := by
            apply Finset.sum_congr rfl
            intro i _
            have hquot :=
              data.chain.1.cubicProduct_eval_node_eq_energy_add_divByMonic i
            dsimp only [product]
            rw [hquot]
            ring
    _ = data.phase1.energy *
        (data.phase1.energy - data.phase0.energy) := hvariance

end SixNodeCanonicalThreeStepData

/-! ## Reduced scalar estimate

After the variance identity, it suffices to bound the two coefficient
columns of the quotient. The following lemma derives the phase-energy
estimate from these column bounds. -/

/-- If the quotient coordinates split as `A_i a - B_i q`, and their two
weighted column norms are controlled by `d` and a fixed constant, then the
phase-energy increment has precisely the weighted size.
The extra factor `v` is kept throughout, so the `q²` term is `v q²` even
when the exceptional endpoint weight tends to zero. -/
theorem weighted_phaseEnergyIncrement_le_of_linear_coordinates
    {w A B Q : Fin 6 → ℝ}
    {v d a q H₀ H₁ hmin KA KB : ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (hv : 0 ≤ v) (hvOne : v ≤ 1)
    (hd : 0 ≤ d)
    (hhmin : 0 < hmin) (hH₁ : hmin ≤ H₁)
    (hKA : 0 ≤ KA) (hKB : 0 ≤ KB)
    (hlinear : ∀ i, Q i = A i * a - B i * q)
    (hA : ∑ i : Fin 6, w i * (A i) ^ 2 ≤ KA * d)
    (hB : ∑ i : Fin 6, w i * (B i) ^ 2 ≤ KB)
    (hvariance : ∑ i : Fin 6, w i * (Q i) ^ 2 =
      H₁ * (H₁ - H₀)) :
    v * |H₁ - H₀| ≤
      (2 * (KA + KB) / hmin) * (d * a ^ 2 + v * q ^ 2) := by
  let S := ∑ i : Fin 6, w i * (Q i) ^ 2
  have hS : 0 ≤ S := by
    dsimp only [S]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)
  have hH₁pos : 0 < H₁ := hhmin.trans_le hH₁
  have hdelta : 0 ≤ H₁ - H₀ := by
    have hprod : 0 ≤ H₁ * (H₁ - H₀) := by
      rw [← hvariance]
      exact hS
    exact nonneg_of_mul_nonneg_left (by simpa [mul_comm] using hprod) hH₁pos
  have hpoint (i : Fin 6) :
      w i * (Q i) ^ 2 ≤
        2 * (w i * (A i) ^ 2) * a ^ 2 +
          2 * (w i * (B i) ^ 2) * q ^ 2 := by
    rw [hlinear i]
    have hsquare : (A i * a - B i * q) ^ 2 ≤
        2 * ((A i * a) ^ 2 + (B i * q) ^ 2) := by
      nlinarith [sq_nonneg (A i * a + B i * q)]
    calc
      w i * (A i * a - B i * q) ^ 2 ≤
          w i * (2 * ((A i * a) ^ 2 + (B i * q) ^ 2)) :=
        mul_le_mul_of_nonneg_left hsquare (hw i)
      _ = 2 * (w i * (A i) ^ 2) * a ^ 2 +
          2 * (w i * (B i) ^ 2) * q ^ 2 := by ring
  have hsum : S ≤
      2 * (KA * d) * a ^ 2 + 2 * KB * q ^ 2 := by
    calc
      S ≤ ∑ i : Fin 6,
          (2 * (w i * (A i) ^ 2) * a ^ 2 +
            2 * (w i * (B i) ^ 2) * q ^ 2) := by
        dsimp only [S]
        exact Finset.sum_le_sum fun i _ ↦ hpoint i
      _ = 2 * (∑ i : Fin 6, w i * (A i) ^ 2) * a ^ 2 +
          2 * (∑ i : Fin 6, w i * (B i) ^ 2) * q ^ 2 := by
        rw [Finset.sum_add_distrib]
        simp_rw [show ∀ i : Fin 6,
            2 * (w i * A i ^ 2) * a ^ 2 =
              (2 * a ^ 2) * (w i * A i ^ 2) by intro i; ring]
        simp_rw [show ∀ i : Fin 6,
            2 * (w i * B i ^ 2) * q ^ 2 =
              (2 * q ^ 2) * (w i * B i ^ 2) by intro i; ring]
        rw [← Finset.mul_sum, ← Finset.mul_sum]
        ring
      _ ≤ 2 * (KA * d) * a ^ 2 + 2 * KB * q ^ 2 := by
        gcongr <;> positivity
  have hvS : v * S ≤
      2 * (KA + KB) * (d * a ^ 2 + v * q ^ 2) := by
    have hda : 0 ≤ d * a ^ 2 := mul_nonneg hd (sq_nonneg a)
    have hvq : 0 ≤ v * q ^ 2 := mul_nonneg hv (sq_nonneg q)
    calc
      v * S ≤ v * (2 * (KA * d) * a ^ 2 + 2 * KB * q ^ 2) :=
        mul_le_mul_of_nonneg_left hsum hv
      _ = 2 * KA * (v * (d * a ^ 2)) + 2 * KB * (v * q ^ 2) := by ring
      _ ≤ 2 * KA * (d * a ^ 2) + 2 * KB * (v * q ^ 2) := by
        have hvda : v * (d * a ^ 2) ≤ d * a ^ 2 := by
          nlinarith
        gcongr
      _ ≤ 2 * (KA + KB) * (d * a ^ 2 + v * q ^ 2) := by
        nlinarith [mul_nonneg hKA hda, mul_nonneg hKB hvq,
          mul_nonneg hKA hvq, mul_nonneg hKB hda]
  have hscaled : v * hmin * (H₁ - H₀) ≤
      2 * (KA + KB) * (d * a ^ 2 + v * q ^ 2) := by
    calc
      v * hmin * (H₁ - H₀) ≤
          v * H₁ * (H₁ - H₀) := by
        gcongr
      _ = v * S := by
        dsimp only [S]
        rw [hvariance]
        ring
      _ ≤ _ := hvS
  rw [abs_of_nonneg hdelta]
  calc
    v * (H₁ - H₀) =
        (v * hmin * (H₁ - H₀)) / hmin := by
      field_simp [hhmin.ne']
    _ ≤ (2 * (KA + KB) * (d * a ^ 2 + v * q ^ 2)) / hmin :=
      div_le_div_of_nonneg_right hscaled hhmin.le
    _ = (2 * (KA + KB) / hmin) *
        (d * a ^ 2 + v * q ^ 2) := by ring

/-- A finite-column reduction used for the phase-energy term at either
exceptional face.  The two endpoint weights vanish to first order, while
the other four column entries contain the full root-gap product.  This
abstract form keeps all polynomial bookkeeping out of the analytic
variance argument. -/
theorem weighted_column_sq_le_of_endpoint_gap_bounds
    {w A : Fin 6 → ℝ} {i₁ i₂ : Fin 6}
    {x y d L D R C₁ C₂ : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : d = x * y)
    (hxL : x ≤ L) (hyL : y ≤ L) (hdD : d ≤ D)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hw : ∀ i, 0 ≤ w i) (hwOne : ∀ i, w i ≤ 1)
    (hw₁ : w i₁ ≤ C₁ * x) (hw₂ : w i₂ ≤ C₂ * y)
    (hA₁ : |A i₁| ≤ R * y) (hA₂ : |A i₂| ≤ R * x)
    (hAother : ∀ i, i ≠ i₁ → i ≠ i₂ → |A i| ≤ R * d) :
    ∑ i, w i * (A i) ^ 2 ≤
      (6 * (R ^ 2 * (C₁ * L + C₂ * L + D))) * d := by
  subst d
  let K := R ^ 2 * (C₁ * L + C₂ * L + D)
  have hxy : 0 ≤ x * y := mul_nonneg hx hy
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity
  have hpoint (i : Fin 6) : w i * (A i) ^ 2 ≤ K * (x * y) := by
    by_cases hi₁ : i = i₁
    · subst i
      have hAsq : (A i₁) ^ 2 ≤ (R * y) ^ 2 := by
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg (A i₁))
          (mul_nonneg hR hy)).2 hA₁
      have hcoeff : C₁ * R ^ 2 * y ≤ K := by
        calc
          C₁ * R ^ 2 * y ≤ C₁ * R ^ 2 * L := by gcongr
          _ ≤ R ^ 2 * (C₁ * L + C₂ * L + D) := by
            have hrest : 0 ≤ C₂ * L + D := by positivity
            nlinarith [sq_nonneg R]
          _ = K := rfl
      calc
        w i₁ * (A i₁) ^ 2 ≤ w i₁ * (R * y) ^ 2 :=
          mul_le_mul_of_nonneg_left hAsq (hw i₁)
        _ ≤ (C₁ * x) * (R * y) ^ 2 :=
          mul_le_mul_of_nonneg_right hw₁ (sq_nonneg (R * y))
        _ = (C₁ * R ^ 2 * y) * (x * y) := by ring
        _ ≤ K * (x * y) :=
          mul_le_mul_of_nonneg_right hcoeff hxy
    · by_cases hi₂ : i = i₂
      · subst i
        have hAsq : (A i₂) ^ 2 ≤ (R * x) ^ 2 := by
          rw [← sq_abs]
          exact (sq_le_sq₀ (abs_nonneg (A i₂))
            (mul_nonneg hR hx)).2 hA₂
        have hcoeff : C₂ * R ^ 2 * x ≤ K := by
          calc
            C₂ * R ^ 2 * x ≤ C₂ * R ^ 2 * L := by gcongr
            _ ≤ R ^ 2 * (C₁ * L + C₂ * L + D) := by
              have hrest : 0 ≤ C₁ * L + D := by positivity
              nlinarith [sq_nonneg R]
            _ = K := rfl
        calc
          w i₂ * (A i₂) ^ 2 ≤ w i₂ * (R * x) ^ 2 :=
            mul_le_mul_of_nonneg_left hAsq (hw i₂)
          _ ≤ (C₂ * y) * (R * x) ^ 2 :=
            mul_le_mul_of_nonneg_right hw₂ (sq_nonneg (R * x))
          _ = (C₂ * R ^ 2 * x) * (x * y) := by ring
          _ ≤ K * (x * y) :=
            mul_le_mul_of_nonneg_right hcoeff hxy
      · have hAsq : (A i) ^ 2 ≤ (R * (x * y)) ^ 2 := by
          rw [← sq_abs]
          exact (sq_le_sq₀ (abs_nonneg (A i))
            (mul_nonneg hR hxy)).2 (hAother i hi₁ hi₂)
        have hcoeff : R ^ 2 * (x * y) ≤ K := by
          calc
            R ^ 2 * (x * y) ≤ R ^ 2 * D := by gcongr
            _ ≤ R ^ 2 * (C₁ * L + C₂ * L + D) := by
              have hrest : 0 ≤ C₁ * L + C₂ * L := by positivity
              nlinarith [sq_nonneg R]
            _ = K := rfl
        calc
          w i * (A i) ^ 2 ≤ w i * (R * (x * y)) ^ 2 :=
            mul_le_mul_of_nonneg_left hAsq (hw i)
          _ ≤ 1 * (R * (x * y)) ^ 2 :=
            mul_le_mul_of_nonneg_right (hwOne i)
              (sq_nonneg (R * (x * y)))
          _ = (R ^ 2 * (x * y)) * (x * y) := by ring
          _ ≤ K * (x * y) :=
            mul_le_mul_of_nonneg_right hcoeff hxy
  calc
    ∑ i, w i * (A i) ^ 2 ≤ ∑ _i : Fin 6, K * (x * y) :=
      Finset.sum_le_sum fun i _ ↦ hpoint i
    _ = (6 * K) * (x * y) := by
      norm_num
      ring
    _ = (6 * (R ^ 2 * (C₁ * L + C₂ * L + D))) * (x * y) := by
      rfl

end

end ProofProject
