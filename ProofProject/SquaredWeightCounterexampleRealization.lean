module

public import ProofProject.DiagonalCounterexampleRealization
public import ProofProject.TwoStepDynamics

@[expose] public section


/-!
# Counterexample reconstruction from a squared-weight orbit

The construction constructs the nonconvergent dynamics in probability-weight
coordinates.  This module performs the exact sign and scale reconstruction
once and for all.  Its hypotheses are precisely a positive-spectrum
polynomial weight update, the Galerkin moments, and nonconvergence of the even
weights; no CG iterate or signed residual sequence has to be supplied.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators

/-- The squared direction obtained by dividing by the squared Euclidean
length.  This rational form avoids square roots during the orbit induction. -/
def normalizedSquaredWeight {n : ℕ} (r : RealVector n) : RealVector n :=
  fun i ↦ r i ^ 2 / ∑ j : Fin n, r j ^ 2

/-- The unnormalised signed residual orbit generated from an initial positive
square root and a sequence of residual polynomials. -/
def polynomialResidualOrbit {n : ℕ} (lam w₀ : Fin n → ℝ)
    (p : ℕ → Polynomial ℝ) : ℕ → RealVector n
  | 0 => fun i ↦ Real.sqrt (w₀ i)
  | k + 1 => fun i ↦ (p k).eval (lam i) * polynomialResidualOrbit lam w₀ p k i

@[simp]
theorem polynomialResidualOrbit_zero {n : ℕ} (lam w₀ : Fin n → ℝ)
    (p : ℕ → Polynomial ℝ) (i : Fin n) :
    polynomialResidualOrbit lam w₀ p 0 i = Real.sqrt (w₀ i) := rfl

@[simp]
theorem polynomialResidualOrbit_succ {n : ℕ} (lam w₀ : Fin n → ℝ)
    (p : ℕ → Polynomial ℝ) (k : ℕ) (i : Fin n) :
    polynomialResidualOrbit lam w₀ p (k + 1) i =
      (p k).eval (lam i) * polynomialResidualOrbit lam w₀ p k i := rfl

/-- The recursive signed orbit has exactly the prescribed normalized squared
weights.  The only denominator required at each step is the positive block
energy displayed in the weight update. -/
theorem polynomialResidualOrbit_normalizedSquaredWeight
    {n : ℕ} (lam : Fin n → ℝ) (w : ℕ → Fin n → ℝ)
    (p : ℕ → Polynomial ℝ)
    (hwnonneg : ∀ k i, 0 ≤ w k i)
    (hwsum : ∀ k, ∑ i : Fin n, w k i = 1)
    (henergy : ∀ k, 0 < ∑ i : Fin n, w k i * (p k).eval (lam i) ^ 2)
    (hweightStep : ∀ k i,
      w (k + 1) i =
        w k i * (p k).eval (lam i) ^ 2 /
          ∑ j : Fin n, w k j * (p k).eval (lam j) ^ 2) :
    ∀ k,
      0 < ∑ i : Fin n, polynomialResidualOrbit lam (w 0) p k i ^ 2 ∧
      normalizedSquaredWeight (polynomialResidualOrbit lam (w 0) p k) = w k := by
  intro k
  induction k with
  | zero =>
      have hden :
          (∑ i : Fin n, polynomialResidualOrbit lam (w 0) p 0 i ^ 2) = 1 := by
        calc
          (∑ i : Fin n, polynomialResidualOrbit lam (w 0) p 0 i ^ 2) =
              ∑ i : Fin n, w 0 i := by
                apply Finset.sum_congr rfl
                intro i _
                simp only [polynomialResidualOrbit_zero]
                exact Real.sq_sqrt (hwnonneg 0 i)
          _ = 1 := hwsum 0
      constructor
      · rw [hden]
        norm_num
      · funext i
        change
          Real.sqrt (w 0 i) ^ 2 /
              (∑ j : Fin n, polynomialResidualOrbit lam (w 0) p 0 j ^ 2) =
            w 0 i
        rw [hden, div_one]
        exact Real.sq_sqrt (hwnonneg 0 i)
  | succ k ih =>
      let r := polynomialResidualOrbit lam (w 0) p k
      let D := ∑ i : Fin n, r i ^ 2
      let E := ∑ i : Fin n, w k i * (p k).eval (lam i) ^ 2
      have hDpos : 0 < D := by simpa [D, r] using ih.1
      have hEpos : 0 < E := by simpa [E] using henergy k
      have hrSq (i : Fin n) : r i ^ 2 = D * w k i := by
        have hi := congrFun ih.2 i
        change r i ^ 2 / D = w k i at hi
        have hi' := (div_eq_iff hDpos.ne').mp hi
        simpa only [mul_comm] using hi'
      have hden :
          (∑ i : Fin n,
            polynomialResidualOrbit lam (w 0) p (k + 1) i ^ 2) = D * E := by
        calc
          (∑ i : Fin n,
              polynomialResidualOrbit lam (w 0) p (k + 1) i ^ 2) =
              ∑ i : Fin n, D *
                (w k i * (p k).eval (lam i) ^ 2) := by
                apply Finset.sum_congr rfl
                intro i _
                simp only [polynomialResidualOrbit_succ, r]
                change ((p k).eval (lam i) * r i) ^ 2 =
                  D * (w k i * (p k).eval (lam i) ^ 2)
                rw [mul_pow, hrSq i]
                ring
          _ = D * E := by rw [Finset.mul_sum]
      constructor
      · rw [hden]
        exact mul_pos hDpos hEpos
      · funext i
        unfold normalizedSquaredWeight
        rw [hden]
        simp only [polynomialResidualOrbit_succ]
        rw [hweightStep]
        change
          ((p k).eval (lam i) * r i) ^ 2 / (D * E) =
            w k i * (p k).eval (lam i) ^ 2 / E
        rw [mul_pow, hrSq i]
        field_simp [hDpos.ne', hEpos.ne']

/-- Normalizing the signed residual orbit and then squaring its coordinates
recovers `normalizedSquaredWeight`. -/
theorem spectralWeight_normalized_eq_normalizedSquaredWeight
    {n : ℕ} (r : RealVector n)
    (hden : 0 < ∑ i : Fin n, r i ^ 2) :
    spectralWeight ((euclideanNorm r)⁻¹ • r) = normalizedSquaredWeight r := by
  have hr : r ≠ 0 := by
    intro hrzero
    subst r
    simpa using hden
  have hnorm : euclideanNorm r ≠ 0 :=
    (euclideanNorm_pos_iff r).2 hr |>.ne'
  have hnormsq : euclideanNorm r ^ 2 = ∑ i : Fin n, r i ^ 2 := by
    calc
      euclideanNorm r ^ 2 = dotProduct r r := euclideanNorm_sq r
      _ = ∑ i : Fin n, r i ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        ring
  funext i
  simp only [spectralWeight, Pi.smul_apply, smul_eq_mul, normalizedSquaredWeight]
  field_simp [hnorm]
  nlinarith

/-- Euclidean convergence of signed vectors forces convergence of their
coordinate squares. -/
theorem spectralWeight_tendsto_of_convergesInEuclideanNorm
    {n : ℕ} {y : ℕ → RealVector n} {yStar : RealVector n}
    (hy : ConvergesInEuclideanNorm y yStar) :
    Tendsto (fun k ↦ spectralWeight (y k)) atTop
      (nhds (spectralWeight yStar)) := by
  have hyLp := (convergesInEuclideanNorm_iff_tendsto y yStar).1 hy
  apply tendsto_pi_nhds.2
  intro i
  have hi : Tendsto
      (fun k ↦ (WithLp.toLp 2 (y k)) i) atTop
      (nhds ((WithLp.toLp 2 yStar) i)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).continuousAt.tendsto.comp hyLp
  simpa only [spectralWeight, PiLp.toLp_apply] using hi.pow 2

/-- A nonconvergent normalized squared-weight orbit satisfying the exact
degree-`s` polynomial update and moments produces the diagonal counterexample
required by the specified theorem. -/
theorem hasDiagonalForsytheCounterexample_of_squaredWeightPolynomialOrbit
    {s : ℕ} (lam : Fin (s + 4) → ℝ)
    (hlam : ∀ i, 0 < lam i)
    (w : ℕ → Fin (s + 4) → ℝ)
    (p : ℕ → Polynomial ℝ)
    (hwnonneg : ∀ k i, 0 ≤ w k i)
    (hwsum : ∀ k, ∑ i : Fin (s + 4), w k i = 1)
    (hp0 : ∀ k, (p k).eval 0 = 1)
    (hdeg : ∀ k, (p k).natDegree ≤ s)
    (henergy : ∀ k,
      0 < ∑ i : Fin (s + 4), w k i * (p k).eval (lam i) ^ 2)
    (hweightStep : ∀ k i,
      w (k + 1) i =
        w k i * (p k).eval (lam i) ^ 2 /
          ∑ j : Fin (s + 4), w k j * (p k).eval (lam j) ^ 2)
    (hmom : ∀ k (j : Fin s),
      ∑ i : Fin (s + 4),
        w k i * (p k).eval (lam i) * lam i ^ (j : ℕ) = 0)
    (hnonconvergent :
      ¬ ∃ wStar : Fin (s + 4) → ℝ,
        Tendsto (fun k ↦ w (2 * k)) atTop (nhds wStar)) :
    HasDiagonalForsytheCounterexample s := by
  let r := polynomialResidualOrbit lam (w 0) p
  have hrWeight := polynomialResidualOrbit_normalizedSquaredWeight
    lam w p hwnonneg hwsum henergy hweightStep
  have hrstep : ∀ k i, r (k + 1) i = (p k).eval (lam i) * r k i := by
    intro k i
    rfl
  have hractive : ∀ k, ∃ i, r k i ≠ 0 := by
    intro k
    by_contra hnone
    push_neg at hnone
    have hsumzero : (∑ i : Fin (s + 4), r k i ^ 2) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hnone i, zero_pow (by norm_num : 2 ≠ 0)]
    linarith [((hrWeight k).1)]
  have hrmom : ∀ k (j : Fin s),
      ∑ i : Fin (s + 4), r (k + 1) i * r k i * lam i ^ (j : ℕ) = 0 := by
    intro k j
    let D := ∑ i : Fin (s + 4), r k i ^ 2
    have hDpos : 0 < D := by simpa [D] using (hrWeight k).1
    have hrSq (i : Fin (s + 4)) : r k i ^ 2 = D * w k i := by
      have hi := congrFun (hrWeight k).2 i
      change r k i ^ 2 / D = w k i at hi
      have hi' := (div_eq_iff hDpos.ne').mp hi
      simpa only [mul_comm] using hi'
    calc
      (∑ i : Fin (s + 4), r (k + 1) i * r k i * lam i ^ (j : ℕ)) =
          D * (∑ i : Fin (s + 4),
            w k i * (p k).eval (lam i) * lam i ^ (j : ℕ)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [hrstep]
            calc
              (p k).eval (lam i) * r k i * r k i * lam i ^ (j : ℕ) =
                  (p k).eval (lam i) * (r k i ^ 2) * lam i ^ (j : ℕ) := by
                    ring
              _ = D * (w k i * (p k).eval (lam i) * lam i ^ (j : ℕ)) := by
                    rw [hrSq]
                    ring
      _ = 0 := by rw [hmom, mul_zero]
  have hrnonconvergent :
      ¬ ∃ y : RealVector (s + 4),
        ConvergesInEuclideanNorm
          (fun k ↦ (euclideanNorm (r (2 * k)))⁻¹ • r (2 * k)) y := by
    rintro ⟨y, hy⟩
    apply hnonconvergent
    refine ⟨spectralWeight y, ?_⟩
    have ht := spectralWeight_tendsto_of_convergesInEuclideanNorm hy
    convert ht using 1
    funext k
    rw [spectralWeight_normalized_eq_normalizedSquaredWeight
      (r (2 * k)) ((hrWeight (2 * k)).1), (hrWeight (2 * k)).2]
  exact hasDiagonalForsytheCounterexample_of_polynomial_residual_orbit
    lam hlam 0 r p hp0 hdeg hrstep hrmom hractive hrnonconvergent

/-- The single object which the quartic construction has
to produce. Everything below this interface is now handled by the checked
reconstruction theorem above. -/
structure SquaredWeightPolynomialCounterexampleData (s : ℕ) where
  lam : Fin (s + 4) → ℝ
  weight : ℕ → Fin (s + 4) → ℝ
  polynomial : ℕ → Polynomial ℝ
  spectrum_pos : ∀ i, 0 < lam i
  weight_nonneg : ∀ k i, 0 ≤ weight k i
  weight_sum : ∀ k, ∑ i : Fin (s + 4), weight k i = 1
  polynomial_zero : ∀ k, (polynomial k).eval 0 = 1
  polynomial_degree : ∀ k, (polynomial k).natDegree ≤ s
  energy_pos : ∀ k,
    0 < ∑ i : Fin (s + 4),
      weight k i * (polynomial k).eval (lam i) ^ 2
  weight_step : ∀ k i,
    weight (k + 1) i =
      weight k i * (polynomial k).eval (lam i) ^ 2 /
        ∑ j : Fin (s + 4),
          weight k j * (polynomial k).eval (lam j) ^ 2
  galerkin : ∀ k (j : Fin s),
    ∑ i : Fin (s + 4),
      weight k i * (polynomial k).eval (lam i) * lam i ^ (j : ℕ) = 0
  even_weight_nonconvergent :
    ¬ ∃ wStar : Fin (s + 4) → ℝ,
      Tendsto (fun k ↦ weight (2 * k)) atTop (nhds wStar)

/-- Reconstruction consumer in structure form. -/
theorem SquaredWeightPolynomialCounterexampleData.hasDiagonalForsytheCounterexample
    {s : ℕ} (data : SquaredWeightPolynomialCounterexampleData s) :
    HasDiagonalForsytheCounterexample s := by
  exact hasDiagonalForsytheCounterexample_of_squaredWeightPolynomialOrbit
    data.lam data.spectrum_pos data.weight data.polynomial
      data.weight_nonneg data.weight_sum data.polynomial_zero
      data.polynomial_degree data.energy_pos data.weight_step data.galerkin
      data.even_weight_nonconvergent

/-- Uniform analytic construction target for the whole negative branch. -/
def HasSquaredWeightPolynomialCounterexampleData (s : ℕ) : Prop :=
  Nonempty (SquaredWeightPolynomialCounterexampleData s)

theorem hasDiagonalForsytheCounterexample_of_squaredWeightData
    {s : ℕ} (h : HasSquaredWeightPolynomialCounterexampleData s) :
    HasDiagonalForsytheCounterexample s := by
  obtain ⟨data⟩ := h
  exact data.hasDiagonalForsytheCounterexample

end

end ProofProject
