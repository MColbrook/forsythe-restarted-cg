module

public import ProofProject.GeneralMonic
public import ProofProject.SquaredWeightCounterexampleRealization

@[expose] public section


/-!
# Canonical squared-weight orbits at arbitrary restart length

This module isolates the algebra common to every negative construction.  Once
an everywhere-positive orbit of the canonical degree-`s` squared-weight map
has been constructed, the normalized residual polynomials, Galerkin
identities, positive energies, and diagonal-CG realization are automatic.
-/

namespace ProofProject

noncomputable section

open Polynomial Filter
open scoped BigOperators Topology

/-- The monic polynomial represented by its `r` lower coefficients. -/
def generalMonicPolynomial (r : ℕ) (c : Fin r → ℝ) : Polynomial ℝ :=
  X ^ r + ∑ j : Fin r, C (c j) * X ^ (j : ℕ)

@[simp] theorem generalMonicPolynomial_eval
    (r : ℕ) (c : Fin r → ℝ) (t : ℝ) :
    (generalMonicPolynomial r c).eval t = generalMonicEval r c t := by
  unfold generalMonicPolynomial generalMonicEval lowerPolynomialEval
  rw [eval_add, eval_pow, eval_X]
  rw [eval_finsetSum Finset.univ
    (fun j : Fin r ↦ C (c j) * X ^ (j : ℕ)) t]
  simp

theorem generalMonicPolynomial_natDegree_le
    (r : ℕ) (c : Fin r → ℝ) :
    (generalMonicPolynomial r c).natDegree ≤ r := by
  unfold generalMonicPolynomial
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · simp
  · apply natDegree_sum_le_of_forall_le
    intro j _hj
    exact (natDegree_C_mul_X_pow_le (c j) (j : ℕ)).trans
      (Nat.le_of_lt j.isLt)

/-- The canonical monic orthogonal polynomial for the finite weight `w`. -/
def canonicalMonicPolynomial {ι : Type*} [Fintype ι]
    (r : ℕ) (lam w : ι → ℝ) : Polynomial ℝ :=
  generalMonicPolynomial r (generalMonicCoefficients r lam w)

/-- Its normalization with value one at the origin. -/
def canonicalResidualPolynomial {ι : Type*} [Fintype ι]
    (r : ℕ) (lam w : ι → ℝ) : Polynomial ℝ :=
  C ((canonicalMonicPolynomial r lam w).eval 0)⁻¹ *
    canonicalMonicPolynomial r lam w

@[simp] theorem canonicalMonicPolynomial_eval
    {ι : Type*} [Fintype ι]
    (r : ℕ) (lam w : ι → ℝ) (t : ℝ) :
    (canonicalMonicPolynomial r lam w).eval t =
      generalMonicEval r (generalMonicCoefficients r lam w) t := by
  simp [canonicalMonicPolynomial]

theorem canonicalResidualPolynomial_eval
    {ι : Type*} [Fintype ι]
    (r : ℕ) (lam w : ι → ℝ) (t : ℝ) :
    (canonicalResidualPolynomial r lam w).eval t =
      ((canonicalMonicPolynomial r lam w).eval 0)⁻¹ *
        generalMonicEval r (generalMonicCoefficients r lam w) t := by
  simp [canonicalResidualPolynomial]

theorem canonicalResidualPolynomial_eval_zero
    {ι : Type*} [Fintype ι]
    {r : ℕ} {lam w : ι → ℝ}
    (hzero : (canonicalMonicPolynomial r lam w).eval 0 ≠ 0) :
    (canonicalResidualPolynomial r lam w).eval 0 = 1 := by
  rw [canonicalResidualPolynomial_eval]
  simp only [canonicalMonicPolynomial_eval]
  exact inv_mul_cancel₀ (by
    simpa only [canonicalMonicPolynomial_eval] using hzero)

theorem canonicalResidualPolynomial_natDegree_le
    {ι : Type*} [Fintype ι]
    (r : ℕ) (lam w : ι → ℝ) :
    (canonicalResidualPolynomial r lam w).natDegree ≤ r := by
  unfold canonicalResidualPolynomial
  calc
    (C ((canonicalMonicPolynomial r lam w).eval 0)⁻¹ *
        canonicalMonicPolynomial r lam w).natDegree ≤
        (C ((canonicalMonicPolynomial r lam w).eval 0)⁻¹).natDegree +
          (canonicalMonicPolynomial r lam w).natDegree := natDegree_mul_le
    _ ≤ 0 + r := Nat.add_le_add (by rw [natDegree_C]) (by
      simpa [canonicalMonicPolynomial] using
        generalMonicPolynomial_natDegree_le r
          (generalMonicCoefficients r lam w))
    _ = r := Nat.zero_add r

/-- Squared norm of the normalized canonical residual polynomial. -/
def canonicalResidualEnergy {ι : Type*} [Fintype ι]
    (r : ℕ) (lam w : ι → ℝ) : ℝ :=
  ∑ i, w i * (canonicalResidualPolynomial r lam w).eval (lam i) ^ 2

/-- One canonical restarted-CG update on squared spectral weights. -/
def generalSquaredWeightMap {ι : Type*} [Fintype ι]
    (r : ℕ) (lam w : ι → ℝ) : ι → ℝ := fun i ↦
  w i * (canonicalResidualPolynomial r lam w).eval (lam i) ^ 2 /
    canonicalResidualEnergy r lam w

theorem canonicalResidualPolynomial_orthogonal
    {ι : Type*} [Fintype ι]
    {r : ℕ} {lam w : ι → ℝ}
    (hdet : (finiteMomentGram r lam w).det ≠ 0) (j : Fin r) :
    ∑ i, w i * (canonicalResidualPolynomial r lam w).eval (lam i) *
        lam i ^ (j : ℕ) = 0 := by
  rw [show (∑ i, w i * (canonicalResidualPolynomial r lam w).eval (lam i) *
      lam i ^ (j : ℕ)) =
      ((canonicalMonicPolynomial r lam w).eval 0)⁻¹ *
        ∑ i, w i * generalMonicEval r
          (generalMonicCoefficients r lam w) (lam i) *
            lam i ^ (j : ℕ) by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _hi
    rw [canonicalResidualPolynomial_eval]
    ring]
  rw [generalMonicCoefficients_orthogonal r lam w hdet j, mul_zero]

theorem canonicalResidualEnergy_pos
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ℕ} {lam w : ι → ℝ}
    (hw : ∀ i, 0 < w i)
    (heval : ∀ i, (canonicalResidualPolynomial r lam w).eval (lam i) ≠ 0) :
    0 < canonicalResidualEnergy r lam w := by
  unfold canonicalResidualEnergy
  classical
  let i : ι := Classical.choice inferInstance
  apply Finset.sum_pos'
  · intro j _hj
    exact mul_nonneg (hw j).le (sq_nonneg _)
  · exact ⟨i, Finset.mem_univ _, mul_pos (hw i)
      (sq_pos_of_ne_zero (heval i))⟩

theorem generalSquaredWeightMap_nonneg
    {ι : Type*} [Fintype ι]
    {r : ℕ} {lam w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (henergy : 0 ≤ canonicalResidualEnergy r lam w)
    (i : ι) :
    0 ≤ generalSquaredWeightMap r lam w i := by
  exact div_nonneg (mul_nonneg (hw i) (sq_nonneg _)) henergy

theorem generalSquaredWeightMap_pos
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {r : ℕ} {lam w : ι → ℝ}
    (hw : ∀ i, 0 < w i)
    (heval : ∀ i, (canonicalResidualPolynomial r lam w).eval (lam i) ≠ 0)
    (i : ι) :
    0 < generalSquaredWeightMap r lam w i := by
  unfold generalSquaredWeightMap
  exact div_pos (mul_pos (hw i) (sq_pos_of_ne_zero (heval i)))
    (canonicalResidualEnergy_pos hw heval)

theorem generalSquaredWeightMap_sum
    {ι : Type*} [Fintype ι]
    {r : ℕ} {lam w : ι → ℝ}
    (henergy : canonicalResidualEnergy r lam w ≠ 0) :
    ∑ i, generalSquaredWeightMap r lam w i = 1 := by
  unfold generalSquaredWeightMap canonicalResidualEnergy
  rw [← Finset.sum_div]
  exact div_self henergy

/-- Interleave the two phases of an orbit. -/
def interleaveSequences {X : Type*} (even odd : ℕ → X) (n : ℕ) : X :=
  if n % 2 = 0 then even (n / 2) else odd (n / 2)

@[simp] theorem interleaveSequences_even {X : Type*}
    (even odd : ℕ → X) (k : ℕ) :
    interleaveSequences even odd (2 * k) = even k := by
  simp [interleaveSequences]

@[simp] theorem interleaveSequences_odd {X : Type*}
    (even odd : ℕ → X) (k : ℕ) :
    interleaveSequences even odd (2 * k + 1) = odd k := by
  unfold interleaveSequences
  rw [if_neg (by omega)]
  congr 1
  omega

/-- Minimal dynamic input needed after all analytic construction is complete.
The orbit remains in the positive simplex, follows the canonical
squared-weight map, and has a nonconvergent even subsequence. -/
structure PositiveCanonicalSquaredWeightOrbit (s : ℕ) where
  lam : Fin (s + 4) → ℝ
  weight : ℕ → Fin (s + 4) → ℝ
  spectrum_pos : ∀ i, 0 < lam i
  spectrum_injective : Function.Injective lam
  weight_pos : ∀ k i, 0 < weight k i
  weight_sum : ∀ k, ∑ i, weight k i = 1
  monic_zero_ne : ∀ k,
    (canonicalMonicPolynomial s lam (weight k)).eval 0 ≠ 0
  factor_ne : ∀ k i,
    (canonicalResidualPolynomial s lam (weight k)).eval (lam i) ≠ 0
  weight_step : ∀ k,
    weight (k + 1) = generalSquaredWeightMap s lam (weight k)
  even_weight_nonconvergent :
    ¬ ∃ wStar : Fin (s + 4) → ℝ,
      Tendsto (fun k ↦ weight (2 * k)) atTop (nhds wStar)

/-- The form naturally produced by a shadowing argument: only the even
two-block orbit is specified, while the intermediate phase is one canonical
weight update. -/
structure PositiveCanonicalSquaredWeightReturnOrbit (s : ℕ) where
  lam : Fin (s + 4) → ℝ
  evenWeight : ℕ → Fin (s + 4) → ℝ
  spectrum_pos : ∀ i, 0 < lam i
  spectrum_injective : Function.Injective lam
  even_weight_pos : ∀ k i, 0 < evenWeight k i
  even_weight_sum : ∀ k, ∑ i, evenWeight k i = 1
  even_monic_zero_ne : ∀ k,
    (canonicalMonicPolynomial s lam (evenWeight k)).eval 0 ≠ 0
  even_factor_ne : ∀ k i,
    (canonicalResidualPolynomial s lam (evenWeight k)).eval (lam i) ≠ 0
  odd_monic_zero_ne : ∀ k,
    (canonicalMonicPolynomial s lam
      (generalSquaredWeightMap s lam (evenWeight k))).eval 0 ≠ 0
  odd_factor_ne : ∀ k i,
    (canonicalResidualPolynomial s lam
      (generalSquaredWeightMap s lam (evenWeight k))).eval (lam i) ≠ 0
  return_step : ∀ k,
    evenWeight (k + 1) =
      generalSquaredWeightMap s lam
        (generalSquaredWeightMap s lam (evenWeight k))
  even_weight_nonconvergent :
    ¬ ∃ wStar : Fin (s + 4) → ℝ,
      Tendsto evenWeight atTop (nhds wStar)

/-- Insert the canonical odd phase into a positive exact two-block orbit. -/
def PositiveCanonicalSquaredWeightReturnOrbit.toOrbit
    {s : ℕ} (data : PositiveCanonicalSquaredWeightReturnOrbit s) :
    PositiveCanonicalSquaredWeightOrbit s where
  lam := data.lam
  weight := interleaveSequences data.evenWeight
    (fun k ↦ generalSquaredWeightMap s data.lam (data.evenWeight k))
  spectrum_pos := data.spectrum_pos
  spectrum_injective := data.spectrum_injective
  weight_pos := by
    intro n i
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · simp only [interleaveSequences_even]
      exact data.even_weight_pos k i
    · simp only [interleaveSequences_odd]
      exact generalSquaredWeightMap_pos
        (data.even_weight_pos k) (data.even_factor_ne k) i
  weight_sum := by
    intro n
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · simpa only [interleaveSequences_even] using data.even_weight_sum k
    · simp only [interleaveSequences_odd]
      exact generalSquaredWeightMap_sum
        (canonicalResidualEnergy_pos
          (data.even_weight_pos k) (data.even_factor_ne k)).ne'
  monic_zero_ne := by
    intro n
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · simpa only [interleaveSequences_even] using data.even_monic_zero_ne k
    · simpa only [interleaveSequences_odd] using data.odd_monic_zero_ne k
  factor_ne := by
    intro n i
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · simpa only [interleaveSequences_even] using data.even_factor_ne k i
    · simpa only [interleaveSequences_odd] using data.odd_factor_ne k i
  weight_step := by
    intro n
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · rw [show 2 * k + 1 = 2 * k + 1 by rfl,
        interleaveSequences_odd, interleaveSequences_even]
    · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
        interleaveSequences_even, interleaveSequences_odd]
      exact data.return_step k
  even_weight_nonconvergent := by
    simpa only [interleaveSequences_even] using
      data.even_weight_nonconvergent

theorem PositiveCanonicalSquaredWeightOrbit.momentGram_det_ne_zero
    {s : ℕ} (data : PositiveCanonicalSquaredWeightOrbit s) (k : ℕ) :
    (finiteMomentGram s data.lam (data.weight k)).det ≠ 0 := by
  let node : Fin s → Fin (s + 4) := Fin.castAdd 4
  apply finiteMomentGram_det_ne_zero_of_positive_subsystem
    data.lam (data.weight k) node
  · exact data.spectrum_injective.comp (Fin.castAdd_injective s 4)
  · exact fun i ↦ (data.weight_pos k i).le
  · exact fun j ↦ data.weight_pos k (node j)

/-- The canonical positive weight orbit supplies exactly the data
consumed by the diagonal reconstruction. -/
def PositiveCanonicalSquaredWeightOrbit.toCounterexampleData
    {s : ℕ} (data : PositiveCanonicalSquaredWeightOrbit s) :
    SquaredWeightPolynomialCounterexampleData s where
  lam := data.lam
  weight := data.weight
  polynomial := fun k ↦
    canonicalResidualPolynomial s data.lam (data.weight k)
  spectrum_pos := data.spectrum_pos
  weight_nonneg := fun k i ↦ (data.weight_pos k i).le
  weight_sum := data.weight_sum
  polynomial_zero := fun k ↦
    canonicalResidualPolynomial_eval_zero (data.monic_zero_ne k)
  polynomial_degree := fun k ↦
    canonicalResidualPolynomial_natDegree_le s data.lam (data.weight k)
  energy_pos := fun k ↦
    canonicalResidualEnergy_pos (data.weight_pos k) (data.factor_ne k)
  weight_step := by
    intro k i
    rw [data.weight_step k]
    rfl
  galerkin := by
    intro k j
    exact canonicalResidualPolynomial_orthogonal
      (data.momentGram_det_ne_zero k) j
  even_weight_nonconvergent := data.even_weight_nonconvergent

theorem PositiveCanonicalSquaredWeightOrbit.hasDiagonalForsytheCounterexample
    {s : ℕ} (data : PositiveCanonicalSquaredWeightOrbit s) :
    HasDiagonalForsytheCounterexample s :=
  data.toCounterexampleData.hasDiagonalForsytheCounterexample

/-- Two cofinal subsequences with different limits in one coordinate rule out
convergence of the entire finite weight vector. -/
theorem not_exists_tendsto_pi_of_two_coordinate_subsequence_limits
    {n : ℕ} {weight : ℕ → Fin n → ℝ} {i : Fin n}
    {phi psi : ℕ → ℕ} {a b : ℝ}
    (hphi : Tendsto phi atTop atTop)
    (hpsi : Tendsto psi atTop atTop)
    (ha : Tendsto (fun k ↦ weight (phi k) i) atTop (nhds a))
    (hb : Tendsto (fun k ↦ weight (psi k) i) atTop (nhds b))
    (hab : a ≠ b) :
    ¬ ∃ wStar : Fin n → ℝ, Tendsto weight atTop (nhds wStar) := by
  rintro ⟨wStar, hw⟩
  have hai : a = wStar i :=
    tendsto_nhds_unique ha ((tendsto_pi_nhds.1 (hw.comp hphi)) i)
  have hbi : b = wStar i :=
    tendsto_nhds_unique hb ((tendsto_pi_nhds.1 (hw.comp hpsi)) i)
  exact hab (hai.trans hbi.symm)

end

end ProofProject
