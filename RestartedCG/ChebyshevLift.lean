module

public import RestartedCG.ChebyshevStatements

@[expose] public section


/-! # Equidistributed polynomial lifts of restarted residuals

Orthogonality and the signed residual identity hold for polynomial maps with fibres of equal
size. The fibre power sums enter through Newton’s identities.
-/

namespace RestartedCG

open scoped BigOperators Polynomial
open Polynomial Finset.HasAntidiagonal

section PolynomialLift

variable {ι : Type*} [Fintype ι]

/-- The lifted polynomial has the advertised degree and value at zero, and
satisfies every lifted monomial orthogonality relation. Here `moment j`
represents the average of the `j`th powers over each fibre. -/
theorem polynomialLift_moments (m d : ℕ) (p φ : ℝ[X])
    (nodes w : ι → ℝ) (x : ι → Fin d → ℝ) (moment : ℕ → ℝ[X])
    (hp : p.natDegree = m) (hφ : φ.natDegree = d)
    (hp0 : p.eval 0 = 1) (hφ0 : φ.eval 0 = 0)
    (hfibre : ∀ i a, φ.eval (x i a) = nodes i)
    (hmoment : ∀ j < m * d, ∀ i,
      (moment j).eval (nodes i) = (∑ a : Fin d, x i a ^ j) / d)
    (hdegree : ∀ j < m * d, (moment j).natDegree ≤ j / d)
    (horth : ∀ q : ℝ[X], q.natDegree < m →
      ∑ i, w i * p.eval (nodes i) * q.eval (nodes i) = 0) :
    (p.comp φ).natDegree = m * d ∧ (p.comp φ).eval 0 = 1 ∧
      ∀ j < m * d, ∑ ia : ι × Fin d,
        (w ia.1 / d) * (p.comp φ).eval (x ia.1 ia.2) * x ia.1 ia.2 ^ j = 0 := by
  refine ⟨by rw [natDegree_comp, hp, hφ], by rw [eval_comp, hφ0, hp0], ?_⟩
  intro j hj
  have hd : 0 < d := by
    by_contra! hd
    simp [Nat.eq_zero_of_le_zero hd] at hj
  have hmdeg : (moment j).natDegree < m :=
    (hdegree j hj).trans_lt ((Nat.div_lt_iff_lt_mul hd).2 hj)
  rw [Fintype.sum_prod_type]
  simp only [eval_comp, hfibre]
  calc
    (∑ i : ι, ∑ a : Fin d, (w i / d) * p.eval (nodes i) * x i a ^ j)
        = ∑ i : ι, w i * p.eval (nodes i) * (moment j).eval (nodes i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, hmoment j hj i]
      ring
    _ = 0 := horth (moment j) hmdeg



/-- The copying map preserves the squared Euclidean norm. -/
theorem duplicateCoordinates_normSq (d : ℕ) (hd : 0 < d) (v : ι → ℝ) :
    (∑ ia : ι × Fin d, duplicateCoordinates d v ia ^ 2) =
      ∑ i : ι, v i ^ 2 := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [duplicateCoordinates, div_pow, Real.sq_sqrt hdR.le, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- The copying map preserves Euclidean distances and is an isometry for
the Euclidean norm used in the paper. -/
theorem duplicateCoordinates_distance (d : ℕ) (hd : 0 < d) (u v : ι → ℝ) :
    Real.sqrt (∑ ia : ι × Fin d,
        (duplicateCoordinates d u ia - duplicateCoordinates d v ia) ^ 2) =
      Real.sqrt (∑ i : ι, (u i - v i) ^ 2) := by
  congr 1
  simpa only [duplicateCoordinates, sub_div] using
    (duplicateCoordinates_normSq d hd (fun i ↦ u i - v i))

omit [Fintype ι] in
/-- Orthogonal polynomial evaluation multiplies the signed residuals, and
evaluation of the composed polynomial commutes with the copying map.
This statement holds for every common normalisation denominator `c`. -/
theorem duplicateCoordinates_intertwines (d : ℕ) (p φ : ℝ[X])
    (nodes : ι → ℝ) (x : ι → Fin d → ℝ) (hfibre : ∀ i a, φ.eval (x i a) = nodes i)
    (v : ι → ℝ) (c : ℝ) :
    (fun ia : ι × Fin d ↦ (p.comp φ).eval (x ia.1 ia.2) *
      duplicateCoordinates d v ia / c) =
    duplicateCoordinates d (fun i ↦ p.eval (nodes i) * v i / c) := by
  funext ia
  simp only [duplicateCoordinates, eval_comp, hfibre]
  ring

end PolynomialLift


section ChebyshevFibres

open Set



private theorem negOnePow_cases (n : ℕ) : (-1 : ℝ) ^ n = 1 ∨ (-1 : ℝ) ^ n = -1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with h | h <;> simp [pow_succ, h]

private theorem negOnePow_mul_self (n : ℕ) : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
  rw [← mul_pow]
  norm_num

private theorem chebyshevMap_eval (d : ℕ) (x : ℝ) :
    (chebyshevMap d).eval x =
      16 * (1 - (-1 : ℝ) ^ d * (Chebyshev.T ℝ (d : ℤ)).eval (x - 1)) := by
  simp [chebyshevMap, eval_comp]

theorem chebyshevMap_eval_zero (d : ℕ) : (chebyshevMap d).eval 0 = 0 := by
  rw [chebyshevMap_eval, zero_sub, ← Real.cos_pi, Chebyshev.T_real_cos]
  push_cast
  rw [Real.cos_nat_mul_pi, Real.cos_pi, negOnePow_mul_self]
  ring

theorem chebyshevMap_natDegree (d : ℕ) (hd : 0 < d) :
    (chebyshevMap d).natDegree = d := by
  have hT : ((Chebyshev.T ℝ (d : ℤ)).comp (X - 1)).natDegree = d := by
    have hX : (X - 1 : ℝ[X]).natDegree = 1 := by
      simpa only [C_1] using (natDegree_X_sub_C (1 : ℝ))
    rw [natDegree_comp, Chebyshev.natDegree_T, hX]
    simp
  have hprod : (C ((-1 : ℝ) ^ d) *
      (Chebyshev.T ℝ (d : ℤ)).comp (X - 1)).natDegree = d := by
    rw [natDegree_C_mul (by positivity), hT]
  unfold chebyshevMap
  rw [natDegree_C_mul (by norm_num : (16 : ℝ) ≠ 0)]
  have hlt : (1 : ℝ[X]).natDegree < (C ((-1 : ℝ) ^ d) *
      (Chebyshev.T ℝ (d : ℤ)).comp (X - 1)).natDegree := by rw [hprod, natDegree_one]; exact hd
  rw [natDegree_sub_eq_right_of_natDegree_lt hlt, hprod]

private theorem exists_cos_in_open_pi_interval (k : ℕ) {z : ℝ}
    (hz : z ∈ Ioo (-1 : ℝ) 1) :
    ∃ t ∈ Ioo ((k : ℝ) * Real.pi) (((k : ℝ) + 1) * Real.pi), Real.cos t = z := by
  let a : ℝ := (k : ℝ) * Real.pi
  let b : ℝ := ((k : ℝ) + 1) * Real.pi
  have hab : a ≤ b := by dsimp [a, b]; nlinarith [Real.pi_pos]
  have hleft : Real.cos a = (-1 : ℝ) ^ k := Real.cos_nat_mul_pi k
  have hright : Real.cos b = -((-1 : ℝ) ^ k) := by
    simpa [b, Nat.cast_succ, pow_succ] using (Real.cos_nat_mul_pi (k + 1))
  rcases negOnePow_cases k with h | h
  · have hz' : z ∈ Ioo (Real.cos b) (Real.cos a) := by simpa [hleft, hright, h] using hz
    exact intermediate_value_Ioo' hab Real.continuous_cos.continuousOn hz'
  · have hz' : z ∈ Ioo (Real.cos a) (Real.cos b) := by simpa [hleft, hright, h] using hz
    exact intermediate_value_Ioo hab Real.continuous_cos.continuousOn hz'

/-- Each value in the spectral interval has `d` distinct preimages strictly between zero and two. -/
theorem chebyshevMap_fibre (d : ℕ) (hd : 0 < d) (y : ℝ)
    (hy : y ∈ Ioo (1 : ℝ) 10) :
    ∃ x : Fin d → ℝ, Function.Injective x ∧
      (∀ a, x a ∈ Ioo (0 : ℝ) 2) ∧ (∀ a, (chebyshevMap d).eval (x a) = y) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  let z : ℝ := (-1 : ℝ) ^ d * (1 - y / 16)
  have hz : z ∈ Ioo (-1 : ℝ) 1 := by
    rcases negOnePow_cases d with h | h
    all_goals
      rcases hy with ⟨hy₁, hy₂⟩
      simp only [z, h, Set.mem_Ioo]
      constructor <;> linarith
  have branches (k : Fin d) := exists_cos_in_open_pi_interval k.val hz
  choose t ht hcos using branches
  let x : Fin d → ℝ := fun k ↦ 1 + Real.cos (t k / d)
  have hangle (k : Fin d) : t k / (d : ℝ) ∈ Ioo 0 Real.pi := by
    have hk₀ : 0 ≤ (k.val : ℝ) := Nat.cast_nonneg _
    have hk₁ : (k.val : ℝ) + 1 ≤ (d : ℝ) := by
      exact_mod_cast (Nat.succ_le_of_lt k.isLt)
    constructor
    · exact div_pos (lt_of_le_of_lt (mul_nonneg hk₀ Real.pi_pos.le) (ht k).1) hdR
    · apply (div_lt_iff₀ hdR).2
      rw [mul_comm Real.pi]
      exact (ht k).2.trans_le (mul_le_mul_of_nonneg_right hk₁ Real.pi_pos.le)
  refine ⟨x, ?_, ?_, ?_⟩
  · have hmono : StrictAnti x := by
      intro j k hjk
      have hjk' : (j.val : ℝ) + 1 ≤ (k.val : ℝ) := by
        exact_mod_cast (Nat.succ_le_of_lt hjk)
      have htk : t j < t k := lt_of_lt_of_le (ht j).2 <|
        le_of_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hjk' Real.pi_pos.le) (ht k).1)
      exact add_lt_add_right (Real.strictAntiOn_cos ⟨(hangle j).1.le, (hangle j).2.le⟩
        ⟨(hangle k).1.le, (hangle k).2.le⟩ ((div_lt_div_iff_of_pos_right hdR).2 htk)) 1
    exact hmono.injective
  · intro k
    have h₀ := Real.strictAntiOn_cos ⟨(hangle k).1.le, (hangle k).2.le⟩
      (show Real.pi ∈ Icc 0 Real.pi from ⟨Real.pi_pos.le, le_rfl⟩) (hangle k).2
    have h₁ := Real.strictAntiOn_cos (show (0 : ℝ) ∈ Icc 0 Real.pi from
      ⟨le_rfl, Real.pi_pos.le⟩) ⟨(hangle k).1.le, (hangle k).2.le⟩ (hangle k).1
    rw [Real.cos_pi] at h₀
    rw [Real.cos_zero] at h₁
    exact ⟨by dsimp [x]; linarith, by dsimp [x]; linarith⟩
  · intro k
    rw [chebyshevMap_eval]
    have harg : x k - 1 = Real.cos (t k / d) := by dsimp [x]; ring
    rw [harg, Chebyshev.T_real_cos]
    push_cast
    rw [mul_div_cancel₀ _ hdR.ne', hcos k]
    dsimp [z]
    rw [← mul_assoc, negOnePow_mul_self]
    ring

end ChebyshevFibres


section NewtonSums

variable {ι : Type*}

/-- The polynomial degree bound for each Newton sum follows from the
corresponding bounds on the elementary symmetric functions of the fibres. -/
theorem polynomialFibre_powerSums (d : ℕ) (hd : 0 < d)
    (y : ι → ℝ) (x : ι → Fin d → ℝ) (elementary : ℕ → ℝ[X])
    (hdegree : ∀ k, (elementary k).natDegree ≤ k / d)
    (heval : ∀ k i, (elementary k).eval (y i) =
      MvPolynomial.eval (x i) (MvPolynomial.esymm (Fin d) ℝ k)) :
    ∀ j, ∃ moment : ℝ[X], moment.natDegree ≤ j / d ∧
      ∀ i, moment.eval (y i) = (∑ a : Fin d, x i a ^ j) / d := by
  classical
  have raw : ∀ j : ℕ, ∃ S : ℝ[X], S.natDegree ≤ j / d ∧
      ∀ i, S.eval (y i) = ∑ a : Fin d, x i a ^ j := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hj : j = 0
      · subst j
        exact ⟨C d, by simp, fun i ↦ by simp⟩
      · let previous : ℕ → ℝ[X] :=
          fun k ↦ if hk : k < j then (ih k hk).choose else 0
        have hprevious (k : ℕ) (hk : k < j) :
            (previous k).natDegree ≤ k / d ∧
              ∀ i, (previous k).eval (y i) = ∑ a : Fin d, x i a ^ k := by
          simpa [previous, hk] using (ih k hk).choose_spec
        let pairs := (antidiagonal j).filter (fun a ↦ a.1 ∈ Set.Ioo 0 j)
        let S : ℝ[X] := C ((-1 : ℝ) ^ (j + 1) * (j : ℝ)) * elementary j -
          ∑ a ∈ pairs, C ((-1 : ℝ) ^ a.1) * elementary a.1 * previous a.2
        have hpairs {a : ℕ × ℕ} (ha : a ∈ pairs) : a.1 + a.2 = j ∧ a.2 < j := by
          have hm := Finset.mem_filter.mp ha
          have he := mem_antidiagonal.mp hm.1
          exact ⟨he, by have := hm.2.1; omega⟩
        refine ⟨S, ?_, ?_⟩
        · apply (natDegree_sub_le _ _).trans
          apply max_le
          · exact (natDegree_C_mul_le _ _).trans (hdegree j)
          · apply natDegree_sum_le_of_forall_le
            intro a ha
            have h₁ := (natDegree_mul_le :
              (C ((-1 : ℝ) ^ a.1) * elementary a.1).natDegree ≤
                (C ((-1 : ℝ) ^ a.1)).natDegree + (elementary a.1).natDegree)
            have h₂ := (natDegree_mul_le :
              (C ((-1 : ℝ) ^ a.1) * elementary a.1 * previous a.2).natDegree ≤
                (C ((-1 : ℝ) ^ a.1) * elementary a.1).natDegree + (previous a.2).natDegree)
            have hd₁ : (C ((-1 : ℝ) ^ a.1) * elementary a.1).natDegree ≤ a.1 / d :=
              h₁.trans (by simpa using hdegree a.1)
            apply (h₂.trans (Nat.add_le_add hd₁ (hprevious a.2 (hpairs ha).2).1)).trans
            apply (Nat.le_div_iff_mul_le hd).2
            rw [Nat.add_mul, ← (hpairs ha).1]
            exact Nat.add_le_add (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
        · intro i
          have hpsum (k : ℕ) : MvPolynomial.eval (x i)
              (MvPolynomial.psum (Fin d) ℝ k) = ∑ a : Fin d, x i a ^ k := by
            simp [MvPolynomial.psum]
          have hNewton := congrArg (MvPolynomial.eval (x i))
            (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin d) ℝ j (Nat.pos_of_ne_zero hj))
          simp only [map_sub, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast] at hNewton
          rw [hpsum] at hNewton
          simp only [S, eval_sub, eval_mul, eval_C, heval, eval_finsetSum]
          rw [hNewton]
          congr 1
          apply Finset.sum_congr rfl
          intro a ha
          rw [(hprevious a.2 (hpairs ha).2).2, hpsum]
  intro j
  obtain ⟨S, hS, hSeval⟩ := raw j
  refine ⟨C ((d : ℝ)⁻¹) * S, (natDegree_mul_le).trans (by simpa using hS), ?_⟩
  intro i
  rw [eval_mul, eval_C, hSeval]
  ring

end NewtonSums


section FibreCoefficients

open Set

private theorem polynomial_fibre_esymm {d : ℕ}
    (x : Fin d → ℝ) (k : ℕ) (hk : k ≤ d) :
    (∏ a : Fin d, (X - C (x a))).coeff (d - k) =
      (-1 : ℝ) ^ k * MvPolynomial.eval x (MvPolynomial.esymm (Fin d) ℝ k) := by
  classical
  have hcard : d - k ≤ (Finset.univ : Finset (Fin d)).card := by simp
  have hvieta := Finset.prod_X_add_C_coeff (Finset.univ : Finset (Fin d))
    (fun a ↦ -x a) hcard
  simp only [Finset.card_univ, Fintype.card_fin, Nat.sub_sub_self hk,
    map_neg, ← sub_eq_add_neg] at hvieta
  rw [hvieta, MvPolynomial.esymm, MvPolynomial.eval_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t ht
  rw [MvPolynomial.eval_prod]
  simp only [MvPolynomial.eval_X]
  have hcardt := (Finset.mem_powersetCard.mp ht).2
  rw [← hcardt, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  simp

/-- When a monic polynomial depends on a parameter only through an affine constant term, its fibre
power sums satisfy a degree bound. The factorisation counts the preimages with multiplicity. -/
theorem affineConstantFibre_powerSums {ι : Type*} (d : ℕ) (hd : 0 < d)
    (y : ι → ℝ) (x : ι → Fin d → ℝ) (f : ℝ[X]) (c : ℝ)
    (hfactor : ∀ i, ∏ a : Fin d, (X - C (x i a)) = f - C (c * y i)) :
    ∀ j, ∃ moment : ℝ[X], moment.natDegree ≤ j / d ∧
      ∀ i, moment.eval (y i) = (∑ a : Fin d, x i a ^ j) / d := by
  classical
  let E : ℕ → ℝ[X] := fun k ↦
    if k < d then C ((-1 : ℝ) ^ k * f.coeff (d - k))
    else if k = d then C ((-1 : ℝ) ^ d) * (C (f.coeff 0) - C c * X)
    else 0
  apply polynomialFibre_powerSums d hd y x E
  · intro k
    by_cases h : k < d
    · rw [show E k = C ((-1 : ℝ) ^ k * f.coeff (d - k)) from if_pos h, natDegree_C]
      exact Nat.zero_le _
    · by_cases h' : k = d
      · subst k
        simp only [E, lt_self_iff_false, ite_false, ite_true, Nat.div_self hd]
        apply (natDegree_mul_le).trans
        rw [natDegree_C, zero_add]
        apply (natDegree_sub_le _ _).trans
        apply max_le
        · simp
        · exact (natDegree_mul_le).trans (by simp)
      · simp [E, h, h']
  · intro k i
    by_cases hk : k ≤ d
    · have h := polynomial_fibre_esymm (x i) k hk
      rw [hfactor] at h
      have hsign : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := negOnePow_mul_self k
      have hE : (E k).eval (y i) = (-1 : ℝ) ^ k *
          (f - C (c * y i)).coeff (d - k) := by
        rcases lt_or_eq_of_le hk with hlt | heq
        · have hne : d - k ≠ 0 := by omega
          simp [E, hlt, coeff_sub, coeff_C, hne]
        · subst k
          simp [E, coeff_sub]
      rw [hE, h, ← mul_assoc, hsign, one_mul]
    · have hgt : d < k := Nat.lt_of_not_ge hk
      have hset : (Finset.univ : Finset (Fin d)).powersetCard k = ∅ := by
        simpa using Finset.powersetCard_eq_empty.mpr (by simpa using hgt :
          (Finset.univ : Finset (Fin d)).card < k)
      simp [E, not_lt_of_ge hgt.le, (ne_of_gt hgt), MvPolynomial.esymm, hset]

end FibreCoefficients

section ChebyshevLift

open Set

/-- With the fibre roots supplied by the Chebyshev map, the monic equation
has an affine parameter in its constant term. -/
theorem chebyshevMap_fibreFactor (d : ℕ) (hd : 0 < d) (y : ℝ)
    (x : Fin d → ℝ) (hx : Function.Injective x)
    (hfibre : ∀ a, (chebyshevMap d).eval (x a) = y) :
    (∏ a : Fin d, (X - C (x a))) =
      C ((chebyshevMap d).leadingCoeff⁻¹) * chebyshevMap d -
        C (((chebyshevMap d).leadingCoeff)⁻¹ * y) := by
  classical
  let φ := chebyshevMap d
  let c := φ.leadingCoeff⁻¹
  let f := C c * φ - C (c * y)
  have hdeg : φ.natDegree = d := chebyshevMap_natDegree d hd
  have hφ : φ ≠ 0 := fun h ↦ (Nat.ne_of_lt hd) (by simpa [h] using hdeg)
  have hlc : φ.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hφ
  have hc : c ≠ 0 := inv_ne_zero hlc
  have hdeg' : f.natDegree = d := by
    dsimp only [f]
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_C_mul hc, hdeg]
    rw [natDegree_C, natDegree_C_mul hc, hdeg]
    exact hd
  have hm : f.Monic := by
    change (C c * φ - C (c * y)).leadingCoeff = 1
    rw [leadingCoeff_sub_of_degree_lt, leadingCoeff_mul, leadingCoeff_C]
    · exact inv_mul_cancel₀ hlc
    · apply degree_lt_degree
      rw [natDegree_C, natDegree_C_mul hc, hdeg]
      exact hd
  let S := (Finset.univ : Finset (Fin d)).map ⟨x, hx⟩
  have hcard : S.card = d := by simp [S]
  have hroots : f.roots = S.val := by
    apply roots_eq_of_natDegree_le_card_of_ne_zero _ (hdeg'.trans hcard.symm).le hm.ne_zero
    intro a ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp ha
    simp [f, φ, hfibre j]
  have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm (by
    rw [hroots, ← Finset.card_def, hcard, hdeg'])
  rw [hroots] at h
  change (∏ a ∈ S, (X - C a)) = f at h
  rw [Finset.prod_map] at h
  exact h

/-- The Chebyshev lift preserves every polynomial moment in the required
degree range. The lifted nodes all lie strictly between zero and two.
Fibrewise injections, together with distinct base nodes, give distinct
lifted nodes. -/
theorem chebyshevLift_moments {ι : Type*} [Fintype ι] (m d : ℕ) (hd : 0 < d)
    (p : ℝ[X]) (nodes w : ι → ℝ) (hnodes : Function.Injective nodes)
    (hinterval : ∀ i, nodes i ∈ Set.Ioo (1 : ℝ) 10)
    (hp : p.natDegree = m) (hp0 : p.eval 0 = 1)
    (horth : ∀ q : ℝ[X], q.natDegree < m →
      ∑ i, w i * p.eval (nodes i) * q.eval (nodes i) = 0) :
    ∃ x : ι → Fin d → ℝ,
      Function.Injective (fun ia : ι × Fin d ↦ x ia.1 ia.2) ∧
      (∀ i a, x i a ∈ Set.Ioo (0 : ℝ) 2) ∧
      (∀ i a, (chebyshevMap d).eval (x i a) = nodes i) ∧
      (p.comp (chebyshevMap d)).natDegree = m * d ∧
      (p.comp (chebyshevMap d)).eval 0 = 1 ∧
      (∀ j < m * d, ∑ ia : ι × Fin d,
        (w ia.1 / d) * (p.comp (chebyshevMap d)).eval (x ia.1 ia.2) * x ia.1 ia.2 ^ j = 0) := by
  classical
  choose x hinj hinterval' hfibre using fun i ↦ chebyshevMap_fibre d hd (nodes i) (hinterval i)
  have hfactor := fun i ↦ chebyshevMap_fibreFactor d hd (nodes i) (x i) (hinj i) (hfibre i)
  choose moment hdegree heval using affineConstantFibre_powerSums d hd nodes x
    (C ((chebyshevMap d).leadingCoeff⁻¹) * chebyshevMap d) ((chebyshevMap d).leadingCoeff)⁻¹ hfactor
  rcases polynomialLift_moments m d p (chebyshevMap d) nodes w x moment
    hp (chebyshevMap_natDegree d hd) hp0 (chebyshevMap_eval_zero d) hfibre
    (fun j _ ↦ heval j) (fun j _ ↦ hdegree j) horth with ⟨hm, hzero, horth'⟩
  refine ⟨x, ?_, hinterval', hfibre, hm, hzero, horth'⟩
  rintro ⟨i, a⟩ ⟨j, b⟩ hab
  have hij : i = j :=
    hnodes <| by
      simpa only [hfibre] using congrArg (fun t ↦ (chebyshevMap d).eval t) hab
  subst j
  exact Prod.ext rfl (hinj i hab)

end ChebyshevLift

/-- Polynomial composition transfers all monomial moments. -/
theorem polyMomentTransfer : polyMomentTransferStatement := @polynomialLift_moments

/-- Coordinate duplication preserves the Euclidean distance. -/
theorem duplicateDistance : duplicateDistanceStatement := @duplicateCoordinates_distance

/-- The signed multiplication step commutes with duplication. -/
theorem duplicateIntertwining : duplicateIntertwiningStatement := @duplicateCoordinates_intertwines

/-- The Chebyshev map sends zero to zero. -/
theorem chebyshevZero : chebyshevZeroStatement := @chebyshevMap_eval_zero

/-- For positive d the Chebyshev map has degree d. -/
theorem chebyshevDegree : chebyshevDegreeStatement := @chebyshevMap_natDegree

/-- Each spectral value strictly between one and ten has d distinct preimages in (0,2). -/
theorem chebyshevFibre : chebyshevFibreStatement := @chebyshevMap_fibre

/-- The Newton sums for an affine constant term have the stated degree bound. -/
theorem affineFibreMoments : affineFibreMomentsStatement := @affineConstantFibre_powerSums

/-- The Chebyshev lift has distinct positive nodes and the full lifted orthogonality relation. -/
theorem chebyshevLiftMoments : chebyshevLiftMomentsStatement := @chebyshevLift_moments

end RestartedCG
