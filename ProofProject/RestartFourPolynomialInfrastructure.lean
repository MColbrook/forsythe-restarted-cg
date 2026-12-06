module

public import ProofProject.Definitions

@[expose] public section


/-!
# Exact polynomial infrastructure for the restart-four certificate

This file contains only algebraic lemmas.  In particular, it does not choose
root collars or perform any interval computation.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators
open Polynomial

/-! ## Recovering a monic polynomial from a full list of distinct roots -/

/-- A monic polynomial of degree `n` is the product of its `n` displayed
distinct roots.  This is the algebraic step which turns independently
certified root collars into an exact factorization. -/
theorem monic_eq_finprod_X_sub_C_of_natDegree_eq
    {n : ℕ} (f : Polynomial ℝ) (r : Fin n → ℝ)
    (hf : f.Monic) (hdegree : f.natDegree = n)
    (hr : Function.Injective r) (hroot : ∀ i, f.eval (r i) = 0) :
    f = ∏ i : Fin n, (X - C (r i)) := by
  classical
  let S : Finset ℝ := Finset.univ.image r
  have hSroots : S.1 ≤ f.roots := by
    rw [Finset.val_le_iff_val_subset]
    intro x hx
    have hx' : x ∈ (Finset.univ.image r : Finset ℝ) := by
      simpa [S] using hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx'
    exact (Polynomial.mem_roots hf.ne_zero).2 (hroot i)
  have hSd : (∏ x ∈ S, (X - C x)) ∣ f := by
    exact (Multiset.prod_X_sub_C_dvd_iff_le_roots hf.ne_zero S.1).2 hSroots
  have hprod : (∏ i : Fin n, (X - C (r i))) = ∏ x ∈ S, (X - C x) := by
    change (∏ i : Fin n, (X - C (r i))) =
      ∏ x ∈ Finset.univ.image r, (X - C x)
    rw [Finset.prod_image]
    exact fun i _ j _ hij ↦ hr hij
  let g : Polynomial ℝ := ∏ i : Fin n, (X - C (r i))
  have hg : g.Monic := by
    dsimp [g]
    exact monic_prod_of_monic Finset.univ (fun i ↦ X - C (r i))
      (fun i _ ↦ monic_X_sub_C (r i))
  have hgdegree : g.natDegree = n := by
    simpa [g] using
      (Polynomial.natDegree_finsetProd_X_sub_C_eq_card
        (Finset.univ : Finset (Fin n)) r)
  have hgf : g ∣ f := by simpa [g, hprod] using hSd
  have hdegree_le : f.natDegree ≤ g.natDegree := by
    rw [hgdegree, hdegree]
  exact Polynomial.eq_of_monic_of_dvd_of_natDegree_le hg hf hgf hdegree_le

/-- Eight-root specialization in the exact shape used by the specified
restart-four predicate. -/
theorem isOrderedEightRootFactorization_of_monic_of_roots
    {f : Polynomial ℝ} {r : Fin 8 → ℝ}
    (hf : f.Monic) (hdegree : f.natDegree = 8)
    (hr : StrictMono r) (hroot : ∀ i, f.eval (r i) = 0) :
    IsOrderedEightRootFactorization f r := by
  refine ⟨hr, ?_⟩
  exact monic_eq_finprod_X_sub_C_of_natDegree_eq f r hf hdegree hr.injective hroot

/-- A finite product of `n` monic linear factors is monic of degree `n`. -/
theorem isMonicOfDegree_finprod_X_sub_C :
    ∀ (n : ℕ) (r : Fin n → ℝ),
      IsMonicOfDegree (∏ i : Fin n, (X - C (r i))) n := by
  intro n
  induction n with
  | zero =>
      intro r
      simp
  | succ n ih =>
      intro r
      rw [Fin.prod_univ_succ]
      simpa [Nat.add_comm] using
        (isMonicOfDegree_X_sub_one (r 0)).mul
          (ih (fun i ↦ r i.succ))

theorem restartFourP_isMonicOfDegree :
    IsMonicOfDegree restartFourP 4 := by
  exact isMonicOfDegree_finprod_X_sub_C 4 restartFourPRoot

theorem restartFourQ_isMonicOfDegree (q : ℝ) :
    IsMonicOfDegree (restartFourQ q) 4 := by
  unfold restartFourQ
  simpa using (isMonicOfDegree_X_sub_one q).mul
    (isMonicOfDegree_finprod_X_sub_C 3 restartFourQFixedRoot)

theorem restartFourFminus_isMonicOfDegree (q : ℝ) :
    IsMonicOfDegree (restartFourFminus q) 8 := by
  unfold restartFourFminus
  simpa using
    (restartFourP_isMonicOfDegree.mul (restartFourQ_isMonicOfDegree q)).sub
      (by simp)

theorem restartFourFplus_isMonicOfDegree (q : ℝ) :
    IsMonicOfDegree (restartFourFplus q) 8 := by
  unfold restartFourFplus
  simpa using
    (restartFourP_isMonicOfDegree.mul (restartFourQ_isMonicOfDegree q)).add_right
      (by simp)

/-! ## Exact Lagrange mass identities -/

/-- On `n+1` distinct nodes, the Lagrange sum of a monic polynomial of degree
`n` is exactly one. -/
theorem sum_eval_mul_nodalWeight_eq_one
    {n : ℕ} (lam : Fin (n + 1) → ℝ) (hlam : Function.Injective lam)
    {P : Polynomial ℝ} (hP : P.Monic) (hdegree : P.natDegree = n) :
    ∑ i : Fin (n + 1),
      P.eval (lam i) * Lagrange.nodalWeight Finset.univ lam i = 1 := by
  classical
  have hdeg : P.degree = (n : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hP.ne_zero, hdegree]
  have hcard : ((Finset.univ : Finset (Fin (n + 1))).card : WithBot ℕ) =
      P.degree + 1 := by
    rw [Finset.card_univ, Fintype.card_fin, hdeg]
    norm_num
  have h := Lagrange.leadingCoeff_eq_sum
    (s := (Finset.univ : Finset (Fin (n + 1))))
    (v := lam) hlam.injOn (P := P) hcard
  rw [hP.leadingCoeff] at h
  simpa [Lagrange.nodalWeight, div_eq_mul_inv, Finset.prod_inv_distrib] using h.symm

/-- Derivative-denominator form of the preceding Lagrange identity. -/
theorem sum_eval_div_nodal_derivative_eq_one
    {n : ℕ} (lam : Fin (n + 1) → ℝ) (hlam : Function.Injective lam)
    {P : Polynomial ℝ} (hP : P.Monic) (hdegree : P.natDegree = n) :
    ∑ i : Fin (n + 1),
      P.eval (lam i) /
        (Lagrange.nodal Finset.univ lam).derivative.eval (lam i) = 1 := by
  have h := sum_eval_mul_nodalWeight_eq_one lam hlam hP hdegree
  simpa [div_eq_mul_inv,
    Lagrange.nodalWeight_eq_eval_derivative_nodal (s := Finset.univ)] using h

/-! ## Reduction of two normal/rate equations to one scalar equation -/

/-- The determinant combination appearing in one tangent-rate row. -/
def twoCriticalRateDeterminant
    (normal : Fin 2 → ℝ) (rate : Fin 2 → Fin 2 → ℝ) (h : Fin 2) : ℝ :=
  rate h 0 * normal 1 - rate h 1 * normal 0

/-- Difference of the two determinant combinations. -/
def twoCriticalScalar
    (normal : Fin 2 → ℝ) (rate : Fin 2 → Fin 2 → ℝ) : ℝ :=
  twoCriticalRateDeterminant normal rate 0 -
    twoCriticalRateDeterminant normal rate 1

/-- The amplitudes forced by normal balance and the zeroth rate equation. -/
def twoCriticalCanonicalAmplitude
    (normal : Fin 2 → ℝ) (rate : Fin 2 → Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![2 * normal 1 / twoCriticalRateDeterminant normal rate 0,
    -2 * normal 0 / twoCriticalRateDeterminant normal rate 0]

/-- Abstract form of the restart-four normal-balance and two tangent-rate
equations. -/
def TwoCriticalEquations
    (normal : Fin 2 → ℝ) (rate : Fin 2 → Fin 2 → ℝ)
    (c : Fin 2 → ℝ) : Prop :=
  (∑ g : Fin 2, c g * normal g) = 0 ∧
    ∀ h : Fin 2, (∑ g : Fin 2, c g * rate h g) = 2

private theorem twoCriticalCanonicalAmplitude_normal_sum
    (normal : Fin 2 → ℝ) (rate : Fin 2 → Fin 2 → ℝ) :
    (∑ g : Fin 2,
      twoCriticalCanonicalAmplitude normal rate g * normal g) = 0 := by
  simp [twoCriticalCanonicalAmplitude, Fin.sum_univ_two]
  ring

private theorem twoCriticalCanonicalAmplitude_rate_sum
    (normal : Fin 2 → ℝ) (rate : Fin 2 → Fin 2 → ℝ) (h : Fin 2) :
    (∑ g : Fin 2,
      twoCriticalCanonicalAmplitude normal rate g * rate h g) =
      2 * twoCriticalRateDeterminant normal rate h /
        twoCriticalRateDeterminant normal rate 0 := by
  simp [twoCriticalCanonicalAmplitude, twoCriticalRateDeterminant,
    Fin.sum_univ_two]
  ring

/-- Under the nondegeneracy assumptions, the canonical amplitudes satisfy
all critical equations exactly when the single scalar equation vanishes. -/
theorem twoCriticalCanonicalAmplitude_equations_iff
    {normal : Fin 2 → ℝ} {rate : Fin 2 → Fin 2 → ℝ}
    (hdet : twoCriticalRateDeterminant normal rate 0 ≠ 0) :
    TwoCriticalEquations normal rate
        (twoCriticalCanonicalAmplitude normal rate) ↔
      twoCriticalScalar normal rate = 0 := by
  rw [TwoCriticalEquations]
  constructor
  · rintro ⟨-, hrates⟩
    have h1 := hrates 1
    rw [twoCriticalCanonicalAmplitude_rate_sum] at h1
    have hdet' :
        normal 1 * rate 0 0 - normal 0 * rate 0 1 ≠ 0 := by
      unfold twoCriticalRateDeterminant at hdet
      convert hdet using 1 <;> ring
    unfold twoCriticalRateDeterminant at h1
    field_simp [hdet'] at h1
    unfold twoCriticalScalar twoCriticalRateDeterminant
    linarith
  · intro hscalar
    constructor
    · exact twoCriticalCanonicalAmplitude_normal_sum normal rate
    · intro h
      fin_cases h
      · rw [twoCriticalCanonicalAmplitude_rate_sum]
        change 2 * twoCriticalRateDeterminant normal rate 0 /
            twoCriticalRateDeterminant normal rate 0 = 2
        field_simp [hdet]
      · rw [twoCriticalCanonicalAmplitude_rate_sum]
        change 2 * twoCriticalRateDeterminant normal rate 1 /
            twoCriticalRateDeterminant normal rate 0 = 2
        unfold twoCriticalScalar at hscalar
        field_simp [hdet]
        linarith

/-- Normal balance and just the zeroth rate equation already force the
amplitudes to be the canonical ones.  Positivity is not needed. -/
theorem twoCriticalEquations_amplitude_unique
    {normal : Fin 2 → ℝ} {rate : Fin 2 → Fin 2 → ℝ}
    {c : Fin 2 → ℝ}
    (hnormal1 : normal 1 ≠ 0)
    (hdet : twoCriticalRateDeterminant normal rate 0 ≠ 0)
    (hc : TwoCriticalEquations normal rate c) :
    c = twoCriticalCanonicalAmplitude normal rate := by
  have hn := hc.1
  have hr := hc.2 0
  simp only [Fin.sum_univ_two] at hn hr
  have hc0 : c 0 * twoCriticalRateDeterminant normal rate 0 =
      2 * normal 1 := by
    unfold twoCriticalRateDeterminant
    linear_combination normal 1 * hr - rate 0 1 * hn
  have hc1 : c 1 * twoCriticalRateDeterminant normal rate 0 =
      -(2 * normal 0) := by
    unfold twoCriticalRateDeterminant
    linear_combination rate 0 0 * hn - normal 0 * hr
  apply _root_.funext
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · change c 0 = 2 * normal 1 /
      twoCriticalRateDeterminant normal rate 0
    exact (eq_div_iff hdet).2 hc0
  · change c 1 = (-2) * normal 0 /
      twoCriticalRateDeterminant normal rate 0
    simpa only [neg_mul] using (eq_div_iff hdet).2 hc1

/-- The sign conditions used by the restart-four construction make both
canonical amplitudes strictly positive. -/
theorem twoCriticalCanonicalAmplitude_pos
    {normal : Fin 2 → ℝ} {rate : Fin 2 → Fin 2 → ℝ}
    (hnormal0 : normal 0 < 0) (hnormal1 : 0 < normal 1)
    (hdet : 0 < twoCriticalRateDeterminant normal rate 0) :
    ∀ g, 0 < twoCriticalCanonicalAmplitude normal rate g := by
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · change 0 < 2 * normal 1 /
      twoCriticalRateDeterminant normal rate 0
    positivity
  · change 0 < (-2) * normal 0 /
      twoCriticalRateDeterminant normal rate 0
    exact div_pos (mul_pos_of_neg_of_neg (by norm_num) hnormal0) hdet

/-! ## Restart-four wrappers -/

def restartFourCriticalScalar
    (d : RestartFourAlgebraicData) (q a : ℝ) : ℝ :=
  twoCriticalScalar
    (restartFourNormalCoeff d q a)
    (restartFourTangentRate d q a)

def restartFourCanonicalAmplitude
    (d : RestartFourAlgebraicData) (q a : ℝ) : Fin 2 → ℝ :=
  twoCriticalCanonicalAmplitude
    (restartFourNormalCoeff d q a)
    (restartFourTangentRate d q a)

theorem restartFourCriticalEquations_iff_twoCriticalEquations
    (d : RestartFourAlgebraicData) (q a : ℝ) (c : Fin 2 → ℝ) :
    RestartFourCriticalEquations d q a c ↔
      TwoCriticalEquations
        (restartFourNormalCoeff d q a)
        (restartFourTangentRate d q a) c :=
  Iff.rfl

theorem restartFourCanonicalAmplitude_critical_iff
    {d : RestartFourAlgebraicData} {q a : ℝ}
    (hdet : twoCriticalRateDeterminant
      (restartFourNormalCoeff d q a) (restartFourTangentRate d q a) 0 ≠ 0) :
    RestartFourCriticalEquations d q a (restartFourCanonicalAmplitude d q a) ↔
      restartFourCriticalScalar d q a = 0 := by
  exact twoCriticalCanonicalAmplitude_equations_iff hdet

theorem restartFourCriticalEquations_amplitude_unique
    {d : RestartFourAlgebraicData} {q a : ℝ} {c : Fin 2 → ℝ}
    (hnormal1 : restartFourNormalCoeff d q a 1 ≠ 0)
    (hdet : twoCriticalRateDeterminant
      (restartFourNormalCoeff d q a) (restartFourTangentRate d q a) 0 ≠ 0)
    (hc : RestartFourCriticalEquations d q a c) :
    c = restartFourCanonicalAmplitude d q a :=
  twoCriticalEquations_amplitude_unique hnormal1 hdet hc

end

end ProofProject
