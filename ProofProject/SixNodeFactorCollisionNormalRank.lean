module

public import ProofProject.SixNodeLinearizedReturn
public import ProofProject.FiniteChristoffelDarboux
public import Mathlib.Algebra.Polynomial.RingDivision
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section


/-!
# The sharp cubic-factor collision normal rank

For a monic cubic pair `P,Q`, a current cubic variation `p` is tangent to
the factorisation locus precisely when

`Q * p + P * q = C eta`

for some outgoing cubic variation `q` and scalar variation `eta`. Reducing
`Q*p` modulo `P` and discarding its constant coefficient therefore gives
the two-dimensional factorisation-normal obstruction.

This file classifies that obstruction at common-factor collisions. If
`P = G*A` and `Q = G*B`, with `A,B` coprime and `G` of positive degree `d`,
then its kernel consists exactly of the variations `p=A*r`, `deg r<d`.
Consequently its rank is `3-d`: rank two at a simple common root, rank one
on the degree-two-gcd locus, and rank zero when the whole cubic is common.
The coprime case is separately rank two.

This is only the sharp finite-dimensional factor algebra. Transport to
the actual signed-endpoint raw normals is kept separate, as is the identification of the reduced-colon transverse derivative.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 2000000

/-- Monic-cubic coefficient variations. -/
abbrev SixNodeCubicCoefficientVariation := Polynomial.degreeLT ℝ 3

/-- The two nonconstant coefficients of the remainder of `Q*p` modulo
`P`.  They are the intrinsic linear obstruction to solving
`Q*p + P*q = C eta`. -/
def sixNodeCubicFactorizationNormalMap
    (P Q : Polynomial ℝ) :
    SixNodeCubicCoefficientVariation →ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := fun j ↦ ((Q * p.1) %ₘ P).coeff (j + 1)
  map_add' p q := by
    funext j
    simp only [Submodule.coe_add, mul_add, Polynomial.add_modByMonic,
      coeff_add, Pi.add_apply]
  map_smul' c p := by
    funext j
    change ((Q * (c • p.1)) %ₘ P).coeff (j + 1) =
      (c • ((Q * p.1) %ₘ P)).coeff (j + 1)
    rw [mul_smul_comm, Polynomial.smul_modByMonic]

/-- A polynomial of degree below three whose two nonconstant
coefficients vanish is constant. -/
theorem polynomial_eq_C_of_degree_lt_three_of_coeff_one_two_eq_zero
    {R : Polynomial ℝ} (hR : R.degree < 3)
    (h1 : R.coeff 1 = 0) (h2 : R.coeff 2 = 0) :
    R = Polynomial.C (R.coeff 0) := by
  have hnat : R.natDegree ≤ 2 := by
    by_cases hzero : R = 0
    · simp [hzero]
    have hlt : R.natDegree < 3 :=
      (Polynomial.natDegree_lt_iff_degree_lt hzero).2 hR
    omega
  rw [polynomial_eq_coeff_two_one_zero_of_natDegree_le_two hnat,
    h1, h2]
  simp

/-- Degree-below-three packaging from the corresponding natural-degree
bound. -/
theorem mem_degreeLT_three_of_natDegree_le_two
    {R : Polynomial ℝ} (hR : R.natDegree ≤ 2) :
    R ∈ Polynomial.degreeLT ℝ 3 := by
  rw [Polynomial.mem_degreeLT]
  by_cases hzero : R = 0
  · rw [hzero, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  exact (Polynomial.natDegree_lt_iff_degree_lt hzero).1 (by omega)

/-- Kernel membership for the normal obstruction is exactly the scalar
linearised factor equation. -/
theorem mem_ker_sixNodeCubicFactorizationNormalMap_iff
    {P Q : Polynomial ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (p : SixNodeCubicCoefficientVariation) :
    p ∈ LinearMap.ker (sixNodeCubicFactorizationNormalMap P Q) ↔
      ∃ q : SixNodeCubicCoefficientVariation, ∃ eta : ℝ,
        Q * p.1 + P * q.1 = Polynomial.C eta := by
  constructor
  · intro hp
    have hnormal : sixNodeCubicFactorizationNormalMap P Q p = 0 :=
      LinearMap.mem_ker.mp hp
    have h1 : ((Q * p.1) %ₘ P).coeff 1 = 0 := by
      have := congrFun hnormal 0
      simpa [sixNodeCubicFactorizationNormalMap] using this
    have h2 : ((Q * p.1) %ₘ P).coeff 2 = 0 := by
      have := congrFun hnormal 1
      simpa [sixNodeCubicFactorizationNormalMap] using this
    have hrem : (Q * p.1) %ₘ P =
        Polynomial.C (((Q * p.1) %ₘ P).coeff 0) :=
      polynomial_eq_C_of_degree_lt_three_of_coeff_one_two_eq_zero
        (by
          have h := Polynomial.degree_modByMonic_lt (Q * p.1) hP.monic
          rw [Polynomial.degree_eq_natDegree hP.monic.ne_zero,
            hP.natDegree_eq] at h
          exact h)
        h1 h2
    let qpoly : Polynomial ℝ := -((Q * p.1) /ₘ P)
    have hpdeg : p.1.natDegree ≤ 2 := by
      by_cases hpzero : p.1 = 0
      · simp [hpzero]
      have hp' : p.1.natDegree < 3 :=
        (Polynomial.natDegree_lt_iff_degree_lt hpzero).2
          (Polynomial.mem_degreeLT.mp p.2)
      omega
    have hQpdeg : (Q * p.1).natDegree ≤ 5 := by
      calc
        (Q * p.1).natDegree ≤ Q.natDegree + p.1.natDegree :=
          Polynomial.natDegree_mul_le
        _ ≤ Q.natDegree + 2 := Nat.add_le_add_left hpdeg _
        _ ≤ 5 := by
          have hQdeg : Q.natDegree ≤ 3 := hQ.natDegree_eq.le
          omega
    have hqdeg : qpoly.natDegree ≤ 2 := by
      dsimp only [qpoly]
      rw [Polynomial.natDegree_neg,
        Polynomial.natDegree_divByMonic _ hP.monic, hP.natDegree_eq]
      omega
    let q : SixNodeCubicCoefficientVariation :=
      ⟨qpoly, mem_degreeLT_three_of_natDegree_le_two hqdeg⟩
    refine ⟨q, ((Q * p.1) %ₘ P).coeff 0, ?_⟩
    have hdivision := Polynomial.modByMonic_add_div (Q * p.1) P
    dsimp only [q, qpoly]
    rw [hrem] at hdivision
    calc
      Q * p.1 + P * (-((Q * p.1) /ₘ P)) =
          Q * p.1 - P * ((Q * p.1) /ₘ P) := by ring
      _ = Polynomial.C (((Q * p.1) %ₘ P).coeff 0) :=
        sub_eq_iff_eq_add.mpr hdivision.symm
  · rintro ⟨q, eta, hsplit⟩
    apply LinearMap.mem_ker.mpr
    have hremMod : (Q * p.1) %ₘ P =
        (Polynomial.C eta) %ₘ P := by
      apply Polynomial.modByMonic_eq_of_dvd_sub hP.monic
      refine ⟨-q.1, ?_⟩
      linear_combination hsplit
    have hconstantDegree : (Polynomial.C eta).degree < P.degree := by
      rw [Polynomial.degree_eq_natDegree hP.monic.ne_zero, hP.natDegree_eq]
      exact (Polynomial.degree_C_le).trans_lt (by norm_num)
    have hrem : (Q * p.1) %ₘ P = Polynomial.C eta := by
      rw [hremMod, (Polynomial.modByMonic_eq_self_iff hP.monic).2
        hconstantDegree]
    funext j
    fin_cases j <;>
      simp [sixNodeCubicFactorizationNormalMap, hrem]

/-- Multiplication by a degree-`3-d` cofactor, from degree-below-`d`
polynomials to cubic variations. -/
def sixNodeCommonFactorKernelParam
    (A : Polynomial ℝ) (d : ℕ)
    (hdpos : 0 < d)
    (hd : d ≤ 3)
    (hA : Polynomial.IsMonicOfDegree A (3 - d)) :
    Polynomial.degreeLT ℝ d →ₗ[ℝ] SixNodeCubicCoefficientVariation where
  toFun r := ⟨A * r.1, by
    have hrnat : r.1.natDegree < d := by
      by_cases hrzero : r.1 = 0
      · simpa [hrzero] using hdpos
      exact (Polynomial.natDegree_lt_iff_degree_lt hrzero).2
        (Polynomial.mem_degreeLT.mp r.2)
    apply mem_degreeLT_three_of_natDegree_le_two
    calc
      (A * r.1).natDegree ≤ A.natDegree + r.1.natDegree :=
        Polynomial.natDegree_mul_le
      _ = (3 - d) + r.1.natDegree := by rw [hA.natDegree_eq]
      _ ≤ 2 := by omega⟩
  map_add' r s := by
    apply Subtype.ext
    simp only [Submodule.coe_add]
    ring
  map_smul' c r := by
    apply Subtype.ext
    change A * (c • r.1) = c • (A * r.1)
    rw [mul_smul_comm]

/-- Multiplication by a nonzero cofactor is injective. -/
theorem sixNodeCommonFactorKernelParam_injective
    {A : Polynomial ℝ} {d : ℕ} {hdpos : 0 < d} {hd : d ≤ 3}
    (hA : Polynomial.IsMonicOfDegree A (3 - d)) :
    Function.Injective (sixNodeCommonFactorKernelParam A d hdpos hd hA) := by
  intro r s hrs
  apply Subtype.ext
  have hmul : A * r.1 = A * s.1 := congrArg Subtype.val hrs
  exact mul_left_cancel₀ hA.monic.ne_zero hmul

/-- At a positive-degree common factor, the kernel of the normal
obstruction is exactly multiplication by the complementary cofactor. -/
theorem range_sixNodeCommonFactorKernelParam_eq_ker_normalMap
    {P Q G A B : Polynomial ℝ} {d : ℕ}
    (hdpos : 0 < d) (hd : d ≤ 3)
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hG : Polynomial.IsMonicOfDegree G d)
    (hA : Polynomial.IsMonicOfDegree A (3 - d))
    (hB : Polynomial.IsMonicOfDegree B (3 - d))
    (hPA : P = G * A) (hQB : Q = G * B)
    (hcoprime : IsCoprime A B) :
    LinearMap.range (sixNodeCommonFactorKernelParam A d hdpos hd hA) =
      LinearMap.ker (sixNodeCubicFactorizationNormalMap P Q) := by
  have hQ : Polynomial.IsMonicOfDegree Q 3 := by
    rw [hQB]
    convert hG.mul hB using 1 <;> omega
  ext p
  constructor
  · rintro ⟨r, rfl⟩
    rw [mem_ker_sixNodeCubicFactorizationNormalMap_iff hP hQ]
    have hrnat : r.1.natDegree < d := by
      by_cases hrzero : r.1 = 0
      · simpa [hrzero] using hdpos
      exact (Polynomial.natDegree_lt_iff_degree_lt hrzero).2
        (Polynomial.mem_degreeLT.mp r.2)
    have hqnat : (-B * r.1).natDegree ≤ 2 := by
      calc
        (-B * r.1).natDegree ≤ (-B).natDegree + r.1.natDegree :=
          Polynomial.natDegree_mul_le
        _ = (3 - d) + r.1.natDegree := by
          rw [Polynomial.natDegree_neg, hB.natDegree_eq]
        _ ≤ 2 := by omega
    let q : SixNodeCubicCoefficientVariation :=
      ⟨-B * r.1, mem_degreeLT_three_of_natDegree_le_two hqnat⟩
    refine ⟨q, 0, ?_⟩
    change Q * (A * r.1) + P * (-B * r.1) = Polynomial.C 0
    rw [hPA, hQB]
    simp only [Polynomial.C_0]
    ring
  · intro hp
    rw [mem_ker_sixNodeCubicFactorizationNormalMap_iff hP hQ] at hp
    obtain ⟨q, eta, hsplit⟩ := hp
    have hGdvd : G ∣ Polynomial.C eta := by
      refine ⟨B * p.1 + A * q.1, ?_⟩
      rw [hPA, hQB] at hsplit
      calc
        Polynomial.C eta = G * B * p.1 + G * A * q.1 := hsplit.symm
        _ = G * (B * p.1 + A * q.1) := by ring
    have hCeta : Polynomial.C eta = 0 := by
      apply Polynomial.eq_zero_of_dvd_of_natDegree_lt hGdvd
      rw [hG.natDegree_eq]
      exact (Polynomial.natDegree_C eta).trans_lt hdpos
    have heta : eta = 0 := by
      have hcoeff := congrArg (fun R : Polynomial ℝ ↦ R.coeff 0) hCeta
      simpa using hcoeff
    have hsplitZero : B * p.1 + A * q.1 = 0 := by
      have hfactored : G * (B * p.1 + A * q.1) = 0 := by
        calc
          G * (B * p.1 + A * q.1) =
              G * B * p.1 + G * A * q.1 := by ring
          _ = Polynomial.C eta := by simpa [hPA, hQB] using hsplit
          _ = 0 := by rw [heta]; simp
      exact (mul_eq_zero.mp hfactored).resolve_left hG.monic.ne_zero
    have hAdvd : A ∣ p.1 := by
      apply hcoprime.dvd_of_dvd_mul_left
      refine ⟨-q.1, ?_⟩
      linear_combination hsplitZero
    obtain ⟨r, hr⟩ := hAdvd
    have hrdeg : r.degree < d := by
      by_cases hrzero : r = 0
      · simp [hrzero, hdpos]
      have hAne : A ≠ 0 := hA.monic.ne_zero
      have hpne : p.1 ≠ 0 := by
        rw [hr]
        exact mul_ne_zero hAne hrzero
      have hpdeg : p.1.natDegree < 3 :=
        (Polynomial.natDegree_lt_iff_degree_lt hpne).2
          (Polynomial.mem_degreeLT.mp p.2)
      have hprodDegree : p.1.natDegree = A.natDegree + r.natDegree := by
        rw [hr, Polynomial.natDegree_mul hAne hrzero]
      have hrnat : r.natDegree < d := by
        rw [hA.natDegree_eq] at hprodDegree
        omega
      exact (Polynomial.natDegree_lt_iff_degree_lt hrzero).1 hrnat
    let r' : Polynomial.degreeLT ℝ d :=
      ⟨r, by simpa [Polynomial.mem_degreeLT] using hrdeg⟩
    refine ⟨r', ?_⟩
    apply Subtype.ext
    simpa [sixNodeCommonFactorKernelParam, r'] using hr.symm

/-- The normal rank at a positive-degree common factor of degree `d` is
exactly `3-d`. -/
theorem finrank_range_sixNodeCubicFactorizationNormalMap_of_commonFactor
    {P Q G A B : Polynomial ℝ} {d : ℕ}
    (hdpos : 0 < d) (hd : d ≤ 3)
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hG : Polynomial.IsMonicOfDegree G d)
    (hA : Polynomial.IsMonicOfDegree A (3 - d))
    (hB : Polynomial.IsMonicOfDegree B (3 - d))
    (hPA : P = G * A) (hQB : Q = G * B)
    (hcoprime : IsCoprime A B) :
    Module.finrank ℝ
        (LinearMap.range (sixNodeCubicFactorizationNormalMap P Q)) =
      3 - d := by
  let M := sixNodeCommonFactorKernelParam A d hdpos hd hA
  let N := sixNodeCubicFactorizationNormalMap P Q
  have hM : Function.Injective M :=
    sixNodeCommonFactorKernelParam_injective hA
  have hrange : LinearMap.range M = LinearMap.ker N :=
    range_sixNodeCommonFactorKernelParam_eq_ker_normalMap
      hdpos hd hP hG hA hB hPA hQB hcoprime
  have hkerFinrank : Module.finrank ℝ (LinearMap.ker N) = d := by
    rw [← hrange]
    have he := (LinearEquiv.ofInjective M hM).finrank_eq
    have hdlt : Module.finrank ℝ (Polynomial.degreeLT ℝ d) = d := by
      rw [LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv ℝ d)]
      simp
    simpa [hdlt] using he.symm
  have hrankNullity := LinearMap.finrank_range_add_finrank_ker N
  have hdomain :
      Module.finrank ℝ SixNodeCubicCoefficientVariation = 3 := by
    rw [LinearEquiv.finrank_eq (Polynomial.degreeLTEquiv ℝ 3)]
    simp
  rw [hkerFinrank, hdomain] at hrankNullity
  exact Nat.eq_sub_of_add_eq hrankNullity

/-- A simple common root retains full rank two. -/
theorem finrank_range_sixNodeCubicFactorizationNormalMap_of_linear_gcd
    {P Q G A B : Polynomial ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hG : Polynomial.IsMonicOfDegree G 1)
    (hA : Polynomial.IsMonicOfDegree A 2)
    (hB : Polynomial.IsMonicOfDegree B 2)
    (hPA : P = G * A) (hQB : Q = G * B)
    (hcoprime : IsCoprime A B) :
    Module.finrank ℝ
        (LinearMap.range (sixNodeCubicFactorizationNormalMap P Q)) = 2 := by
  simpa using
    finrank_range_sixNodeCubicFactorizationNormalMap_of_commonFactor
      (d := 1) (by norm_num) (by norm_num) hP hG hA hB hPA hQB hcoprime

/-- The degree-two-gcd collision is exactly rank one. -/
theorem finrank_range_sixNodeCubicFactorizationNormalMap_of_quadratic_gcd
    {P Q G A B : Polynomial ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hG : Polynomial.IsMonicOfDegree G 2)
    (hA : Polynomial.IsMonicOfDegree A 1)
    (hB : Polynomial.IsMonicOfDegree B 1)
    (hPA : P = G * A) (hQB : Q = G * B)
    (hcoprime : IsCoprime A B) :
    Module.finrank ℝ
        (LinearMap.range (sixNodeCubicFactorizationNormalMap P Q)) = 1 := by
  simpa using
    finrank_range_sixNodeCubicFactorizationNormalMap_of_commonFactor
      (d := 2) (by norm_num) (by norm_num) hP hG hA hB hPA hQB hcoprime

/-- A common cubic factor has zero ordinary normal rank. -/
theorem finrank_range_sixNodeCubicFactorizationNormalMap_of_cubic_gcd
    {P Q G A B : Polynomial ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hG : Polynomial.IsMonicOfDegree G 3)
    (hA : Polynomial.IsMonicOfDegree A 0)
    (hB : Polynomial.IsMonicOfDegree B 0)
    (hPA : P = G * A) (hQB : Q = G * B)
    (hcoprime : IsCoprime A B) :
    Module.finrank ℝ
        (LinearMap.range (sixNodeCubicFactorizationNormalMap P Q)) = 0 := by
  simpa using
    finrank_range_sixNodeCubicFactorizationNormalMap_of_commonFactor
      (d := 3) (by norm_num) (by norm_num) hP hG hA hB hPA hQB hcoprime

/-- On the coprime locus the factorisation-normal obstruction is
surjective, hence has rank two. -/
theorem sixNodeCubicFactorizationNormalMap_surjective_of_coprime
    {P Q : Polynomial ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hcoprime : IsCoprime P Q) :
    Function.Surjective (sixNodeCubicFactorizationNormalMap P Q) := by
  intro y
  let R : Polynomial ℝ :=
    Polynomial.C (y 0) * Polynomial.X +
      Polynomial.C (y 1) * Polynomial.X ^ 2
  have hnat : R.natDegree ≤ 2 := by
    dsimp only [R]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le
        ((Polynomial.natDegree_mul_le).trans
          ((Nat.add_le_add (Polynomial.natDegree_C _).le
            Polynomial.natDegree_X_le).trans (by norm_num)))
        ((Polynomial.natDegree_mul_le).trans
          (Nat.add_le_add (Polynomial.natDegree_C _).le
            (Polynomial.natDegree_X_pow_le 2))))
  have hR : R.degree < 6 := by
    by_cases hzero : R = 0
    · rw [hzero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    exact (Polynomial.natDegree_lt_iff_degree_lt hzero).1
      (hnat.trans_lt (by norm_num))
  obtain ⟨pq, hpq, _⟩ :=
    sixNode_existsUnique_cubicSplitting hP hQ hcoprime hR
  refine ⟨pq.1, ?_⟩
  have hremMod : (Q * pq.1.1) %ₘ P = R %ₘ P := by
    apply Polynomial.modByMonic_eq_of_dvd_sub hP.monic
    refine ⟨-pq.2.1, ?_⟩
    linear_combination hpq
  have hRltP : R.degree < P.degree := by
    rw [Polynomial.degree_eq_natDegree hP.monic.ne_zero, hP.natDegree_eq]
    by_cases hzero : R = 0
    · rw [hzero, Polynomial.degree_zero]
      exact WithBot.bot_lt_coe _
    exact (Polynomial.natDegree_lt_iff_degree_lt hzero).1
      (hnat.trans_lt (by norm_num))
  have hrem : (Q * pq.1.1) %ₘ P = R := by
    rw [hremMod, (Polynomial.modByMonic_eq_self_iff hP.monic).2 hRltP]
  funext j
  fin_cases j <;>
    simp [sixNodeCubicFactorizationNormalMap, hrem, R]

/-- Rank two on the coprime locus. -/
theorem finrank_range_sixNodeCubicFactorizationNormalMap_of_coprime
    {P Q : Polynomial ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hcoprime : IsCoprime P Q) :
    Module.finrank ℝ
        (LinearMap.range (sixNodeCubicFactorizationNormalMap P Q)) = 2 := by
  have hsurj := sixNodeCubicFactorizationNormalMap_surjective_of_coprime
    hP hQ hcoprime
  rw [LinearMap.range_eq_top.mpr hsurj]
  simp

end

end ProofProject
