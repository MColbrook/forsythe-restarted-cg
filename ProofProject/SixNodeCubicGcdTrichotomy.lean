module

public import ProofProject.SixNodeFactorCollisionNormalRank
public import Mathlib.RingTheory.EuclideanDomain

@[expose] public section


/-!
# GCD trichotomy for two distinct monic cubics

Two unequal monic cubics over `ℝ` are either coprime, have a common monic
linear factor with coprime monic quadratic quotients, or have a common monic
quadratic factor with coprime monic linear quotients.  The cubic-gcd case
would force the two cubics to be equal.

This is the finite algebraic case split needed at a neutral six-node
completion limit.  It introduces no choice of roots.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- Exact common-factor trichotomy for two unequal monic cubics. -/
theorem monicCubic_coprime_or_linearGcd_or_quadraticGcd
    {P Q : Polynomial ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hne : P ≠ Q) :
    IsCoprime P Q ∨
      (∃ G A B : Polynomial ℝ,
        Polynomial.IsMonicOfDegree G 1 ∧
          Polynomial.IsMonicOfDegree A 2 ∧
          Polynomial.IsMonicOfDegree B 2 ∧
          P = G * A ∧ Q = G * B ∧ IsCoprime A B) ∨
      (∃ G A B : Polynomial ℝ,
        Polynomial.IsMonicOfDegree G 2 ∧
          Polynomial.IsMonicOfDegree A 1 ∧
          Polynomial.IsMonicOfDegree B 1 ∧
          P = G * A ∧ Q = G * B ∧ IsCoprime A B) := by
  let G : Polynomial ℝ := GCDMonoid.gcd P Q
  let A : Polynomial ℝ := P / G
  let B : Polynomial ℝ := Q / G
  have hPne : P ≠ 0 := hP.ne_zero
  have hQne : Q ≠ 0 := hQ.ne_zero
  have hGne : G ≠ 0 := by
    exact gcd_ne_zero_of_left hPne
  have hGmonic : G.Monic := by
    apply (Polynomial.normalize_eq_self_iff_monic hGne).mp
    exact normalize_gcd P Q
  have hGdvdP : G ∣ P := gcd_dvd_left P Q
  have hGdvdQ : G ∣ Q := gcd_dvd_right P Q
  have hPA : P = G * A := by
    exact (EuclideanDomain.mul_div_cancel' hGne hGdvdP).symm
  have hQB : Q = G * B := by
    exact (EuclideanDomain.mul_div_cancel' hGne hGdvdQ).symm
  have hAB : IsCoprime A B := by
    simpa only [A, B, G] using
      (isCoprime_div_gcd_div_gcd (p := P) (q := Q) hQne)
  have hGdegree : G.natDegree ≤ 3 := by
    have hle := Polynomial.natDegree_le_of_dvd hGdvdP hPne
    simpa only [hP.natDegree_eq] using hle
  interval_cases hd : G.natDegree
  · left
    have hGone : G = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero hGmonic hd
    have hunit : IsUnit (GCDMonoid.gcd P Q) := by
      simpa only [G, hGone] using (isUnit_one : IsUnit (1 : Polynomial ℝ))
    exact isRelPrime_iff_isCoprime.mp
      ((gcd_isUnit_iff_isRelPrime (a := P) (b := Q)).mp hunit)
  · right
    left
    have hG : Polynomial.IsMonicOfDegree G 1 := ⟨hd, hGmonic⟩
    have hA : Polynomial.IsMonicOfDegree A 2 := by
      apply hG.of_mul_left
      simpa [hPA] using hP
    have hB : Polynomial.IsMonicOfDegree B 2 := by
      apply hG.of_mul_left
      simpa [hQB] using hQ
    exact ⟨G, A, B, hG, hA, hB, hPA, hQB, hAB⟩
  · right
    right
    have hG : Polynomial.IsMonicOfDegree G 2 := ⟨hd, hGmonic⟩
    have hA : Polynomial.IsMonicOfDegree A 1 := by
      apply hG.of_mul_left
      simpa [hPA] using hP
    have hB : Polynomial.IsMonicOfDegree B 1 := by
      apply hG.of_mul_left
      simpa [hQB] using hQ
    exact ⟨G, A, B, hG, hA, hB, hPA, hQB, hAB⟩
  · have hG : Polynomial.IsMonicOfDegree G 3 := ⟨hd, hGmonic⟩
    have hA : Polynomial.IsMonicOfDegree A 0 := by
      apply hG.of_mul_left
      simpa [hPA] using hP
    have hB : Polynomial.IsMonicOfDegree B 0 := by
      apply hG.of_mul_left
      simpa [hQB] using hQ
    have hAone : A = 1 := Polynomial.isMonicOfDegree_zero_iff.mp hA
    have hBone : B = 1 := Polynomial.isMonicOfDegree_zero_iff.mp hB
    exfalso
    apply hne
    rw [hPA, hQB, hAone, hBone]

end

end ProofProject
