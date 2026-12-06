module

public import ProofProject.CanonicalTranslation
public import ProofProject.SixNodeBoundaryFactorCoordinates
public import ProofProject.SixNodeSplitMassPreservation

@[expose] public section


/-!
# Reconstructing an actual fixed-sheet weight from a cubic allocation

The tied Morse branches in ideal-membership criterion(b) first produce a factorization
`P * Q = D + C`. This module gives the elementary converse needed to turn
such a polynomial allocation into an actual six-node fixed point. For any
monic quadratic `K`, put

`w_i = c_i K(lambda_i) Q(lambda_i)`.

Lagrange extraction of the degree-five leading coefficient gives mass one.
The fixed product gives the exact recovery identity for `P`; nonsingularity
of the two moment systems then identifies `P` and `Q` with the two canonical
cubics and identifies their energies with `C`. Consequently the explicit
affine factor normal of the reconstructed weight is zero.

No coprimality of `P` and `Q` is used. In particular the result applies to
the quadratic-gcd allocation branches through a tied collision.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 4000000

/-- Weight reconstructed from a monic quadratic and the complementary cubic
on a fixed factorization sheet. -/
def sixNodeFixedFactorWeight
    (lam : Fin 6 → ℝ) (K Q : Polynomial ℝ) : Fin 6 → ℝ :=
  fun i ↦ sixNodeNodalWeight lam i * K.eval (lam i) * Q.eval (lam i)

/-- Every regular fixed-sheet weight is recovered by the explicit quadratic
and the complementary canonical cubic.  This is the exact `q = 0`
identification used when a collision allocation branch is reconstructed. -/
theorem sixNodeFixedFactorWeight_explicit_eq_of_regular
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    sixNodeFixedFactorWeight lam
        (sixNodeExplicitRecoveredQuadratic lam w)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)) = w := by
  funext i
  have hrec := sixNode_explicit_recovery_identity_of_regular
    hlam hdet henergy i
  have hprod := sixNode_product_at_nodes_of_fixedSheet hfixed i
  apply mul_left_cancel₀ henergy
  dsimp only [sixNodeFixedFactorWeight]
  calc
    threeStepWeightEnergy lam w *
          (sixNodeNodalWeight lam i *
            (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i) *
            (sixNodeCanonicalCubic lam
              (threeStepWeightMap lam w)).eval (lam i)) =
        (threeStepWeightEnergy lam w * sixNodeNodalWeight lam i *
          (sixNodeExplicitRecoveredQuadratic lam w).eval (lam i)) *
            (sixNodeCanonicalCubic lam
              (threeStepWeightMap lam w)).eval (lam i) := by ring
    _ = (w i * (sixNodeCanonicalCubic lam w).eval (lam i)) *
          (sixNodeCanonicalCubic lam
            (threeStepWeightMap lam w)).eval (lam i) := by rw [← hrec]
    _ = w i * ((sixNodeCanonicalCubic lam w).eval (lam i) *
          (sixNodeCanonicalCubic lam
            (threeStepWeightMap lam w)).eval (lam i)) := by ring
    _ = w i * threeStepWeightEnergy lam w := by rw [hprod]
    _ = threeStepWeightEnergy lam w * w i := by ring

/-- A monic quadratic times a monic cubic has nodal-weighted mass one. -/
theorem sum_sixNodeFixedFactorWeight_eq_one
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {K Q : Polynomial ℝ}
    (hK : K.IsMonicOfDegree 2) (hQ : Q.IsMonicOfDegree 3) :
    ∑ i : Fin 6, sixNodeFixedFactorWeight lam K Q i = 1 := by
  have hKQ : (K * Q).IsMonicOfDegree 5 := by
    simpa using hK.mul hQ
  have hdegree : (K * Q).degree < (6 : WithBot ℕ) := by
    rw [Polynomial.degree_eq_natDegree hKQ.monic.ne_zero, hKQ.natDegree_eq]
    norm_num
  have hlagrange := lagrange_six_coeff_five hlam hdegree
  calc
    (∑ i : Fin 6, sixNodeFixedFactorWeight lam K Q i) =
        ∑ i : Fin 6, (K * Q).eval (lam i) * sixNodeNodalWeight lam i := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [sixNodeFixedFactorWeight, Polynomial.eval_mul]
          ring
    _ = (K * Q).coeff 5 := hlagrange
    _ = 1 := by
      rw [← hKQ.natDegree_eq]
      exact hKQ.monic.coeff_natDegree

/-- At every spectral node the reconstructed weight satisfies the exact
`P`-recovery equation. -/
theorem sixNodeFixedFactorWeight_mul_leftFactor
    {lam : Fin 6 → ℝ} {P Q K : Polynomial ℝ} {C : ℝ}
    (hfixed : P * Q = sixNodeNodalPolynomial lam + Polynomial.C C)
    (i : Fin 6) :
    sixNodeFixedFactorWeight lam K Q i * P.eval (lam i) =
      C * sixNodeNodalWeight lam i * K.eval (lam i) := by
  have hi := congrArg (fun R : Polynomial ℝ ↦ R.eval (lam i)) hfixed
  simp only [Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C] at hi
  rw [sixNodeNodalPolynomial_eval_node] at hi
  dsimp only [sixNodeFixedFactorWeight]
  have hPQ : P.eval (lam i) * Q.eval (lam i) = C := by
    simpa using hi
  calc
    sixNodeNodalWeight lam i * K.eval (lam i) * Q.eval (lam i) *
          P.eval (lam i) =
        sixNodeNodalWeight lam i * K.eval (lam i) *
          (P.eval (lam i) * Q.eval (lam i)) := by ring
    _ = C * sixNodeNodalWeight lam i * K.eval (lam i) := by
      rw [hPQ]
      ring

/-- The reconstructed left factor is the canonical cubic. The determinant
hypothesis is the moment-regularity condition used by the actual
signed endpoint chart. -/
theorem sixNodeCanonicalCubic_eq_leftFactor_of_fixedFactorWeight
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {P Q K : Polynomial ℝ} {C : ℝ}
    (hP : P.IsMonicOfDegree 3) (hK : K.IsMonicOfDegree 2)
    (hfixed : P * Q = sixNodeNodalPolynomial lam + Polynomial.C C)
    (hdet : (finiteMomentGram 3 lam
      (sixNodeFixedFactorWeight lam K Q)).det ≠ 0) :
    sixNodeCanonicalCubic lam (sixNodeFixedFactorWeight lam K Q) = P := by
  let w := sixNodeFixedFactorWeight lam K Q
  let a : Fin 3 → ℝ := fun j ↦ P.coeff (j : ℕ)
  have heval (x : ℝ) : P.eval x = generalMonicEval 3 a x := by
    exact eval_eq_generalMonicEval_of_isMonicOfDegree (by norm_num) hP x
  have horth : ∀ j : Fin 3,
      ∑ i : Fin 6, w i * generalMonicEval 3 a (lam i) *
        lam i ^ (j : ℕ) = 0 := by
    intro j
    let F := K * Polynomial.X ^ (j : ℕ)
    have hFdegree : F.natDegree < 5 := by
      have hle : F.natDegree ≤ 2 + (j : ℕ) := by
        calc
          F.natDegree ≤ K.natDegree +
              (Polynomial.X ^ (j : ℕ)).natDegree :=
            Polynomial.natDegree_mul_le
          _ ≤ 2 + (j : ℕ) := Nat.add_le_add hK.natDegree_eq.le
            (Polynomial.natDegree_X_pow_le (j : ℕ))
      exact hle.trans_lt (by omega)
    have hzero :=
      lagrange_six_weighted_eval_eq_zero_of_natDegree_lt_five
        hlam hFdegree
    calc
      (∑ i : Fin 6, w i * generalMonicEval 3 a (lam i) *
          lam i ^ (j : ℕ)) =
          C * ∑ i : Fin 6,
            sixNodeNodalWeight lam i * K.eval (lam i) *
              lam i ^ (j : ℕ) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [← heval]
            have hi := sixNodeFixedFactorWeight_mul_leftFactor
              (K := K) hfixed i
            dsimp only [w]
            rw [hi]
            ring
      _ = C * ∑ i : Fin 6,
            sixNodeNodalWeight lam i * F.eval (lam i) := by
          congr 1
          apply Finset.sum_congr rfl
          intro i _
          simp only [F, Polynomial.eval_mul, Polynomial.eval_pow,
            Polynomial.eval_X]
          ring
      _ = 0 := by rw [hzero, mul_zero]
  have ha : a = generalMonicCoefficients 3 lam w :=
    generalMonicCoefficients_eq_of_orthogonal hdet horth
  apply Polynomial.funext
  intro x
  rw [sixNodeCanonicalCubic_eval]
  change generalMonicEval 3 (generalMonicCoefficients 3 lam w) x = P.eval x
  rw [← ha, heval]

/-- The energy of the reconstructed phase is the fixed-sheet level `C`. -/
theorem threeStepWeightEnergy_fixedFactorWeight
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {P Q K : Polynomial ℝ} {C : ℝ}
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hK : K.IsMonicOfDegree 2)
    (hfixed : P * Q = sixNodeNodalPolynomial lam + Polynomial.C C)
    (hdet : (finiteMomentGram 3 lam
      (sixNodeFixedFactorWeight lam K Q)).det ≠ 0) :
    threeStepWeightEnergy lam (sixNodeFixedFactorWeight lam K Q) = C := by
  let w := sixNodeFixedFactorWeight lam K Q
  have hcanonical :=
    sixNodeCanonicalCubic_eq_leftFactor_of_fixedFactorWeight
      hlam hP hK hfixed hdet
  have hmass := sum_sixNodeFixedFactorWeight_eq_one hlam hK hP
  change ∑ i : Fin 6, w i *
      threeStepWeightEval lam w (lam i) ^ 2 = C
  have heval (i : Fin 6) :
      threeStepWeightEval lam w (lam i) = P.eval (lam i) := by
    rw [← sixNodeCanonicalCubic_eval, hcanonical]
  simp_rw [heval]
  calc
    (∑ i : Fin 6, w i * P.eval (lam i) ^ 2) =
        C * ∑ i : Fin 6, sixNodeFixedFactorWeight lam K P i := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          have hi := sixNodeFixedFactorWeight_mul_leftFactor
            (K := K) hfixed i
          dsimp only [w]
          calc
            sixNodeFixedFactorWeight lam K Q i * P.eval (lam i) ^ 2 =
                (sixNodeFixedFactorWeight lam K Q i * P.eval (lam i)) *
                  P.eval (lam i) := by ring
            _ = (C * sixNodeNodalWeight lam i * K.eval (lam i)) *
                  P.eval (lam i) := by rw [hi]
            _ = C * sixNodeFixedFactorWeight lam K P i := by
              dsimp only [sixNodeFixedFactorWeight]
              ring
    _ = C := by rw [hmass, mul_one]

/-- One canonical squared-weight step swaps the two cubic factors while
leaving the free monic quadratic unchanged. -/
theorem threeStepWeightMap_fixedFactorWeight
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {P Q K : Polynomial ℝ} {C : ℝ}
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hK : K.IsMonicOfDegree 2) (hC : C ≠ 0)
    (hfixed : P * Q = sixNodeNodalPolynomial lam + Polynomial.C C)
    (hdet : (finiteMomentGram 3 lam
      (sixNodeFixedFactorWeight lam K Q)).det ≠ 0) :
    threeStepWeightMap lam (sixNodeFixedFactorWeight lam K Q) =
      sixNodeFixedFactorWeight lam K P := by
  have hcanonical :=
    sixNodeCanonicalCubic_eq_leftFactor_of_fixedFactorWeight
      hlam hP hK hfixed hdet
  have henergy := threeStepWeightEnergy_fixedFactorWeight
    hlam hP hQ hK hfixed hdet
  funext i
  unfold threeStepWeightMap
  rw [henergy]
  simp only [← sixNodeCanonicalCubic_eval, hcanonical]
  have hi := congrArg (fun R : Polynomial ℝ ↦ R.eval (lam i)) hfixed
  simp only [Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_C] at hi
  rw [sixNodeNodalPolynomial_eval_node] at hi
  dsimp only [sixNodeFixedFactorWeight]
  have hPQ : P.eval (lam i) * Q.eval (lam i) = C := by
    simpa using hi
  calc
    sixNodeNodalWeight lam i * K.eval (lam i) * Q.eval (lam i) *
          P.eval (lam i) ^ 2 / C =
        (sixNodeNodalWeight lam i * K.eval (lam i) *
          P.eval (lam i)) *
            (P.eval (lam i) * Q.eval (lam i)) / C := by ring
    _ = (sixNodeNodalWeight lam i * K.eval (lam i) *
          P.eval (lam i)) * C / C := by rw [hPQ]
    _ = sixNodeNodalWeight lam i * K.eval (lam i) *
          P.eval (lam i) := by field_simp [hC]

/-- Full collision-safe reconstruction of a zero-normal actual phase pair.
The two determinant hypotheses are exactly the regularity required to
identify the displayed allocated cubics with the canonical moment cubics.
-/
theorem sixNodeFixedFactorWeight_actual_zeroNormal
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {P Q K : Polynomial ℝ} {C : ℝ}
    (hP : P.IsMonicOfDegree 3) (hQ : Q.IsMonicOfDegree 3)
    (hK : K.IsMonicOfDegree 2) (hC : C ≠ 0)
    (hfixed : P * Q = sixNodeNodalPolynomial lam + Polynomial.C C)
    (hdet : (finiteMomentGram 3 lam
      (sixNodeFixedFactorWeight lam K Q)).det ≠ 0)
    (hdetSwap : (finiteMomentGram 3 lam
      (sixNodeFixedFactorWeight lam K P)).det ≠ 0) :
    let w := sixNodeFixedFactorWeight lam K Q
    let w₁ := sixNodeFixedFactorWeight lam K P
    (∑ i : Fin 6, w i = 1) ∧
      (∑ i : Fin 6, w₁ i = 1) ∧
      sixNodeCanonicalCubic lam w = P ∧
      sixNodeCanonicalCubic lam w₁ = Q ∧
      threeStepWeightEnergy lam w = C ∧
      threeStepWeightEnergy lam w₁ = C ∧
      threeStepWeightMap lam w = w₁ ∧
      sixNodeExplicitRecoveredQuadratic lam w = K ∧
      sixNodeExplicitRecoveredQuadratic lam w₁ = K ∧
      sixNodeExplicitFactorNormal lam w = 0 := by
  dsimp only
  let w := sixNodeFixedFactorWeight lam K Q
  let w₁ := sixNodeFixedFactorWeight lam K P
  have hmass : ∑ i : Fin 6, w i = 1 :=
    sum_sixNodeFixedFactorWeight_eq_one hlam hK hQ
  have hmassSwap : ∑ i : Fin 6, w₁ i = 1 :=
    sum_sixNodeFixedFactorWeight_eq_one hlam hK hP
  have hcanonical : sixNodeCanonicalCubic lam w = P :=
    sixNodeCanonicalCubic_eq_leftFactor_of_fixedFactorWeight
      hlam hP hK hfixed hdet
  have hfixedSwap : Q * P =
      sixNodeNodalPolynomial lam + Polynomial.C C := by
    rw [mul_comm]
    exact hfixed
  have hcanonicalSwap : sixNodeCanonicalCubic lam w₁ = Q :=
    sixNodeCanonicalCubic_eq_leftFactor_of_fixedFactorWeight
      hlam hQ hK hfixedSwap hdetSwap
  have henergy : threeStepWeightEnergy lam w = C :=
    threeStepWeightEnergy_fixedFactorWeight
      hlam hP hQ hK hfixed hdet
  have henergySwap : threeStepWeightEnergy lam w₁ = C :=
    threeStepWeightEnergy_fixedFactorWeight
      hlam hQ hP hK hfixedSwap hdetSwap
  have hmap : threeStepWeightMap lam w = w₁ :=
    threeStepWeightMap_fixedFactorWeight
      hlam hP hQ hK hC hfixed hdet
  let current : SixNodeFactorPhase lam := {
    weight := w
    cubic := P
    secondKind := K
    energy := C
    cubic_monic := hP
    secondKind_monic := hK
    energy_ne := hC
    recovery := fun i ↦
      sixNodeFixedFactorWeight_mul_leftFactor (K := K) hfixed i }
  let next : SixNodeFactorPhase lam := {
    weight := w₁
    cubic := Q
    secondKind := K
    energy := C
    cubic_monic := hQ
    secondKind_monic := hK
    energy_ne := hC
    recovery := fun i ↦
      sixNodeFixedFactorWeight_mul_leftFactor (K := K) hfixedSwap i }
  have hcurrent : IsSixNodeCanonicalFactorPhase lam w current := by
    exact ⟨rfl, hcanonical.symm, henergy.symm⟩
  have hnext : IsSixNodeCanonicalFactorPhase lam
      (threeStepWeightMap lam w) next := by
    refine ⟨?_, ?_, ?_⟩
    · change w₁ = threeStepWeightMap lam w
      exact hmap.symm
    · change Q = sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
      rw [hmap]
      exact hcanonicalSwap.symm
    · change C = threeStepWeightEnergy lam (threeStepWeightMap lam w)
      rw [hmap]
      exact henergySwap.symm
  have hstep : IsSixNodeFactorNormalStep current next 0 := by
    constructor
    · simp
    · change K * P * Q =
        sixNodeNodalPolynomial lam * (K + 0) + Polynomial.C C * K
      calc
        K * P * Q = K * (P * Q) := by ring
        _ = K * (sixNodeNodalPolynomial lam + Polynomial.C C) := by
          rw [hfixed]
        _ = sixNodeNodalPolynomial lam * (K + 0) +
            Polynomial.C C * K := by ring
  have hKcurrent : sixNodeExplicitRecoveredQuadratic lam w = K :=
    sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hcurrent
  have hKnext : sixNodeExplicitRecoveredQuadratic lam w₁ = K := by
    have hraw := sixNodeExplicitRecoveredQuadratic_eq_secondKind hlam hnext
    rw [hmap] at hraw
    exact hraw
  have hnormal : sixNodeExplicitFactorNormal lam w = 0 :=
    sixNodeExplicitFactorNormal_eq hlam hcurrent hnext hstep
  exact ⟨hmass, hmassSwap, hcanonical, hcanonicalSwap, henergy,
    henergySwap, hmap, hKcurrent, hKnext, hnormal⟩

end

end ProofProject
