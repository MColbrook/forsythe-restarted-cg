module

public import ProofProject.RestartFourPhaseCoprime
public import ProofProject.RestartFourTangentAlgebra

@[expose] public section


/-!
# The pure restart-four intrinsic-normal phase column

This file is the exact quotient, split, and two-phase return calculation in the two-restart expansion, separated from the one interval-arithmetic lemma used to
establish coprimality.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- The quotient `R₀` obtained after dividing `Δ u` by `t-a`. -/
def restartFourPureNormalQuotient
    (d : RestartFourAlgebraicData) (q a u : ℝ) : Polynomial ℝ :=
  C u * restartFourLPolynomial d q a

/-- The scalar remainder `ρ` in the two-restart expansion. -/
def restartFourPureNormalRemainder
    (d : RestartFourAlgebraicData) (q a u : ℝ) : ℝ :=
  u * (restartFourDelta d q).eval a

/-- Exact division identity. -/
theorem restartFourPureNormal_division_identity
    (d : RestartFourAlgebraicData) (q a u : ℝ) :
    C u * restartFourDelta d q =
      (X - C a) * restartFourPureNormalQuotient d q a u +
        C (restartFourPureNormalRemainder d q a u) := by
  have hL := restartFourLPolynomial_identity d q a
  have hdelta : restartFourDelta d q =
      (X - C a) * restartFourLPolynomial d q a +
        C ((restartFourDelta d q).eval a) := by
    calc
      restartFourDelta d q =
          (restartFourDelta d q - C ((restartFourDelta d q).eval a)) +
            C ((restartFourDelta d q).eval a) := by ring
      _ = (X - C a) * restartFourLPolynomial d q a +
            C ((restartFourDelta d q).eval a) := by rw [hL]
  rw [hdelta]
  simp only [restartFourPureNormalQuotient,
    restartFourPureNormalRemainder, map_mul]
  ring

theorem restartFourPureNormalQuotient_natDegree_le_five
    (d : RestartFourAlgebraicData) (q a u : ℝ) :
    (restartFourPureNormalQuotient d q a u).natDegree ≤ 5 := by
  unfold restartFourPureNormalQuotient
  exact (Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add (Polynomial.natDegree_C u).le
      (restartFourLPolynomial_natDegree_le_five d q a))).trans (by omega)

/-- The unique phase-polynomial split of the pure normal quotient. -/
theorem restartFour_existsUnique_pureNormalPhaseSplitting
    {q : ℝ} (hq : q ∈ restartFourQInterval)
    (d : RestartFourAlgebraicData) (a u : ℝ) :
    ∃! pq : Polynomial.degreeLT ℝ 4 × Polynomial.degreeLT ℝ 4,
      restartFourQ q * pq.1.1 + restartFourP * pq.2.1 =
        restartFourPureNormalQuotient d q a u := by
  apply restartFour_existsUnique_phaseSplitting hq
  by_cases hzero : restartFourPureNormalQuotient d q a u = 0
  · rw [hzero, Polynomial.degree_zero]
    exact WithBot.bot_lt_coe _
  · rw [Polynomial.degree_eq_natDegree hzero]
    exact_mod_cast
      (restartFourPureNormalQuotient_natDegree_le_five d q a u).trans_lt
        (by omega : 5 < 8)

/-- The first of the two exact phase two-restart expansion. -/
theorem restartFourPureNormal_firstPhase_identity
    {d : RestartFourAlgebraicData} {q a u : ℝ}
    {p qJet : Polynomial ℝ}
    (hsplit : restartFourQ q * p + restartFourP * qJet =
      restartFourPureNormalQuotient d q a u) :
    (X - C a) * (p * restartFourQ q + restartFourP * qJet) =
      C u * restartFourDelta d q -
        C (restartFourPureNormalRemainder d q a u) := by
  have hdivision := restartFourPureNormal_division_identity d q a u
  rw [show p * restartFourQ q + restartFourP * qJet =
      restartFourQ q * p + restartFourP * qJet by ring, hsplit]
  rw [hdivision]
  ring

/-- The second phase identity; the original phase polynomial and
the pure normal both return after the second block. -/
theorem restartFourPureNormal_secondPhase_identity
    {d : RestartFourAlgebraicData} {q a u : ℝ}
    {p qJet : Polynomial ℝ}
    (hsplit : restartFourQ q * p + restartFourP * qJet =
      restartFourPureNormalQuotient d q a u) :
    -C (restartFourPureNormalRemainder d q a u) +
        (X - C a) * (qJet * restartFourP + restartFourQ q * p) =
      C u * restartFourDelta d q -
        C (2 * restartFourPureNormalRemainder d q a u) := by
  have hfirst := restartFourPureNormal_firstPhase_identity
    (d := d) (q := q) (a := a) (u := u) hsplit
  rw [show qJet * restartFourP + restartFourQ q * p =
      p * restartFourQ q + restartFourP * qJet by ring, hfirst]
  have hCtwo : C (2 * restartFourPureNormalRemainder d q a u) =
      2 * C (restartFourPureNormalRemainder d q a u) := by
    rw [map_mul, Polynomial.C_ofNat]
  rw [hCtwo]
  ring

end

end ProofProject
