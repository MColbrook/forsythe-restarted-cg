module

public import ProofProject.TwoRestartCoprimeSplitting
public import ProofProject.SpectralGenericTangentColumn

@[expose] public section


/-!
# The degree-uniform pure-normal phase column

This is the arbitrary-restart form of the two-restart expansion. A variation of
the monic core factor `Delta` in the pure normal direction is divided by the
recovery factor `X - C a`; coprimality then splits the quotient uniquely into
the two monic factor variations. The two displayed phase identities are
exact polynomial identities, with no asymptotic or realization assumption.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- Quotient in the pure-normal division of `C u * Delta` by `X - C a`. -/
def twoRestartPureNormalQuotient
    (Delta : ℝ[X]) (a u : ℝ) : ℝ[X] :=
  C u * scalarTangentLPolynomial Delta a

/-- Scalar remainder in the pure-normal division. -/
def twoRestartPureNormalRemainder
    (Delta : ℝ[X]) (a u : ℝ) : ℝ :=
  u * Delta.eval a

/-- Exact division identity, uniformly in the restart degree. -/
theorem twoRestartPureNormal_division_identity
    (Delta : ℝ[X]) (a u : ℝ) :
    C u * Delta =
      (X - C a) * twoRestartPureNormalQuotient Delta a u +
        C (twoRestartPureNormalRemainder Delta a u) := by
  have hL := scalarTangentLPolynomial_identity Delta a
  have hDelta :
      Delta = (X - C a) * scalarTangentLPolynomial Delta a +
        C (Delta.eval a) := by
    calc
      Delta = (Delta - C (Delta.eval a)) + C (Delta.eval a) := by ring
      _ = (X - C a) * scalarTangentLPolynomial Delta a +
          C (Delta.eval a) := by rw [hL]
  conv_lhs => rw [hDelta]
  simp only [twoRestartPureNormalQuotient,
    twoRestartPureNormalRemainder, map_mul]
  ring

/-- The quotient has degree below `r+2`; for `r≥4` this lies in the
degree-`<2r` Sylvester target. -/
theorem twoRestartPureNormalQuotient_natDegree_lt
    {r : ℕ} (hr : 4 ≤ r) {Delta : ℝ[X]} {a u : ℝ}
    (hDelta : IsMonicOfDegree Delta (r + 2)) :
    (twoRestartPureNormalQuotient Delta a u).natDegree < 2 * r := by
  have hL : (scalarTangentLPolynomial Delta a).natDegree < r + 2 :=
    scalarTangentLPolynomial_natDegree_lt (by omega) hDelta
  calc
    (twoRestartPureNormalQuotient Delta a u).natDegree ≤
        (C u).natDegree +
          (scalarTangentLPolynomial Delta a).natDegree := natDegree_mul_le
    _ ≤ 0 + (scalarTangentLPolynomial Delta a).natDegree :=
      Nat.add_le_add (natDegree_C u).le le_rfl
    _ < 2 * r := by omega

/-- The unique `Q*p + P*q` split of the pure-normal quotient. -/
theorem twoRestart_existsUnique_pureNormalPhaseSplitting
    {r : ℕ} (hr : 4 ≤ r) {P Q Delta : ℝ[X]} {a u : ℝ}
    (hP : IsMonicOfDegree P r)
    (hQ : IsMonicOfDegree Q r)
    (hcoprime : IsCoprime P Q)
    (hDelta : IsMonicOfDegree Delta (r + 2)) :
    ∃! pq : degreeLT ℝ r × degreeLT ℝ r,
      Q * pq.1.1 + P * pq.2.1 =
        twoRestartPureNormalQuotient Delta a u := by
  apply twoRestart_existsUnique_coprimeSplitting
    hP hQ hcoprime
  by_cases hzero : twoRestartPureNormalQuotient Delta a u = 0
  · rw [hzero, degree_zero]
    exact WithBot.bot_lt_coe _
  · rw [degree_eq_natDegree hzero]
    exact_mod_cast
      twoRestartPureNormalQuotient_natDegree_lt hr hDelta

/-- The first exact phase identity. -/
theorem twoRestartPureNormal_firstPhase_identity
    {Delta P Q : ℝ[X]} {a u : ℝ} {p qJet : ℝ[X]}
    (hsplit : Q * p + P * qJet =
      twoRestartPureNormalQuotient Delta a u) :
    (X - C a) * (p * Q + P * qJet) =
      C u * Delta - C (twoRestartPureNormalRemainder Delta a u) := by
  have hdivision := twoRestartPureNormal_division_identity Delta a u
  rw [show p * Q + P * qJet = Q * p + P * qJet by ring, hsplit]
  rw [hdivision]
  ring

/-- After the second block, the factor variations and pure normal return,
while the scalar remainder accumulates the exact factor two. -/
theorem twoRestartPureNormal_secondPhase_identity
    {Delta P Q : ℝ[X]} {a u : ℝ} {p qJet : ℝ[X]}
    (hsplit : Q * p + P * qJet =
      twoRestartPureNormalQuotient Delta a u) :
    -C (twoRestartPureNormalRemainder Delta a u) +
        (X - C a) * (qJet * P + Q * p) =
      C u * Delta -
        C (2 * twoRestartPureNormalRemainder Delta a u) := by
  have hfirst := twoRestartPureNormal_firstPhase_identity hsplit
  rw [show qJet * P + Q * p = p * Q + P * qJet by ring, hfirst]
  have hCtwo :
      C (2 * twoRestartPureNormalRemainder Delta a u) =
        2 * C (twoRestartPureNormalRemainder Delta a u) := by
    rw [map_mul, C_ofNat]
  rw [hCtwo]
  ring

end

end ProofProject
