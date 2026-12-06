module

public import RestartedCG.QuarticExampleLiftRootBoundsStatement

@[expose] public section


open Polynomial

namespace ForsytheCG

open ProofProject

/-- The cubic whose values at the fixed P roots recover the scalar
variation from the incoming polynomial variation. -/
noncomputable def prescribedReverseLiftCubic (H : ℝ[X]) (a Δa u h₀ h₁ c : ℝ) : ℝ[X] :=
  (X - C a) * (C c * H - C restartFourC * (C h₀ + C h₁ * X)) -
    C u * (C restartFourC + C Δa * H)

/-- Recover the four scalar variations by the value and coefficients of
the same cubic. The formulas hold on the actual fixed quartic family. -/
def PrescribedReverseLiftCubic : Prop :=
  ∀ d : RestartFourAlgebraicData, IsRestartFourAlgebraicHopfCertificate d →
    ∀ q ∈ restartFourQInterval, ∀ (a : ℝ) (p qvar : ℝ[X]) (u h₀ h₁ c e : ℝ),
    let S := X - C a
    let Δ := restartFourDelta d q
    let H := restartFourH d q
    let m := restartFourRemovedRoot d q
    let R := prescribedReverseLiftCubic H a (Δ.eval a) u h₀ h₁ c
    S * (restartFourQ q * p + restartFourP * qvar) =
      S * (Δ * (C h₀ + C h₁ * X) + C c) + Δ * C u + C e →
    (∀ i : Fin 4, let r := restartFourPRoot i
      R.eval r = (r - a) * H.eval r * (restartFourQ q).eval r * p.eval r) ∧
    R.eval a = -(restartFourP.eval a * (restartFourQ q).eval a) * u ∧
    R.natDegree ≤ 3 ∧ R.coeff 3 = c ∧
    R.coeff 2 = c * (-(m 0 + m 1) - a) - restartFourC * h₁ - Δ.eval a * u ∧
    R.coeff 1 = c * (m 0 * m 1 + a * (m 0 + m 1)) -
      restartFourC * (h₀ - a * h₁) + Δ.eval a * (m 0 + m 1) * u

end ForsytheCG
