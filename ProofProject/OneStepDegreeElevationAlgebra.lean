module

public import ProofProject.CenteredPeriodicSquaredWeightShadow

@[expose] public section


/-!
# One-step degree-elevation algebra and the exact constructor

For a unit-spaced distant pair, the degree elevation uses

`P_R = (X-R)P`, `Q_R = (X-(R+1))Q`, and
`C_R = R(R+1)C`.

This module gives that algebra and names the precise one-step periodic-shadow
constructor which is sufficient to pass from the restart-four seed to every
restart length at least four. The analytic continuation of roots, weights,
the Hopf point, and the exact shadow remains the substantive input to that
constructor.
-/

namespace ProofProject

noncomputable section

open Polynomial

/-- The incoming monic phase polynomial after adjoining the distant node
`R`. -/
def oneStepElevatedP (R : ℝ) (P : ℝ[X]) : ℝ[X] :=
  (X - C R) * P

/-- The partner monic phase polynomial after adjoining the unit-spaced
distant node `R+1`. -/
def oneStepElevatedQ (R : ℝ) (Q : ℝ[X]) : ℝ[X] :=
  (X - C (R + 1)) * Q

/-- The elevated scalar product constant for unit spacing. -/
def oneStepElevatedC (R C0 : ℝ) : ℝ :=
  R * (R + 1) * C0

theorem oneStepElevatedP_isMonicOfDegree
    {r : ℕ} {P : ℝ[X]} (hP : IsMonicOfDegree P r) (R : ℝ) :
    IsMonicOfDegree (oneStepElevatedP R P) (r + 1) := by
  simpa [oneStepElevatedP, Nat.add_comm] using
    (isMonicOfDegree_X_sub_one R).mul hP

theorem oneStepElevatedQ_isMonicOfDegree
    {r : ℕ} {Q : ℝ[X]} (hQ : IsMonicOfDegree Q r) (R : ℝ) :
    IsMonicOfDegree (oneStepElevatedQ R Q) (r + 1) := by
  simpa [oneStepElevatedQ, Nat.add_comm] using
    (isMonicOfDegree_X_sub_one (R + 1)).mul hQ

/-- Exact product identity before following the perturbed roots. -/
theorem oneStepElevatedP_mul_Q
    (R : ℝ) (P Q : ℝ[X]) :
    oneStepElevatedP R P * oneStepElevatedQ R Q =
      (X - C R) * (X - C (R + 1)) * (P * Q) := by
  simp only [oneStepElevatedP, oneStepElevatedQ]
  ring

/-- On an old scalar sheet `P(t)Q(t)=C0`, the elevated minus-sheet residual
is the explicit perturbation used for implicit continuation of the old
roots. -/
theorem oneStepElevated_minusResidual_eval_of_product
    {R C0 t : ℝ} {P Q : ℝ[X]}
    (hproduct : P.eval t * Q.eval t = C0) :
    (oneStepElevatedP R P * oneStepElevatedQ R Q -
        C (oneStepElevatedC R C0)).eval t =
      C0 * t * (t - (2 * R + 1)) := by
  simp only [oneStepElevatedP, oneStepElevatedQ, oneStepElevatedC,
    eval_sub, eval_mul, eval_X, eval_C]
  calc
    (t - R) * P.eval t * ((t - (R + 1)) * Q.eval t) -
        R * (R + 1) * C0 =
      (P.eval t * Q.eval t) * ((t - R) * (t - (R + 1))) -
        R * (R + 1) * C0 := by ring
    _ = C0 * t * (t - (2 * R + 1)) := by rw [hproduct]; ring

/-- The bounded incoming normalization from the Hopf crossing. -/
def oneStepNormalizedElevatedP (R : ℝ) (P : ℝ[X]) : ℝ[X] :=
  C (-R⁻¹) * oneStepElevatedP R P

/-- The bounded partner normalization from the Hopf crossing. -/
def oneStepNormalizedElevatedQ (R : ℝ) (Q : ℝ[X]) : ℝ[X] :=
  C (-(R + 1)⁻¹) * oneStepElevatedQ R Q

theorem oneStepNormalizedElevatedP_eval
    {R t : ℝ} (hR : R ≠ 0) (P : ℝ[X]) :
    (oneStepNormalizedElevatedP R P).eval t =
      (1 - t / R) * P.eval t := by
  simp only [oneStepNormalizedElevatedP, oneStepElevatedP,
    eval_mul, eval_C, eval_sub, eval_X]
  field_simp [hR]
  ring

theorem oneStepNormalizedElevatedQ_eval
    {R t : ℝ} (hR : R + 1 ≠ 0) (Q : ℝ[X]) :
    (oneStepNormalizedElevatedQ R Q).eval t =
      (1 - t / (R + 1)) * Q.eval t := by
  simp only [oneStepNormalizedElevatedQ, oneStepElevatedQ,
    eval_mul, eval_C, eval_sub, eval_X]
  field_simp [hR]
  ring

/-- Multiplying by the nonzero normalization does not change the
roots of either scalar sheet polynomial. -/
theorem oneStepNormalizedElevated_sheet_eval_eq_zero_iff
    {R C0 sheet t : ℝ} (hR : R ≠ 0) (hRone : R + 1 ≠ 0)
    (P Q : ℝ[X]) :
    (oneStepNormalizedElevatedP R P * oneStepNormalizedElevatedQ R Q -
        C (sheet * C0)).eval t = 0 ↔
      (oneStepElevatedP R P * oneStepElevatedQ R Q -
        C (sheet * oneStepElevatedC R C0)).eval t = 0 := by
  simp only [oneStepNormalizedElevatedP, oneStepNormalizedElevatedQ,
    oneStepElevatedC, eval_sub, eval_mul, eval_C]
  field_simp [hR, hRone]
  constructor <;> intro h <;> nlinarith

/-- The unnormalised equality-sheet polynomial is monic of the full
elevated degree `2*r+2`. -/
theorem oneStepElevatedMinusPolynomial_isMonicOfDegree
    {r : ℕ} {P Q : ℝ[X]} (hP : IsMonicOfDegree P r)
    (hQ : IsMonicOfDegree Q r) (R C0 : ℝ) :
    IsMonicOfDegree
      (oneStepElevatedP R P * oneStepElevatedQ R Q -
        C (oneStepElevatedC R C0)) (2 * r + 2) := by
  have hprod := (oneStepElevatedP_isMonicOfDegree hP R).mul
    (oneStepElevatedQ_isMonicOfDegree hQ R)
  have hdegree : (r + 1) + (r + 1) = 2 * r + 2 := by omega
  rw [hdegree] at hprod
  exact hprod.sub (by rw [natDegree_C]; omega)

/-- This is the exact degree-elevation constructor required downstream. It
must preserve all fields of `CenteredCanonicalPeriodicShadow`, including
the two-block canonical orbit and the nonconstant visible shadow;
a scalar critical-point continuation alone is not enough. -/
abbrev CenteredCanonicalPeriodicShadowOneStepElevation : Type :=
  ∀ r : ℕ, 4 ≤ r → CenteredCanonicalPeriodicShadow r →
    CenteredCanonicalPeriodicShadow (r + 1)

/-- Iterating the named one-step constructor promotes the restart-four
shadow to every higher restart length. -/
theorem nonempty_centeredCanonicalPeriodicShadow_all_ge_four
    (hfour : CenteredCanonicalPeriodicShadow 4)
    (helevate : CenteredCanonicalPeriodicShadowOneStepElevation) :
    ∀ s : ℕ, 4 ≤ s → Nonempty (CenteredCanonicalPeriodicShadow s) := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact ⟨hfour⟩
  | succ r hr ih =>
      rcases ih with ⟨hshadow⟩
      exact ⟨helevate r hr hshadow⟩

/-- The restart-four shadow and one-step elevation constructor give a
diagonal counterexample for every `s≥4`. -/
theorem hasDiagonalForsytheCounterexample_all_ge_four_of_shadow_and_elevation
    (hfour : CenteredCanonicalPeriodicShadow 4)
    (helevate : CenteredCanonicalPeriodicShadowOneStepElevation) :
    ∀ s : ℕ, 4 ≤ s → HasDiagonalForsytheCounterexample s := by
  intro s hs
  rcases nonempty_centeredCanonicalPeriodicShadow_all_ge_four
    hfour helevate s hs with ⟨hshadow⟩
  exact hshadow.hasDiagonalForsytheCounterexample

/-! ## configuration-carrying induction interface

The construction does not elevate a completed periodic shadow: it elevates the scalar
transverse-Hopf configuration and then runs the return-map/shadowing
construction at the resulting restart length. The polymorphic carrier below
is the smallest interface that retains that distinction while still being
consumed directly by the final diagonal-counterexample theorem. -/

universe u

/-- One-step elevation on a configuration family retaining all
data required by the degree elevation. -/
abbrev ForsytheConfigurationOneStepElevation
    (Configuration : ℕ → Type u) : Type u :=
  ∀ r : ℕ, 4 ≤ r → Configuration r → Configuration (r + 1)

/-- Realization of an elevated configuration by the exact periodic-shadow construction. -/
abbrev ForsytheConfigurationShadowRealization
    (Configuration : ℕ → Type u) : Type u :=
  ∀ r : ℕ, 4 ≤ r → Configuration r → CenteredCanonicalPeriodicShadow r

/-- A restart-four configuration, its one-step elevation, and its
shadow-realization theorem imply the specified diagonal counterexample target at
every restart length at least four. The factor data are carried by
`Configuration`. -/
theorem hasDiagonalForsytheCounterexample_all_ge_four_of_configuration_chain
    {Configuration : ℕ → Type u}
    (hfour : Configuration 4)
    (helevate : ForsytheConfigurationOneStepElevation Configuration)
    (hrealize : ForsytheConfigurationShadowRealization Configuration) :
    ∀ s : ℕ, 4 ≤ s → HasDiagonalForsytheCounterexample s := by
  intro s hs
  have hconfiguration : ∀ r : ℕ, 4 ≤ r → Nonempty (Configuration r) := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact ⟨hfour⟩
    | succ k hk ih =>
        rcases ih with ⟨configuration⟩
        exact ⟨helevate k hk configuration⟩
  rcases hconfiguration s hs with ⟨configuration⟩
  exact (hrealize s hs configuration).hasDiagonalForsytheCounterexample

end

end ProofProject
