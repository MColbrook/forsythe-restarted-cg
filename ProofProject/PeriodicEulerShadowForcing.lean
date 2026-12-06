module

public import ProofProject.EulerRealScalarBlock
public import ProofProject.ParametricQuadraticRemainderTube
public import ProofProject.SquareRootShiftWeight
public import ProofProject.HarmonicMeshTime

@[expose] public section


/-!
# Dimension-independent harmonic Euler shadow forcing

This is the index-sensitive algebra of the shadowing construction, separated from the concrete
restart-four chart. It applies to any normed real state space and any exact
family

`F_m z = z + m⁻¹ G z + m⁻² R_m z`.

The physical map index is `m = N+n+1`, whereas the normalized error uses
`k = N+n`. The definitions below retain that shift exactly.
-/

namespace ProofProject

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second-order state Taylor defect based at `z`. -/
def stateQuadraticRemainder (G : E → E) (z e : E) : E :=
  G (z + e) - G z - fderiv ℝ G z e

/-- Reference periodic orbit sampled on the shifted harmonic mesh. -/
def periodicEulerShadowReference
    (gamma : ℝ → E) (phase : ℝ) (N n : ℕ) : E :=
  gamma (harmonicMeshTime N n + phase)

/-- Moving-Jacobian perturbation with the exact `k/m` normalization. -/
def periodicEulerShadowLinearPerturbation
    (G : E → E) (J : E →L[ℝ] E)
    (gamma : ℝ → E) (phase : ℝ) (N n : ℕ) : E →L[ℝ] E :=
  (((N + n : ℕ) : ℝ) / ((N + n + 1 : ℕ) : ℝ)) •
    (fderiv ℝ G (periodicEulerShadowReference gamma phase N n) - J)

/-- Quadratic Taylor defect in the normalized variable
`x = sqrt (N+n) • e`. -/
def periodicEulerShadowQuadratic
    (G : E → E) (gamma : ℝ → E) (phase : ℝ)
    (N n : ℕ) (x : E) : E :=
  ((((N + n : ℕ) : ℝ) ^ 2) / ((N + n + 1 : ℕ) : ℝ)) •
    stateQuadraticRemainder G
      (periodicEulerShadowReference gamma phase N n)
      ((sqrtShiftWeight N n)⁻¹ • x)

/-- Scaled Euler defect plus the exact `m⁻²` chart remainder. -/
def periodicEulerShadowRemainder
    (G : E → E) (remainder : ℕ → E → E)
    (gamma : ℝ → E) (phase : ℝ) (N n : ℕ) (x : E) : E :=
  let k : ℝ := ((N + n : ℕ) : ℝ)
  let m : ℝ := ((N + n + 1 : ℕ) : ℝ)
  let gammaN := periodicEulerShadowReference gamma phase N n
  let gammaNext := periodicEulerShadowReference gamma phase N (n + 1)
  k ^ 2 • (gammaN + m⁻¹ • G gammaN - gammaNext) +
    (k ^ 2 / m ^ 2) •
      remainder (N + n + 1)
        (gammaN + (sqrtShiftWeight N n)⁻¹ • x)

/-- The normalized forcing equals one exact Euler-remainder step minus
the next sampled reference point. -/
theorem periodicEulerShadowForcing_eq_exactMap_sub_reference
    (G : E → E) (J : E →L[ℝ] E)
    (exactMap : ℕ → E → E) (remainder : ℕ → E → E)
    (hexact : ∀ m : ℕ, 1 ≤ m → ∀ z : E,
      exactMap m z = z + (m : ℝ)⁻¹ • G z +
        ((m : ℝ) ^ 2)⁻¹ • remainder m z)
    (gamma : ℝ → E) (phase : ℝ) (N n : ℕ) (hN : 1 ≤ N)
    (e : E) :
    shiftedEulerOperatorStep J N n e +
        (((N + n : ℕ) : ℝ))⁻¹ •
          periodicEulerShadowLinearPerturbation G J gamma phase N n e +
        ((((N + n : ℕ) : ℝ) ^ 2))⁻¹ •
          (periodicEulerShadowQuadratic G gamma phase N n
              (sqrtShiftWeight N n • e) +
            periodicEulerShadowRemainder G remainder gamma phase N n
              (sqrtShiftWeight N n • e)) =
      exactMap (N + n + 1)
          (periodicEulerShadowReference gamma phase N n + e) -
        periodicEulerShadowReference gamma phase N (n + 1) := by
  let k : ℝ := ((N + n : ℕ) : ℝ)
  let m : ℝ := ((N + n + 1 : ℕ) : ℝ)
  let z := periodicEulerShadowReference gamma phase N n
  let zNext := periodicEulerShadowReference gamma phase N (n + 1)
  have hk : 0 < k := by dsimp [k]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hs : sqrtShiftWeight N n ≠ 0 := sqrtShiftWeight_ne N hN n
  have hscale :
      (sqrtShiftWeight N n)⁻¹ • (sqrtShiftWeight N n • e) = e := by
    rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
  rw [hexact (N + n + 1) (by omega) (z + e)]
  change shiftedEulerOperatorStep J N n e + k⁻¹ •
        periodicEulerShadowLinearPerturbation G J gamma phase N n e +
      (k ^ 2)⁻¹ •
        (periodicEulerShadowQuadratic G gamma phase N n
            (sqrtShiftWeight N n • e) +
          periodicEulerShadowRemainder G remainder gamma phase N n
            (sqrtShiftWeight N n • e)) =
    z + e + m⁻¹ • G (z + e) + (m ^ 2)⁻¹ • remainder (N + n + 1) (z + e) -
      zNext
  simp only [periodicEulerShadowLinearPerturbation,
    periodicEulerShadowQuadratic, periodicEulerShadowRemainder,
    stateQuadraticRemainder, shiftedEulerOperatorStep,
    shiftedEulerDenominator, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply]
  simp only [z, zNext]
  rw [show (((N + n : ℕ) : ℝ)) = k by rfl,
    show (((N + n + 1 : ℕ) : ℝ)) = m by rfl]
  rw [hscale]
  simp only [smul_add, smul_sub, smul_smul, one_div]
  have hk₁ : k⁻¹ * (k / m) = m⁻¹ := by
    field_simp [ne_of_gt hk, ne_of_gt hm]
  have hk₂ : (k ^ 2)⁻¹ * (k ^ 2 / m) = m⁻¹ := by
    field_simp [ne_of_gt hk, ne_of_gt hm]
  have hk₃ : (k ^ 2)⁻¹ * k ^ 2 = 1 := by
    field_simp [ne_of_gt hk]
  have hk₄ : (k ^ 2)⁻¹ * (k ^ 2 / m ^ 2) = (m ^ 2)⁻¹ := by
    field_simp [ne_of_gt hk, ne_of_gt hm]
  rw [hk₁, hk₂, hk₃, hk₄]
  simp only [one_smul]
  field_simp [ne_of_gt hk, ne_of_gt hm]
  module

/-- A solution of the expanded normalized recurrence is an exact orbit of
the nonautonomous maps. -/
theorem periodicEulerShadow_recurrence_implies_exact_orbit
    (G : E → E) (J : E →L[ℝ] E)
    (exactMap : ℕ → E → E) (remainder : ℕ → E → E)
    (hexact : ∀ m : ℕ, 1 ≤ m → ∀ z : E,
      exactMap m z = z + (m : ℝ)⁻¹ • G z +
        ((m : ℝ) ^ 2)⁻¹ • remainder m z)
    (gamma : ℝ → E) (phase : ℝ) (N : ℕ) (hN : 1 ≤ N)
    (error : ℕ → E)
    (hrec : ∀ n,
      error (n + 1) =
        shiftedEulerOperatorStep J N n (error n) +
          (((N + n : ℕ) : ℝ))⁻¹ •
            periodicEulerShadowLinearPerturbation G J gamma phase N n
              (error n) +
          ((((N + n : ℕ) : ℝ) ^ 2))⁻¹ •
            (periodicEulerShadowQuadratic G gamma phase N n
                (sqrtShiftWeight N n • error n) +
              periodicEulerShadowRemainder G remainder gamma phase N n
                (sqrtShiftWeight N n • error n))) :
    ∀ n,
      exactMap (N + n + 1)
          (periodicEulerShadowReference gamma phase N n + error n) =
        periodicEulerShadowReference gamma phase N (n + 1) +
          error (n + 1) := by
  intro n
  rw [hrec n]
  have hforcing := periodicEulerShadowForcing_eq_exactMap_sub_reference
    G J exactMap remainder hexact gamma phase N n hN (error n)
  rw [hforcing]
  abel

end

end ProofProject
