module

public import ProofProject.SpectralDisplacedActualTangentRate

@[expose] public section


namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

/-!
# Actual successor critical equilibrium at the displaced Hopf point

The normalized positive-elevation critical equations are expressed in a
projective inverse-distance chart. The exact normal and tangent-rate scale
identities cancel at positive scale, yielding the successor balances
and hence the exact equilibrium equation for any supplied quadratic
coefficients.
-/

theorem scalarHopfLeadingField_equilibrium_of_balances
    {r : ℕ} (hr : 2 ≤ r) (P Q : ℝ → ℝ[X]) (C0 q : ℝ)
    (germ : ScalarHopfLeadingGerm r)
    (hnormal : ∑ g : Fin 2, germ.amplitude q g *
      scalarHopfNormalCoeff P Q germ.externalRoot q (germ.recovery q) g = 0)
    (hrate : ∀ h : Fin 2, ∑ g : Fin 2, germ.amplitude q g *
      scalarHopfDApply hr germ.coreRoot germ.externalRoot C0 q h
        (germ.tangent q (germ.recovery q) g) = 2) :
    scalarHopfLeadingField hr P Q C0 germ
        (q, germ.equilibrium hr q) = 0 := by
  unfold scalarHopfLeadingField ScalarHopfLeadingGerm.equilibrium
  simp only [scalarHopfStateA_stateJoin, scalarHopfStateU_stateJoin,
    scalarHopfStateB_stateJoin, scalarHopfStatePhi_stateJoin,
    Pi.zero_apply, Real.exp_zero, mul_one, mul_zero,
    zero_pow (by norm_num : (2 : ℕ) ≠ 0), add_zero, zero_add]
  rw [hnormal]
  simp only [scalarHopfStateJoin]
  apply _root_.funext
  intro i
  simp only [Pi.zero_apply, Function.comp_apply]
  let i' : Fin (2 + ((r - 1) + 2)) :=
    Fin.cast (by omega : r + 3 = 2 + ((r - 1) + 2)) i
  change Fin.append ![0, 0]
      (Fin.append
        (fun j ↦ germ.criticalB q j +
          ∑ x, germ.amplitude q x * germ.tangent q (germ.recovery q) x j)
        (fun h ↦ 2 + scalarHopfDApply hr germ.coreRoot
          germ.externalRoot C0 q h (germ.criticalB q))) i' = 0
  induction i' using Fin.addCases with
  | left i =>
      fin_cases i <;> simp
  | right i =>
      induction i using Fin.addCases with
      | left j =>
          simp [ScalarHopfLeadingGerm.criticalB, Fin.sum_univ_two]
      | right h =>
          simp only [Fin.append_right, Fin.natAdd_eq_addNat,
            Pi.zero_apply]
          rw [scalarHopfDApply_criticalB]
          have hh := hrate h
          linarith

def SpectralDisplacedAnalyticFullRootGerm.leadingGerm
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ) :
    ScalarHopfLeadingGerm (r + 1) where
  coreRoot := germ.coreRoot
  externalRoot := germ.externalRoot
  recovery := germ.recovery
  amplitude := germ.amplitude
  tangent := germ.tangent
  beta := beta
  qTwo := qTwo

theorem SpectralDisplacedAnalyticFullRootGerm.normalizedNormal_eq_actual
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (g : Fin 2) :
    spectralParametricNormalizedNormalCoeff source
        ((point.parameter, germ.recovery point.parameter), point.epsilon) g =
      -point.epsilon * scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
        germ.externalRoot point.parameter (germ.recovery point.parameter) g := by
  have h := spectralParametricNormalizedNormalCoeff_eq_elevated
    source point.parameter (germ.recovery point.parameter) point.epsilon g
      point.epsilon_pos.ne' (by linarith [point.epsilon_pos])
  calc
    _ = -point.epsilon * scalarHopfNormalCoeff
        (fun q' ↦ oneStepElevatedP point.epsilon⁻¹ (source.P q'))
        (fun q' ↦ oneStepElevatedQ point.epsilon⁻¹ (source.Q q'))
        (fun q' g' ↦ spectralParametricExternalRoot source
          (q', point.epsilon) g') point.parameter
          (germ.recovery point.parameter) g := h
    _ = _ := by
      unfold scalarHopfNormalCoeff
      dsimp [SpectralDisplacedAnalyticFullRootGerm.elevatedP,
        SpectralDisplacedAnalyticFullRootGerm.elevatedQ]
      rw [congrFun germ.externalRoot_at_parameter g]

theorem SpectralDisplacedAnalyticFullRootGerm.actual_normalBalance
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    ∑ g : Fin 2, germ.amplitude point.parameter g *
      scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ germ.externalRoot
        point.parameter (germ.recovery point.parameter) g = 0 := by
  have hzero := congrFun point.critical_zero (0 : Fin 3)
  change (∑ g : Fin 2, germ.amplitude point.parameter g *
      spectralParametricNormalizedNormalCoeff source
        ((point.parameter, germ.recovery point.parameter), point.epsilon) g) = 0
    at hzero
  rw [Fin.sum_univ_two,
    germ.normalizedNormal_eq_actual (0 : Fin 2),
    germ.normalizedNormal_eq_actual (1 : Fin 2)] at hzero
  change germ.amplitude point.parameter 0 *
      (-point.epsilon * scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
        germ.externalRoot point.parameter (germ.recovery point.parameter) 0) +
    germ.amplitude point.parameter 1 *
      (-point.epsilon * scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
        germ.externalRoot point.parameter (germ.recovery point.parameter) 1) = 0
      at hzero
  rw [Fin.sum_univ_two]
  have hepsilon := point.epsilon_pos.ne'
  apply (mul_eq_zero.mp ?_).resolve_left hepsilon
  calc
    point.epsilon *
        (germ.amplitude point.parameter 0 *
            scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
              germ.externalRoot point.parameter
                (germ.recovery point.parameter) 0 +
          germ.amplitude point.parameter 1 *
            scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
              germ.externalRoot point.parameter
                (germ.recovery point.parameter) 1) =
      -(germ.amplitude point.parameter 0 *
          (-point.epsilon * scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
            germ.externalRoot point.parameter
              (germ.recovery point.parameter) 0) +
        germ.amplitude point.parameter 1 *
          (-point.epsilon * scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
            germ.externalRoot point.parameter
              (germ.recovery point.parameter) 1)) := by ring
    _ = 0 := by rw [hzero]; simp

theorem SpectralDisplacedAnalyticFullRootGerm.actual_rateBalance
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (h : Fin 2) :
    ∑ g : Fin 2, germ.amplitude point.parameter g *
      scalarHopfDApply source.restart_succ_ge_two germ.coreRoot
        germ.externalRoot germ.elevatedC0 point.parameter h
        (germ.tangent point.parameter (germ.recovery point.parameter) g) = 2 := by
  fin_cases h
  · have hzero := congrFun point.critical_zero (1 : Fin 3)
    change (∑ g : Fin 2, germ.amplitude point.parameter g *
        (spectralParametricNormalizedTangentJetCarrier source).rate
          ((point.parameter, germ.recovery point.parameter), point.epsilon)
            0 g) - 2 = 0 at hzero
    simp_rw [germ.normalizedRate_eq_actual (0 : Fin 2)] at hzero
    simpa [SpectralDisplacedAnalyticFullRootGerm.amplitude,
      SpectralDisplacedAnalyticFullRootGerm.recovery] using
        sub_eq_zero.mp hzero
  · have hzero := congrFun point.critical_zero (2 : Fin 3)
    change (∑ g : Fin 2, germ.amplitude point.parameter g *
        (spectralParametricNormalizedTangentJetCarrier source).rate
          ((point.parameter, germ.recovery point.parameter), point.epsilon)
            1 g) - 2 = 0 at hzero
    simp_rw [germ.normalizedRate_eq_actual (1 : Fin 2)] at hzero
    simpa [SpectralDisplacedAnalyticFullRootGerm.amplitude,
      SpectralDisplacedAnalyticFullRootGerm.recovery] using
        sub_eq_zero.mp hzero

theorem SpectralDisplacedAnalyticFullRootGerm.leadingField_equilibrium
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ) :
    scalarHopfLeadingField source.restart_succ_ge_two germ.elevatedP
        germ.elevatedQ germ.elevatedC0 (germ.leadingGerm beta qTwo)
        (point.parameter,
          (germ.leadingGerm beta qTwo).equilibrium
            source.restart_succ_ge_two point.parameter) = 0 := by
  apply scalarHopfLeadingField_equilibrium_of_balances
  · exact germ.actual_normalBalance
  · exact germ.actual_rateBalance

end

end ProofProject
