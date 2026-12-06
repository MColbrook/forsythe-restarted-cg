module

public import ProofProject.SpectralDisplacedActualNeighborhood

@[expose] public section


/-!
# Actual successor equilibrium on the displaced critical neighborhood

The local branch identifications and exact tangent-rate cancellation transport
the normalized critical equation to the successor on
a full neighborhood of the Hopf-selected parameter.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 4000000

theorem SpectralDisplacedAnalyticFullRootGerm.normalizedNormal_eq_actual_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    ∀ᶠ q in nhds point.parameter, ∀ g : Fin 2,
      spectralParametricNormalizedNormalCoeff source
          ((q, germ.recovery q), point.epsilon) g =
        -point.epsilon * scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
          germ.externalRoot q (germ.recovery q) g := by
  have hext : ∀ᶠ q in nhds point.parameter, ∀ g,
      germ.externalRoot q g =
        spectralParametricExternalRoot source
          (q, point.epsilon) g := by
    rw [Filter.eventually_all]
    intro g
    exact germ.externalRoot_eventuallyEq_parametric g
  filter_upwards [hext] with q hext
  intro g
  have h := spectralParametricNormalizedNormalCoeff_eq_elevated
    source q (germ.recovery q) point.epsilon g
      point.epsilon_pos.ne' (by linarith [point.epsilon_pos])
  calc
    _ = -point.epsilon * scalarHopfNormalCoeff
        (fun q' ↦ oneStepElevatedP point.epsilon⁻¹ (source.P q'))
        (fun q' ↦ oneStepElevatedQ point.epsilon⁻¹ (source.Q q'))
        (fun q' g' ↦ spectralParametricExternalRoot source
          (q', point.epsilon) g') q (germ.recovery q) g := h
    _ = _ := by
      unfold scalarHopfNormalCoeff
      dsimp [SpectralDisplacedAnalyticFullRootGerm.elevatedP,
        SpectralDisplacedAnalyticFullRootGerm.elevatedQ]
      rw [← hext g]

/-- Both successor balance equations hold locally along the exact
normalized critical branch. -/
theorem SpectralDisplacedAnalyticFullRootGerm.actual_balances_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    ∀ᶠ q in nhds point.parameter,
      (∑ g : Fin 2, germ.amplitude q g *
          scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
            germ.externalRoot q (germ.recovery q) g = 0) ∧
      (∀ h : Fin 2, ∑ g : Fin 2, germ.amplitude q g *
          scalarHopfDApply source.restart_succ_ge_two germ.coreRoot
            germ.externalRoot germ.elevatedC0 q h
            (germ.tangent q (germ.recovery q) g) = 2) := by
  let qe : ℝ → ℝ × ℝ := fun q ↦ (q, point.epsilon)
  have hqe : Tendsto qe (nhds point.parameter)
      (nhds (point.parameter, point.epsilon)) :=
    continuousAt_id.tendsto.prodMk_nhds continuousAt_const
  have hcritical := hqe.eventually point.critical_zero_eventually
  filter_upwards [hcritical, germ.normalizedNormal_eq_actual_eventually,
    germ.normalizedRate_eq_actual_eventually] with q hcritical hnormal hrate
  have hnormalZero := congrFun hcritical (0 : Fin 3)
  change (∑ g : Fin 2, germ.amplitude q g *
      spectralParametricNormalizedNormalCoeff source
        ((q, germ.recovery q), point.epsilon) g) = 0 at hnormalZero
  rw [Fin.sum_univ_two, hnormal 0, hnormal 1] at hnormalZero
  have hactualNormal : ∑ g : Fin 2, germ.amplitude q g *
      scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
        germ.externalRoot q (germ.recovery q) g = 0 := by
    rw [Fin.sum_univ_two]
    have hepsilon := point.epsilon_pos.ne'
    apply (mul_eq_zero.mp ?_).resolve_left hepsilon
    calc
      point.epsilon *
          (germ.amplitude q 0 *
              scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
                germ.externalRoot q (germ.recovery q) 0 +
            germ.amplitude q 1 *
              scalarHopfNormalCoeff germ.elevatedP germ.elevatedQ
                germ.externalRoot q (germ.recovery q) 1) =
        -(germ.amplitude q 0 *
            (-point.epsilon * scalarHopfNormalCoeff germ.elevatedP
              germ.elevatedQ germ.externalRoot q (germ.recovery q) 0) +
          germ.amplitude q 1 *
            (-point.epsilon * scalarHopfNormalCoeff germ.elevatedP
              germ.elevatedQ germ.externalRoot q (germ.recovery q) 1)) := by
          ring
      _ = 0 := by rw [hnormalZero]; simp
  refine ⟨hactualNormal, ?_⟩
  intro h
  fin_cases h
  · have hzero := congrFun hcritical (1 : Fin 3)
    change (∑ g : Fin 2, germ.amplitude q g *
        (spectralParametricNormalizedTangentJetCarrier source).rate
          ((q, germ.recovery q), point.epsilon) 0 g) - 2 = 0 at hzero
    simp_rw [hrate (0 : Fin 2)] at hzero
    exact sub_eq_zero.mp hzero
  · have hzero := congrFun hcritical (2 : Fin 3)
    change (∑ g : Fin 2, germ.amplitude q g *
        (spectralParametricNormalizedTangentJetCarrier source).rate
          ((q, germ.recovery q), point.epsilon) 1 g) - 2 = 0 at hzero
    simp_rw [hrate (1 : Fin 2)] at hzero
    exact sub_eq_zero.mp hzero

/-- For arbitrary supplied quadratic coefficients, the exact actual
successor leading field vanishes along its equilibrium section locally. -/
theorem SpectralDisplacedAnalyticFullRootGerm.leadingField_equilibrium_eventually
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point)
    (beta : ℝ × ℝ → ℝ)
    (qTwo : ℝ × ℝ → Fin ((r + 1) - 1) → ℝ) :
    ∀ᶠ q in nhds point.parameter,
      scalarHopfLeadingField source.restart_succ_ge_two germ.elevatedP
          germ.elevatedQ germ.elevatedC0 (germ.leadingGerm beta qTwo)
          (q, (germ.leadingGerm beta qTwo).equilibrium
            source.restart_succ_ge_two q) = 0 := by
  filter_upwards [germ.actual_balances_eventually] with q hbalance
  exact scalarHopfLeadingField_equilibrium_of_balances
    source.restart_succ_ge_two germ.elevatedP germ.elevatedQ
      germ.elevatedC0 q (germ.leadingGerm beta qTwo)
      hbalance.1 hbalance.2

end

end ProofProject
