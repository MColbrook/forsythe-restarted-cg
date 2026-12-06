module

public import ProofProject.SixNodeCompletionSignedEndpointForwardTail

@[expose] public section


/-!
# Returned-normal recurrence from the four signed endpoint germs

This retains the coefficient sequences behind boundary estimates instead of
forgetting them after proving cone forward-invariance. In particular, the
linear returned-normal coefficients tend to one, which is the extra input
needed by the geometric-error neutral-free argument.
-/

namespace ProofProject

noncomputable section

open Filter

namespace SixNodePseudoOrbitFactorSequenceData

private theorem tendsto_sampled_pointwiseSignedEndpointGerm
    {X : Type*} [TopologicalSpace X]
    (chart : ℕ → SixNodeSignedEndpointChartIndex)
    (point : ℕ → X)
    (center : SixNodeSignedEndpointChartIndex → X)
    (hpoint : ∀ j, Tendsto
      (fun n ↦ if chart n = j then point n else center j)
      atTop (nhds (center j)))
    (f : SixNodeSignedEndpointChartIndex → X → ℝ)
    (hf : ∀ j, ContinuousAt (f j) (center j))
    (hcenter : ∀ j, f j (center j) = 1) :
    Tendsto (fun n ↦ f (chart n) (point n)) atTop (nhds 1) := by
  rw [tendsto_def]
  intro s hs
  apply eventually_pointwiseSignedEndpointGerm_property_of_masked_tendsto
    chart point center hpoint (fun j x ↦ f j x ∈ s)
  intro j
  have ht : Tendsto (f j) (nhds (center j)) (nhds 1) := by
    simpa only [hcenter j] using (hf j).tendsto
  exact ht.eventually hs

/-- Four continuous signed returned-normal germs, with identity linear jet
at their centres and positive square forcing, give an exact nonnegative
returned-normal recurrence after one finite shift.  Both selected multiplier
sequences tend to one even if the endpoint chart changes infinitely often. -/
theorem
    exists_shift_nonnegativeReturnedNormalRecurrence_of_pointwiseSignedEndpointGerms
    {X : Type*} [TopologicalSpace X]
    {lam : Fin 6 → ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (chart : ℕ → SixNodeSignedEndpointChartIndex)
    (point : ℕ → X)
    (center : SixNodeSignedEndpointChartIndex → X)
    (hpoint : ∀ j, Tendsto
      (fun n ↦ if chart n = j then point n else center j)
      atTop (nhds (center j)))
    (lowerMultiplier upperMultiplier lowerForcing upperForcing :
      SixNodeSignedEndpointChartIndex → X → ℝ)
    (hlowerMultiplierContinuous : ∀ j,
      ContinuousAt (lowerMultiplier j) (center j))
    (hupperMultiplierContinuous : ∀ j,
      ContinuousAt (upperMultiplier j) (center j))
    (hlowerForcingContinuous : ∀ j,
      ContinuousAt (lowerForcing j) (center j))
    (hupperForcingContinuous : ∀ j,
      ContinuousAt (upperForcing j) (center j))
    (hlowerMultiplierCenter : ∀ j,
      lowerMultiplier j (center j) = 1)
    (hupperMultiplierCenter : ∀ j,
      upperMultiplier j (center j) = 1)
    (hlowerForcingPos : ∀ j, 0 < lowerForcing j (center j))
    (hupperForcingPos : ∀ j, 0 < upperForcing j (center j))
    (hlowerReturn : ∀ᶠ n in atTop,
      data.lowerReturnedNormal n =
        data.lowerIncomingNormal n *
            lowerMultiplier (chart n) (point n) +
          sixNodeUpperRootGapWeight lam (sigma n) *
            data.upperIncomingNormal n ^ 2 *
              lowerForcing (chart n) (point n))
    (hupperReturn : ∀ᶠ n in atTop,
      data.upperReturnedNormal n =
        data.upperIncomingNormal n *
            upperMultiplier (chart n) (point n) +
          sixNodeLowerRootGapWeight lam (rho n) *
            data.lowerIncomingNormal n ^ 2 *
              upperForcing (chart n) (point n)) :
    ∃ N : ℕ, ∃ recurrence :
        NonnegativeReturnedNormalRecurrence (data.shift N),
      Tendsto recurrence.multiplierRho atTop (nhds 1) ∧
        Tendsto recurrence.multiplierSigma atTop (nhds 1) := by
  have hlowerMultiplierTail : ∀ᶠ n in atTop,
      0 ≤ lowerMultiplier (chart n) (point n) := by
    have hlocal (j : SixNodeSignedEndpointChartIndex) :
        ∀ᶠ x in nhds (center j), 0 < lowerMultiplier j x :=
      hlowerMultiplierContinuous j
        (eventually_gt_nhds (by rw [hlowerMultiplierCenter j]; norm_num))
    exact
      (eventually_pointwiseSignedEndpointGerm_property_of_masked_tendsto
        chart point center hpoint
          (fun j x ↦ 0 < lowerMultiplier j x) hlocal).mono
        fun _ h ↦ h.le
  have hupperMultiplierTail : ∀ᶠ n in atTop,
      0 ≤ upperMultiplier (chart n) (point n) := by
    have hlocal (j : SixNodeSignedEndpointChartIndex) :
        ∀ᶠ x in nhds (center j), 0 < upperMultiplier j x :=
      hupperMultiplierContinuous j
        (eventually_gt_nhds (by rw [hupperMultiplierCenter j]; norm_num))
    exact
      (eventually_pointwiseSignedEndpointGerm_property_of_masked_tendsto
        chart point center hpoint
          (fun j x ↦ 0 < upperMultiplier j x) hlocal).mono
        fun _ h ↦ h.le
  have hlowerForcingTail : ∀ᶠ n in atTop,
      0 ≤ lowerForcing (chart n) (point n) := by
    have hlocal (j : SixNodeSignedEndpointChartIndex) :
        ∀ᶠ x in nhds (center j), 0 < lowerForcing j x :=
      hlowerForcingContinuous j
        (eventually_gt_nhds (hlowerForcingPos j))
    exact
      (eventually_pointwiseSignedEndpointGerm_property_of_masked_tendsto
        chart point center hpoint
          (fun j x ↦ 0 < lowerForcing j x) hlocal).mono
        fun _ h ↦ h.le
  have hupperForcingTail : ∀ᶠ n in atTop,
      0 ≤ upperForcing (chart n) (point n) := by
    have hlocal (j : SixNodeSignedEndpointChartIndex) :
        ∀ᶠ x in nhds (center j), 0 < upperForcing j x :=
      hupperForcingContinuous j
        (eventually_gt_nhds (hupperForcingPos j))
    exact
      (eventually_pointwiseSignedEndpointGerm_property_of_masked_tendsto
        chart point center hpoint
          (fun j x ↦ 0 < upperForcing j x) hlocal).mono
        fun _ h ↦ h.le
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlowerReturn.and (hupperReturn.and
      (hlowerMultiplierTail.and (hupperMultiplierTail.and
        (hlowerForcingTail.and hupperForcingTail)))))
  let recurrence : NonnegativeReturnedNormalRecurrence (data.shift N) := {
    multiplierRho := fun n ↦
      lowerMultiplier (chart (N + n)) (point (N + n))
    multiplierSigma := fun n ↦
      upperMultiplier (chart (N + n)) (point (N + n))
    forcingCoeffRho := fun n ↦
      lowerForcing (chart (N + n)) (point (N + n))
    forcingCoeffSigma := fun n ↦
      upperForcing (chart (N + n)) (point (N + n))
    multiplierRho_nonneg := fun n ↦
      (hN (N + n) (Nat.le_add_right N n)).2.2.1
    multiplierSigma_nonneg := fun n ↦
      (hN (N + n) (Nat.le_add_right N n)).2.2.2.1
    forcingCoeffRho_nonneg := fun n ↦
      (hN (N + n) (Nat.le_add_right N n)).2.2.2.2.1
    forcingCoeffSigma_nonneg := fun n ↦
      (hN (N + n) (Nat.le_add_right N n)).2.2.2.2.2
    lower_returned_recurrence := fun n ↦ by
      have h := (hN (N + n) (Nat.le_add_right N n)).1
      simpa only [shift_lowerReturnedNormal, shift_lowerIncomingNormal,
        shift_upperIncomingNormal, mul_comm] using h
    upper_returned_recurrence := fun n ↦ by
      have h := (hN (N + n) (Nat.le_add_right N n)).2.1
      simpa only [shift_upperReturnedNormal, shift_upperIncomingNormal,
        shift_lowerIncomingNormal, mul_comm] using h }
  have hlowerTendsto : Tendsto
      (fun n ↦ lowerMultiplier (chart n) (point n)) atTop (nhds 1) :=
    tendsto_sampled_pointwiseSignedEndpointGerm
      chart point center hpoint lowerMultiplier
        hlowerMultiplierContinuous hlowerMultiplierCenter
  have hupperTendsto : Tendsto
      (fun n ↦ upperMultiplier (chart n) (point n)) atTop (nhds 1) :=
    tendsto_sampled_pointwiseSignedEndpointGerm
      chart point center hpoint upperMultiplier
        hupperMultiplierContinuous hupperMultiplierCenter
  refine ⟨N, recurrence, ?_, ?_⟩
  · have h := hlowerTendsto.comp (tendsto_add_atTop_nat N)
    simpa only [recurrence, Function.comp_def, Nat.add_comm] using h
  · have h := hupperTendsto.comp (tendsto_add_atTop_nat N)
    simpa only [recurrence, Function.comp_def, Nat.add_comm] using h

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
