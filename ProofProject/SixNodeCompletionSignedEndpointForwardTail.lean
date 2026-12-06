module

public import ProofProject.SixNodeCompletionCompactMovingTwoFaceFamily

@[expose] public section


/-!
# Returned-normal forward control from finite signed germs

The signed root-increment division and the returned-normal one-crossing
division are distinct pieces of the boundary estimates. This module gives the smallest common
tail adapter for the latter. Four chartwise continuous returned-normal
germs, positive at their masked limits, turn their exact sampled
decompositions into the two eventual forward implications used by the
completion conormal argument.

No new chart data are introduced: the statement uses the same finite signed
endpoint index, sampled points, and masked convergence as the existing
pointwise root-increment normal-form constructor.
-/

namespace ProofProject

noncomputable section

open Filter

namespace SixNodePseudoOrbitFactorSequenceData

/-- An eventual statement on a shifted natural-number tail is an eventual
statement on the original sequence.  This is the finite-prefix direction
needed when a normal form is constructed only after a further shift. -/
private theorem eventually_of_eventually_add_left
    {P : ℕ → Prop} {N : ℕ}
    (hP : ∀ᶠ n in atTop, P (N + n)) :
    ∀ᶠ n in atTop, P n := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hP
  refine eventually_atTop.mpr ⟨N + K, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : N ≤ n)
  exact hK m (by omega)

/-- Positive returned-normal coefficients in the four pointwise signed
germs give the two eventual forward implications. The exact equations are
the sampled forms of the boundary estimates.

The strict positivity assumptions are required only at the four germ
centres; masked convergence and continuity supply positivity on the actual
tail, even if the selected endpoint chart changes infinitely often. -/
theorem
    eventually_returnedNormal_forward_of_pointwiseSignedEndpointGerms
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
    (hlowerMultiplierPos : ∀ j, 0 < lowerMultiplier j (center j))
    (hupperMultiplierPos : ∀ j, 0 < upperMultiplier j (center j))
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
    (∀ᶠ n in atTop, 0 ≤ data.lowerIncomingNormal n →
        0 ≤ data.lowerReturnedNormal n) ∧
      ∀ᶠ n in atTop, 0 ≤ data.upperIncomingNormal n →
        0 ≤ data.upperReturnedNormal n := by
  have hlowerMultiplierLocal (j : SixNodeSignedEndpointChartIndex) :
      ∀ᶠ x in nhds (center j), 0 < lowerMultiplier j x :=
    hlowerMultiplierContinuous j
      (eventually_gt_nhds (hlowerMultiplierPos j))
  have hupperMultiplierLocal (j : SixNodeSignedEndpointChartIndex) :
      ∀ᶠ x in nhds (center j), 0 < upperMultiplier j x :=
    hupperMultiplierContinuous j
      (eventually_gt_nhds (hupperMultiplierPos j))
  have hlowerForcingLocal (j : SixNodeSignedEndpointChartIndex) :
      ∀ᶠ x in nhds (center j), 0 < lowerForcing j x :=
    hlowerForcingContinuous j
      (eventually_gt_nhds (hlowerForcingPos j))
  have hupperForcingLocal (j : SixNodeSignedEndpointChartIndex) :
      ∀ᶠ x in nhds (center j), 0 < upperForcing j x :=
    hupperForcingContinuous j
      (eventually_gt_nhds (hupperForcingPos j))
  have hlowerMultiplierTail : ∀ᶠ n in atTop,
      0 < lowerMultiplier (chart n) (point n) :=
    eventually_pointwiseSignedEndpointGerm_property_of_masked_tendsto
      chart point center hpoint
        (fun j x ↦ 0 < lowerMultiplier j x) hlowerMultiplierLocal
  have hupperMultiplierTail : ∀ᶠ n in atTop,
      0 < upperMultiplier (chart n) (point n) :=
    eventually_pointwiseSignedEndpointGerm_property_of_masked_tendsto
      chart point center hpoint
        (fun j x ↦ 0 < upperMultiplier j x) hupperMultiplierLocal
  have hlowerForcingTail : ∀ᶠ n in atTop,
      0 < lowerForcing (chart n) (point n) :=
    eventually_pointwiseSignedEndpointGerm_property_of_masked_tendsto
      chart point center hpoint
        (fun j x ↦ 0 < lowerForcing j x) hlowerForcingLocal
  have hupperForcingTail : ∀ᶠ n in atTop,
      0 < upperForcing (chart n) (point n) :=
    eventually_pointwiseSignedEndpointGerm_property_of_masked_tendsto
      chart point center hpoint
        (fun j x ↦ 0 < upperForcing j x) hupperForcingLocal
  constructor
  · filter_upwards [hlowerReturn, hlowerMultiplierTail,
      hlowerForcingTail] with n hreturn hmult hforce
    intro hincoming
    rw [hreturn]
    exact add_nonneg (mul_nonneg hincoming hmult.le)
      (mul_nonneg
        (mul_nonneg
          (sixNodeUpperRootGapWeight_pos (data.root0 n).2.2).le
          (sq_nonneg _))
        hforce.le)
  · filter_upwards [hupperReturn, hupperMultiplierTail,
      hupperForcingTail] with n hreturn hmult hforce
    intro hincoming
    rw [hreturn]
    exact add_nonneg (mul_nonneg hincoming hmult.le)
      (mul_nonneg
        (mul_nonneg
          (sixNodeLowerRootGapWeight_pos (data.root0 n).2.1).le
          (sq_nonneg _))
        hforce.le)

/-- Pair an constructed signed root-increment normal form with the
returned-normal germs, and express both forward implications
on that same shifted factor tail. This is the exact package consumed by a
tail-local card-six one-crossing assembly. -/
theorem
    exists_shift_uniformCurrentReturnRootNormalForm_and_eventually_forward_of_pointwiseSignedEndpointGerms
    {X : Type*} [TopologicalSpace X]
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (huniform : ∃ N : ℕ, Nonempty
      (UniformCurrentReturnRootNormalForm hord (data.shift N)))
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
    (hlowerMultiplierPos : ∀ j, 0 < lowerMultiplier j (center j))
    (hupperMultiplierPos : ∀ j, 0 < upperMultiplier j (center j))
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
    ∃ N : ℕ,
      Nonempty (UniformCurrentReturnRootNormalForm hord (data.shift N)) ∧
      (∀ᶠ n in atTop,
        0 ≤ (data.shift N).lowerIncomingNormal n →
          0 ≤ (data.shift N).lowerReturnedNormal n) ∧
      ∀ᶠ n in atTop,
        0 ≤ (data.shift N).upperIncomingNormal n →
          0 ≤ (data.shift N).upperReturnedNormal n := by
  obtain ⟨hlowerForward, hupperForward⟩ :=
    data.eventually_returnedNormal_forward_of_pointwiseSignedEndpointGerms
      chart point center hpoint
      lowerMultiplier upperMultiplier lowerForcing upperForcing
      hlowerMultiplierContinuous hupperMultiplierContinuous
      hlowerForcingContinuous hupperForcingContinuous
      hlowerMultiplierPos hupperMultiplierPos
      hlowerForcingPos hupperForcingPos hlowerReturn hupperReturn
  obtain ⟨N, hN⟩ := huniform
  refine ⟨N, hN, ?_, ?_⟩
  · have hshift := (tendsto_add_atTop_nat N).eventually hlowerForward
    simpa only [shift_lowerIncomingNormal, shift_lowerReturnedNormal,
      Nat.add_comm] using hshift
  · have hshift := (tendsto_add_atTop_nat N).eventually hupperForward
    simpa only [shift_upperIncomingNormal, shift_upperReturnedNormal,
      Nat.add_comm] using hshift

/-- Forget the finite prefix in the forward part of a joint shifted tail
package.  The normal form remains attached to its construction shift, while
the two forward implications are returned in precisely the unshifted
eventual form consumed by the completion case splitter. -/
theorem
    exists_shift_uniformCurrentReturnRootNormalForm_and_original_eventually_forward_of_shifted
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hjoint : ∃ N : ℕ,
      Nonempty (UniformCurrentReturnRootNormalForm hord (data.shift N)) ∧
      (∀ᶠ n in atTop,
        0 ≤ (data.shift N).lowerIncomingNormal n →
          0 ≤ (data.shift N).lowerReturnedNormal n) ∧
      ∀ᶠ n in atTop,
        0 ≤ (data.shift N).upperIncomingNormal n →
          0 ≤ (data.shift N).upperReturnedNormal n) :
    ∃ N : ℕ,
      Nonempty (UniformCurrentReturnRootNormalForm hord (data.shift N)) ∧
      (∀ᶠ n in atTop,
        0 ≤ data.lowerIncomingNormal n →
          0 ≤ data.lowerReturnedNormal n) ∧
      ∀ᶠ n in atTop,
        0 ≤ data.upperIncomingNormal n →
          0 ≤ data.upperReturnedNormal n := by
  obtain ⟨N, huniform, hlower, hupper⟩ := hjoint
  refine ⟨N, huniform, ?_, ?_⟩
  · apply eventually_of_eventually_add_left (N := N)
    simpa only [shift_lowerIncomingNormal, shift_lowerReturnedNormal] using
      hlower
  · apply eventually_of_eventually_add_left (N := N)
    simpa only [shift_upperIncomingNormal, shift_upperReturnedNormal] using
      hupper

/-- Pointwise returned-normal germs and a signed root normal form yield the
three outputs expected by the current completion case splitter: a uniform
normal form on one tail and both forward implications on the original
factor sequence. -/
theorem
    exists_shift_uniformCurrentReturnRootNormalForm_and_original_eventually_forward_of_pointwiseSignedEndpointGerms
    {X : Type*} [TopologicalSpace X]
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (huniform : ∃ N : ℕ, Nonempty
      (UniformCurrentReturnRootNormalForm hord (data.shift N)))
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
    (hlowerMultiplierPos : ∀ j, 0 < lowerMultiplier j (center j))
    (hupperMultiplierPos : ∀ j, 0 < upperMultiplier j (center j))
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
    ∃ N : ℕ,
      Nonempty (UniformCurrentReturnRootNormalForm hord (data.shift N)) ∧
      (∀ᶠ n in atTop,
        0 ≤ data.lowerIncomingNormal n →
          0 ≤ data.lowerReturnedNormal n) ∧
      ∀ᶠ n in atTop,
        0 ≤ data.upperIncomingNormal n →
          0 ≤ data.upperReturnedNormal n := by
  apply
    data.exists_shift_uniformCurrentReturnRootNormalForm_and_original_eventually_forward_of_shifted
      hord
  exact
    data.exists_shift_uniformCurrentReturnRootNormalForm_and_eventually_forward_of_pointwiseSignedEndpointGerms
      hord huniform chart point center hpoint
      lowerMultiplier upperMultiplier lowerForcing upperForcing
      hlowerMultiplierContinuous hupperMultiplierContinuous
      hlowerForcingContinuous hupperForcingContinuous
      hlowerMultiplierPos hupperMultiplierPos
      hlowerForcingPos hupperForcingPos hlowerReturn hupperReturn

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
