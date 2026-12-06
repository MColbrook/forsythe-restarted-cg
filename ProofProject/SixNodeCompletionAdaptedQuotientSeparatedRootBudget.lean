module

public import ProofProject.SixNodeCompletionAdaptedQuotientDynamicSourceProduct
public import ProofProject.SixNodeCompletionDynamicSamplerClosure
public import ProofProject.SixNodeCompletionNeutralFreeActualClosure
public import ProofProject.SixNodeCompletionOrbitRootBridge

@[expose] public section


/-!
# Root estimates from the normal form and its first derivatives
-/

namespace ProofProject

noncomputable section

open Filter Set
open SixNodePseudoOrbitFactorSequenceData

/-- A completion-tail normal-form sampler with the only extra datum used in
the neutral-free argument: a common absolute bound for both primary
coefficients.  No convergence of a quotient choice is required. -/
def SixNodeCompletionBoundedNormalFormTailSampler
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard)) : Prop :=
  ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn,
    ∃ M : ℕ, ∃ uniform : UniformCurrentReturnRootNormalForm hord
        (factorData.completionTail hlam completion hcard M),
      ∃ B : ℝ, 0 ≤ B ∧
        (∀ n, |uniform.normalForm.coefficientRho n| ≤ B) ∧
        ∀ n, |uniform.normalForm.coefficientSigma n| ≤ B

/-- Upper input. It is required only under the exceptional
endpoint hypotheses under which the cocycle argument uses it. -/
def SixNodeCompletionUpperRawRootIncrementFirstJetProvider
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn,
    ∀ external,
      ThreeStepCompletionNeutralIndex completion external →
      lam external ∈ Ioo
        (orderedCompletionSpectrum hlam completion hcard 0)
        (orderedCompletionSpectrum hlam completion hcard 1) →
      (∀ k ∈ threeStepCompletionNeutralIndices completion,
        lam k < orderedCompletionSpectrum hlam completion hcard 3) →
      Tendsto sigma atTop
        (nhds (orderedCompletionSpectrum hlam completion hcard 4)) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
        |(rhoReturn n - rho n) -
          sixNodeUpperExceptionalDynamicRootIncrementFirstJet
            hlam completion hcard factorData n| ≤
          K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2

/-- Reflected provider. -/
def SixNodeCompletionLowerRawRootIncrementFirstJetProvider
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn,
    ∀ external,
      ThreeStepCompletionNeutralIndex completion external →
      lam external ∈ Ioo
        (orderedCompletionSpectrum hlam completion hcard 4)
        (orderedCompletionSpectrum hlam completion hcard 5) →
      (∀ k ∈ threeStepCompletionNeutralIndices completion,
        orderedCompletionSpectrum hlam completion hcard 2 < lam k) →
      Tendsto rho atTop
        (nhds (orderedCompletionSpectrum hlam completion hcard 1)) →
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
        |(sigmaReturn n - sigma n) -
          sixNodeLowerExceptionalDynamicRootIncrementFirstJet
            hlam completion hcard factorData n| ≤
          K * fiveNodeCompletionEnergyDefect completion (N + n) ^ 2

/-- The stronger dynamic-primary sampler forgets to the separated bounded
normal-form interface. -/
theorem SixNodeCompletionDynamicPrimaryTailSampler.toBoundedNormalForm
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard)}
    (sampler : SixNodeCompletionDynamicPrimaryTailSampler
      hlam completion hcard hord) :
    SixNodeCompletionBoundedNormalFormTailSampler
      hlam completion hcard hord := by
  intro N rho sigma rhoReturn sigmaReturn factorData
  obtain ⟨M, uniform, hRho, hSigma⟩ := sampler factorData
  obtain ⟨Bdyn, hBdyn, hdyn⟩ :=
    exists_uniform_abs_sixNodeExceptionalDynamicRootPrincipalCoefficient_bound
      hlam completion hcard
        (factorData.completionTail hlam completion hcard M)
  have hcloseRho : ∀ᶠ n in atTop,
      |uniform.normalForm.coefficientRho n -
        sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard
            (factorData.completionTail hlam completion hcard M) n| < 1 := by
    have h := hRho.eventually
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1))
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using h
  have hcloseSigma : ∀ᶠ n in atTop,
      |uniform.normalForm.coefficientSigma n -
        sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard
            (factorData.completionTail hlam completion hcard M) n| < 1 := by
    have h := hSigma.eventually
      (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1))
    simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using h
  obtain ⟨L, hL⟩ := eventually_atTop.mp (hcloseRho.and hcloseSigma)
  let prefixBound : ℝ := ∑ n ∈ Finset.range L,
    (|uniform.normalForm.coefficientRho n| +
      |uniform.normalForm.coefficientSigma n|)
  let B := max (Bdyn + 1) prefixBound
  have hprefix : 0 ≤ prefixBound := by
    dsimp only [prefixBound]
    exact Finset.sum_nonneg fun n _ ↦
      add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hB : 0 ≤ B := by
    dsimp only [B]
    exact (by linarith : 0 ≤ Bdyn + 1).trans (le_max_left _ _)
  have hcoeffRho (n : ℕ) :
      |uniform.normalForm.coefficientRho n| ≤ B := by
    by_cases hn : L ≤ n
    · have hc := (hL n hn).1
      have hp := (hdyn n).1
      calc
        |uniform.normalForm.coefficientRho n| =
            |(uniform.normalForm.coefficientRho n -
                sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
                  hlam completion hcard
                    (factorData.completionTail hlam completion hcard M) n) +
              sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
                hlam completion hcard
                  (factorData.completionTail hlam completion hcard M) n| := by
            congr 1
            ring
        _ ≤ |uniform.normalForm.coefficientRho n -
                sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
                  hlam completion hcard
                    (factorData.completionTail hlam completion hcard M) n| +
              |sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
                hlam completion hcard
                  (factorData.completionTail hlam completion hcard M) n| :=
            abs_add_le _ _
        _ ≤ Bdyn + 1 := by linarith
        _ ≤ B := le_max_left _ _
    · have hnmem : n ∈ Finset.range L :=
        Finset.mem_range.mpr (Nat.lt_of_not_ge hn)
      have hterm :
          |uniform.normalForm.coefficientRho n| +
              |uniform.normalForm.coefficientSigma n| ≤ prefixBound := by
        dsimp only [prefixBound]
        exact Finset.single_le_sum
          (fun i _ ↦ add_nonneg
            (abs_nonneg (uniform.normalForm.coefficientRho i))
            (abs_nonneg (uniform.normalForm.coefficientSigma i))) hnmem
      calc
        |uniform.normalForm.coefficientRho n| ≤
            |uniform.normalForm.coefficientRho n| +
              |uniform.normalForm.coefficientSigma n| :=
          le_add_of_nonneg_right (abs_nonneg _)
        _ ≤ prefixBound := hterm
        _ ≤ B := le_max_right _ _
  have hcoeffSigma (n : ℕ) :
      |uniform.normalForm.coefficientSigma n| ≤ B := by
    by_cases hn : L ≤ n
    · have hc := (hL n hn).2
      have hp := (hdyn n).2
      calc
        |uniform.normalForm.coefficientSigma n| =
            |(uniform.normalForm.coefficientSigma n -
                sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
                  hlam completion hcard
                    (factorData.completionTail hlam completion hcard M) n) +
              sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
                hlam completion hcard
                  (factorData.completionTail hlam completion hcard M) n| := by
            congr 1
            ring
        _ ≤ |uniform.normalForm.coefficientSigma n -
                sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
                  hlam completion hcard
                    (factorData.completionTail hlam completion hcard M) n| +
              |sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
                hlam completion hcard
                  (factorData.completionTail hlam completion hcard M) n| :=
            abs_add_le _ _
        _ ≤ Bdyn + 1 := by linarith
        _ ≤ B := le_max_left _ _
    · have hnmem : n ∈ Finset.range L :=
        Finset.mem_range.mpr (Nat.lt_of_not_ge hn)
      have hterm :
          |uniform.normalForm.coefficientRho n| +
              |uniform.normalForm.coefficientSigma n| ≤ prefixBound := by
        dsimp only [prefixBound]
        exact Finset.single_le_sum
          (fun i _ ↦ add_nonneg
            (abs_nonneg (uniform.normalForm.coefficientRho i))
            (abs_nonneg (uniform.normalForm.coefficientSigma i))) hnmem
      calc
        |uniform.normalForm.coefficientSigma n| ≤
            |uniform.normalForm.coefficientRho n| +
              |uniform.normalForm.coefficientSigma n| :=
          le_add_of_nonneg_left (abs_nonneg _)
        _ ≤ prefixBound := hterm
        _ ≤ B := le_max_right _ _
  exact ⟨M, uniform, B, hB, hcoeffRho, hcoeffSigma⟩

/-- Upper exceptional cocycle from dynamic data and the
independent raw first-jet estimate. -/
theorem
    nonempty_sixNodeUpperExceptionalSummableCocycleWitness_of_dynamicFaceCoefficientAndQuotient_and_rawRootIncrementFirstJet
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota)
    (hneutral : ThreeStepCompletionNeutralIndex completion external)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      lam k < orderedCompletionSpectrum hlam completion hcard 3)
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1))
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (data : SixNodeUpperExceptionalFaceCoefficientAndQuotientDynamicLocalData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hfirst : SixNodeCompletionUpperRawRootIncrementFirstJetProvider
      hlam completion hcard) :
    Nonempty (SixNodeUpperExceptionalSummableCocycleWitness
      hlam completion hcard N rho external) := by
  have hneutralSet :
      (threeStepCompletionNeutralIndices completion).Nonempty :=
    ⟨external,
      (mem_threeStepCompletionNeutralIndices_iff completion external).2
        hneutral⟩
  obtain ⟨M, ⟨raw⟩⟩ :=
    factorData.exists_completionTail_upperExceptionalTailCocycleSourceProductData_of_dynamicLocal
      hlam hblock hnonzero completion hcard hneutralSet hside hsigma data
  let factorM := factorData.completionTail hlam completion hcard M
  have hsigmaM : Tendsto (fun n ↦ sigma (M + n)) atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)) := by
    have h := hsigma.comp (tendsto_add_atTop_nat M)
    simpa [Function.comp_def, Nat.add_comm] using h
  have hrootRhoM : Summable (fun n ↦
      |rho (M + (n + 1)) - rhoReturn (M + n)|) :=
    factorData.summable_shift_lowerRootCoordinateError M hrootRho
  obtain ⟨K, hK, hjet⟩ :=
    hfirst factorM external hneutral hexternal hside hsigmaM
  obtain ⟨descent⟩ :=
    raw.toDescentData hlam hblock hnonzero completion hcard factorM hsigmaM
  let witnessM : SixNodeUpperExceptionalSummableCocycleWitness
      hlam completion hcard (N + M) (fun n ↦ rho (M + n)) external :=
    factorM.upperExceptionalSummableCocycleWitness_of_tailCocycle_and_rawRootIncrementFirstJet
      hlam hblock hnonzero completion hcard external hneutral hexternal
        hsigmaM hrootRhoM descent.kappa descent.epsilon descent.C descent.c
        descent.kappa_bounded descent.epsilon_tendsto_zero
        descent.C_nonnegative descent.c_nonnegative descent.adapted_descent
        ⟨K, hK, hjet⟩
  exact ⟨SixNodeUpperExceptionalSummableCocycleWitness.of_completionTail
    hlam completion hcard witnessM⟩

/-- Reflected separated exceptional construction. -/
theorem
    nonempty_sixNodeLowerExceptionalSummableCocycleWitness_of_dynamicFaceCoefficientAndQuotient_and_rawRootIncrementFirstJet
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota)
    (hneutral : ThreeStepCompletionNeutralIndex completion external)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      orderedCompletionSpectrum hlam completion hcard 2 < lam k)
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5))
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|))
    (data : SixNodeLowerExceptionalFaceCoefficientAndQuotientDynamicLocalData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hfirst : SixNodeCompletionLowerRawRootIncrementFirstJetProvider
      hlam completion hcard) :
    Nonempty (SixNodeLowerExceptionalSummableCocycleWitness
      hlam completion hcard N sigma external) := by
  have hneutralSet :
      (threeStepCompletionNeutralIndices completion).Nonempty :=
    ⟨external,
      (mem_threeStepCompletionNeutralIndices_iff completion external).2
        hneutral⟩
  obtain ⟨M, ⟨raw⟩⟩ :=
    factorData.exists_completionTail_lowerExceptionalTailCocycleSourceProductData_of_dynamicLocal
      hlam hblock hnonzero completion hcard hneutralSet hside hrho data
  let factorM := factorData.completionTail hlam completion hcard M
  have hrhoM : Tendsto (fun n ↦ rho (M + n)) atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)) := by
    have h := hrho.comp (tendsto_add_atTop_nat M)
    simpa [Function.comp_def, Nat.add_comm] using h
  have hrootSigmaM : Summable (fun n ↦
      |sigma (M + (n + 1)) - sigmaReturn (M + n)|) :=
    factorData.summable_shift_upperRootCoordinateError M hrootSigma
  obtain ⟨K, hK, hjet⟩ :=
    hfirst factorM external hneutral hexternal hside hrhoM
  obtain ⟨descent⟩ :=
    raw.toDescentData hlam hblock hnonzero completion hcard factorM hrhoM
  let witnessM : SixNodeLowerExceptionalSummableCocycleWitness
      hlam completion hcard (N + M) (fun n ↦ sigma (M + n)) external :=
    factorM.lowerExceptionalSummableCocycleWitness_of_tailCocycle_and_rawRootIncrementFirstJet
      hlam hblock hnonzero completion hcard external hneutral hexternal
        hrhoM hrootSigmaM descent.kappa descent.epsilon descent.C descent.c
        descent.kappa_bounded descent.epsilon_tendsto_zero
        descent.C_nonnegative descent.c_nonnegative descent.adapted_descent
        ⟨K, hK, hjet⟩
  exact ⟨SixNodeLowerExceptionalSummableCocycleWitness.of_completionTail
    hlam completion hcard witnessM⟩

/-- Root-budget assembly from a bounded normal-form sampler and independent
exceptional first jets.  Neutral-free convergence is left abstract here and
is discharged by the fixed-forward adapter in the next layer. -/
theorem
    sixNodeCompletionRootConvergenceFromBudgets_of_dynamicFaceCoefficientAndQuotient_boundedNormalForm_rawFirstJet_oneFaceTwoFace
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hsampler : SixNodeCompletionBoundedNormalFormTailSampler
      hlam completion hcard
        (by
          have hmono := orderedCompletionSpectrum_strictMono
            hlam completion hcard
          exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
            hmono (by decide), hmono (by decide)⟩))
    (hone : SixNodeCompletionOneFaceForwardProvider
      hlam completion hcard)
    (htwo : SixNodeCompletionTwoFaceReturnTransverseProductProvider
      hlam completion hcard)
    (hupper : SixNodeCompletionUpperFaceCoefficientAndQuotientDynamicProvider
      hlam completion hcard)
    (hlower : SixNodeCompletionLowerFaceCoefficientAndQuotientDynamicProvider
      hlam completion hcard)
    (hupperFirst : SixNodeCompletionUpperRawRootIncrementFirstJetProvider
      hlam completion hcard)
    (hlowerFirst : SixNodeCompletionLowerRawRootIncrementFirstJetProvider
      hlam completion hcard)
    (hneutralFreeEven :
      ¬(threeStepCompletionNeutralIndices completion).Nonempty →
        ∃ u : iota → ℝ,
          Tendsto (fun n ↦ y (2 * n)) atTop (nhds u)) :
    SixNodeCompletionRootConvergenceFromBudgets
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData
    hrootRho hrootSigma _hnormalRho _hnormalSigma
      hweightedRho hweightedSigma
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  by_cases hneutral :
      (threeStepCompletionNeutralIndices completion).Nonempty
  · obtain ⟨M, uniform, _B, _hB, _hRho, _hSigma⟩ :=
      hsampler factorData
    have huniform : ∃ M : ℕ, Nonempty
        (UniformCurrentReturnRootNormalForm hord (factorData.shift M)) :=
      ⟨M, ⟨UniformCurrentReturnRootNormalForm.toShift_of_completionTail
        hlam completion hcard hord M uniform⟩⟩
    have hforward :=
      factorData.eventually_forward_of_neutralCompletion_oneFace_twoFace_split
        hlam hblock hnonzero completion hcard hneutral
          (hone factorData) htwo
    apply factorData.roots_tendsto_of_shifted_completion_neutralCaseSplit
      hlam hblock hnonzero completion hcard huniform hforward.1 hforward.2
        hrootRho hrootSigma hweightedRho hweightedSigma
    · intro external hneutralExternal hexternal hside hsigma
      obtain ⟨data⟩ := hupper factorData external
        hneutralExternal hexternal hside hsigma
      exact
        nonempty_sixNodeUpperExceptionalSummableCocycleWitness_of_dynamicFaceCoefficientAndQuotient_and_rawRootIncrementFirstJet
          hlam hblock hnonzero completion hcard factorData external
            hneutralExternal hside hexternal hsigma hrootRho data hupperFirst
    · intro external hneutralExternal hexternal hside hrho
      obtain ⟨data⟩ := hlower factorData external
        hneutralExternal hexternal hside hrho
      exact
        nonempty_sixNodeLowerExceptionalSummableCocycleWitness_of_dynamicFaceCoefficientAndQuotient_and_rawRootIncrementFirstJet
          hlam hblock hnonzero completion hcard factorData external
            hneutralExternal hside hexternal hrho hrootSigma data hlowerFirst
    · exact hneutral
  · obtain ⟨u, heven⟩ := hneutralFreeEven hneutral
    exact (sixNodeCompletionRootConvergenceFromBudgets_of_evenOrbit_tendsto
      hlam hblock hnonzero completion hcard heven)
        N rho sigma rhoReturn sigmaReturn factorData
          hrootRho hrootSigma _hnormalRho _hnormalSigma
            hweightedRho hweightedSigma

end

end ProofProject
