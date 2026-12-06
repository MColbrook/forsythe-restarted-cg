module

public import ProofProject.SixNodeCompletionExceptionalTailEnergy
public import ProofProject.SixNodeCompletionActualWeightFiniteColon

@[expose] public section


/-!
# Dynamic-primary completion sampling from actual-weight principal tracking

The signed colon calculation can be carried out directly around the actual
positive completion weights.  Its principal coefficients therefore track
the ordinary root-principal expressions at those weights.  Completion-energy
convergence then transports them to the two dynamic exceptional coefficients.
No clean coordinate-fixed base is needed on this route.
-/

namespace ProofProject

noncomputable section

open Filter
open SixNodePseudoOrbitFactorSequenceData

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- The exact completion-specific output needed before the already-proved
completion-energy transport: an ordinary shifted normal form whose sampled
primary coefficients track the principals at the actual retraction weights.
-/
def SixNodeCompletionActualPrimaryTailSampler
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard)) : Prop :=
  ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn,
    ∃ M : ℕ, ∃ uniform :
        UniformCurrentReturnRootNormalForm hord (factorData.shift M),
      Tendsto (fun n ↦
        uniform.normalForm.coefficientRho n -
          sixNodeLowerRootPrincipalCoefficient
            (orderedCompletionSpectrum hlam completion hcard)
            (orderedCompletionRetraction hlam completion hcard
              (N + (M + n)))
            (rho (M + n)) (sigma (M + n))) atTop (nhds 0) ∧
      Tendsto (fun n ↦
        uniform.normalForm.coefficientSigma n -
          sixNodeUpperRootPrincipalCoefficient
            (orderedCompletionSpectrum hlam completion hcard)
            (orderedCompletionRetraction hlam completion hcard
              (N + (M + n)))
            (rho (M + n)) (sigma (M + n))) atTop (nhds 0)

/-- Actual-weight principal tracking on an ordinary shifted tail transports
to dynamic exceptional-primary tracking on the corresponding completion
tail. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_completionTail_uniformCurrentReturnRootNormalForm_with_dynamicPrimaryTendsto_of_actualWeight_principalTendsto
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (hexists : ∃ M : ℕ, ∃ uniform :
        UniformCurrentReturnRootNormalForm hord (factorData.shift M),
      Tendsto (fun n ↦
        uniform.normalForm.coefficientRho n -
          sixNodeLowerRootPrincipalCoefficient
            (orderedCompletionSpectrum hlam completion hcard)
            (orderedCompletionRetraction hlam completion hcard
              (N + (M + n)))
            (rho (M + n)) (sigma (M + n))) atTop (nhds 0) ∧
      Tendsto (fun n ↦
        uniform.normalForm.coefficientSigma n -
          sixNodeUpperRootPrincipalCoefficient
            (orderedCompletionSpectrum hlam completion hcard)
            (orderedCompletionRetraction hlam completion hcard
              (N + (M + n)))
            (rho (M + n)) (sigma (M + n))) atTop (nhds 0)) :
    ∃ M : ℕ, ∃ uniform : UniformCurrentReturnRootNormalForm hord
        (factorData.completionTail hlam completion hcard M),
      Tendsto (fun n ↦
        uniform.normalForm.coefficientRho n -
          sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
            hlam completion hcard
              (factorData.completionTail hlam completion hcard M) n)
        atTop (nhds 0) ∧
      Tendsto (fun n ↦
        uniform.normalForm.coefficientSigma n -
          sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
            hlam completion hcard
              (factorData.completionTail hlam completion hcard M) n)
        atTop (nhds 0) := by
  obtain ⟨M, uniform, hlowerActual, hupperActual⟩ := hexists
  let hWeight :
      (fun n ↦ orderedCompletionRetraction hlam completion hcard
        ((N + M) + n)) =
      (fun n ↦ orderedCompletionRetraction hlam completion hcard
        (N + (M + n))) := by
    funext n
    rw [Nat.add_assoc]
  let uniformTail : UniformCurrentReturnRootNormalForm hord
      (factorData.completionTail hlam completion hcard M) := by
    unfold SixNodePseudoOrbitFactorSequenceData.completionTail
    exact UniformCurrentReturnRootNormalForm.castWeight
      hord hWeight uniform
  have hlowerEnergyTail :=
    (factorData.lowerRootPrincipal_sub_upperExceptionalDynamic_tendsto_zero
      hlam hblock completion hcard).comp (tendsto_add_atTop_nat M)
  have hupperEnergyTail :=
    (factorData.upperRootPrincipal_sub_lowerExceptionalDynamic_tendsto_zero
      hlam hblock completion hcard).comp (tendsto_add_atTop_nat M)
  have hlowerEnergyTail' : Tendsto (fun n ↦
      sixNodeLowerRootPrincipalCoefficient
          (orderedCompletionSpectrum hlam completion hcard)
          (orderedCompletionRetraction hlam completion hcard
            (N + (M + n)))
          (rho (M + n)) (sigma (M + n)) -
        sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard
            (factorData.completionTail hlam completion hcard M) n)
      atTop (nhds 0) := by
    simpa only [Function.comp_def, Nat.add_comm, Nat.add_assoc,
      sixNodeUpperExceptionalDynamicRootPrincipalCoefficient] using
        hlowerEnergyTail
  have hupperEnergyTail' : Tendsto (fun n ↦
      sixNodeUpperRootPrincipalCoefficient
          (orderedCompletionSpectrum hlam completion hcard)
          (orderedCompletionRetraction hlam completion hcard
            (N + (M + n)))
          (rho (M + n)) (sigma (M + n)) -
        sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard
            (factorData.completionTail hlam completion hcard M) n)
      atTop (nhds 0) := by
    simpa only [Function.comp_def, Nat.add_comm, Nat.add_assoc,
      sixNodeLowerExceptionalDynamicRootPrincipalCoefficient] using
        hupperEnergyTail
  have huniformRho (n : ℕ) :
      uniformTail.normalForm.coefficientRho n =
        uniform.normalForm.coefficientRho n := by
    dsimp only [uniformTail]
    rfl
  have huniformSigma (n : ℕ) :
      uniformTail.normalForm.coefficientSigma n =
        uniform.normalForm.coefficientSigma n := by
    dsimp only [uniformTail]
    rfl
  refine ⟨M, uniformTail, ?_, ?_⟩
  · have hsum := hlowerActual.add hlowerEnergyTail'
    simpa only [zero_add] using
      (hsum.congr' (Filter.Eventually.of_forall fun n ↦ by
        rw [huniformRho]
        ring))
  · have hsum := hupperActual.add hupperEnergyTail'
    simpa only [zero_add] using
      (hsum.congr' (Filter.Eventually.of_forall fun n ↦ by
        rw [huniformSigma]
        ring))

/-- The actual-weight sampler is the weakest completion input needed
to construct the dynamic-primary sampler used by the restart-three closure.
-/
theorem sixNodeCompletionDynamicPrimaryTailSampler_of_actualPrimaryTailSampler
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (sampler : SixNodeCompletionActualPrimaryTailSampler
      hlam completion hcard hord) :
    SixNodeCompletionDynamicPrimaryTailSampler
      hlam completion hcard hord := by
  intro N rho sigma rhoReturn sigmaReturn factorData
  exact
    factorData.exists_completionTail_uniformCurrentReturnRootNormalForm_with_dynamicPrimaryTendsto_of_actualWeight_principalTendsto
      hlam hblock completion hcard hord (sampler factorData)

end

end ProofProject
