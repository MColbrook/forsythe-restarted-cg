module

public import ProofProject.SixNodeCompletionExceptionalTailEnergyCocycle

@[expose] public section

/-! # Exceptional tail-energy witnesses -/

namespace ProofProject

noncomputable section

open Filter Set
open Asymptotics
open SixNodePseudoOrbitFactorSequenceData
open scoped BigOperators Topology

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- Strongest continuity-rate upper-face interface: ordinary convergence of
the sampled primary normal-form coefficient to the source coefficient is
enough to close the exact exceptional cocycle witness. -/
def SixNodePseudoOrbitFactorSequenceData.upperExceptionalSummableCocycleWitness_of_tailCocycle_and_primaryTendsto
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1))
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (kappa epsilon : ℕ → ℝ) (C c : ℝ)
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeUpperExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeUpperExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (uniform : UniformCurrentReturnRootNormalForm hord factorData)
    (hprimary : Tendsto (fun n ↦
      uniform.normalForm.coefficientRho n -
        sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n) atTop (nhds 0)) :
    SixNodeUpperExceptionalSummableCocycleWitness
      hlam completion hcard N rho external :=
  factorData.upperExceptionalSummableCocycleWitness_of_tailCocycle_and_dynamicShear_isLittleO
    hlam hblock hnonzero completion hcard external hneutral hexternal
      hsigma hrootRho kappa epsilon C c hkappa hepsilon hC hc hstep
      (factorData.upperExceptionalDynamicFactorRootShearResidual_isLittleO_of_rootIncrementFirstJet
        hlam hblock completion hcard external
        (factorData.upperRootIncrement_sub_dynamicFirstJet_isLittleO_of_primary_tendsto
          hlam hblock completion hcard hord uniform hprimary))

/-- Reflected strongest continuity-rate exceptional witness. -/
def SixNodePseudoOrbitFactorSequenceData.lowerExceptionalSummableCocycleWitness_of_tailCocycle_and_primaryTendsto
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5))
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|))
    (kappa epsilon : ℕ → ℝ) (C c : ℝ)
    (hkappa : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K)
    (hepsilon : Tendsto epsilon atTop (nhds 0))
    (hC : 0 ≤ C) (hc : 0 ≤ c)
    (hstep : SixNodeLowerExceptionalBoundaryDissipationAdaptedDescentInequality
      hlam completion hcard N factorData kappa
        (sixNodeLowerExceptionalTailCocycleRemainder
          hlam completion hcard N factorData C epsilon) c)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (uniform : UniformCurrentReturnRootNormalForm hord factorData)
    (hprimary : Tendsto (fun n ↦
      uniform.normalForm.coefficientSigma n -
        sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n) atTop (nhds 0)) :
    SixNodeLowerExceptionalSummableCocycleWitness
      hlam completion hcard N sigma external :=
  factorData.lowerExceptionalSummableCocycleWitness_of_tailCocycle_and_dynamicShear_isLittleO
    hlam hblock hnonzero completion hcard external hneutral hexternal
      hrho hrootSigma kappa epsilon C c hkappa hepsilon hC hc hstep
      (factorData.lowerExceptionalDynamicFactorRootShearResidual_isLittleO_of_rootIncrementFirstJet
        hlam hblock completion hcard external
        (factorData.lowerRootIncrement_sub_dynamicFirstJet_isLittleO_of_primary_tendsto
          hlam hblock completion hcard hord uniform hprimary))

/-! ### Primary tracking from the actual pointwise signed germs -/

/-- Pointwise signed-germ continuity is already strong enough to give the
convergence, not merely a fixed half-rate bound, of the coefficient sampled
from a possibly changing endpoint chart.  The finite chart index lets the
four masked convergence statements be made simultaneous. -/
theorem tendsto_sampledPrimary_sub_reference_of_pointwiseSignedEndpointGerms
    {X : Type*} [TopologicalSpace X]
    (chart : ℕ → SixNodeSignedEndpointChartIndex)
    (point : ℕ → X)
    (center : SixNodeSignedEndpointChartIndex → X)
    (hpoint : ∀ j, Tendsto
      (fun n ↦ if chart n = j then point n else center j)
      atTop (nhds (center j)))
    (primary : SixNodeSignedEndpointChartIndex → X → ℝ)
    (hprimaryContinuous : ∀ j,
      ContinuousAt (primary j) (center j))
    (nominal : SixNodeSignedEndpointChartIndex → ℝ)
    (hzero : ∀ j, primary j (center j) = nominal j)
    (reference : ℕ → ℝ)
    (hreference : Tendsto
      (fun n ↦ reference n - nominal (chart n)) atTop (nhds 0)) :
    Tendsto (fun n ↦
      primary (chart n) (point n) - reference n) atTop (nhds 0) := by
  have hsampled : Tendsto (fun n ↦
      primary (chart n) (point n) - nominal (chart n))
      atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro eta heta
    have hclose : ∀ᶠ n in atTop, ∀ j,
        dist (primary j
            (if chart n = j then point n else center j))
          (primary j (center j)) < eta := by
      rw [Filter.eventually_all]
      intro j
      have ht := (hprimaryContinuous j).tendsto.comp (hpoint j)
      exact ht.eventually (Metric.ball_mem_nhds _ heta)
    exact eventually_atTop.mp (hclose.mono fun n hn ↦ by
      have h := hn (chart n)
      simp only [if_pos, hzero] at h
      simpa only [Real.dist_eq, sub_zero] using h)
  have hreference' : Tendsto (fun n ↦
      nominal (chart n) - reference n) atTop (nhds 0) := by
    simpa only [neg_sub, neg_zero] using hreference.neg
  have hadd := hsampled.add hreference'
  simpa only [zero_add] using
    (hadd.congr' (Filter.Eventually.of_forall fun n ↦ by ring))

/-- Strengthened tail-only signed-germ constructor.  Unlike the `Nonempty` wrapper, this keeps the explicitly sampled scalar-colon normal
form and therefore retains convergence of both primary coefficients to
their moving principal references. -/
theorem
    exists_shift_uniformCurrentReturnRootNormalForm_with_primaryTendsto_of_pointwiseSignedEndpointGerms
    {X : Type*} [TopologicalSpace X]
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam)
    (chart : ℕ → SixNodeSignedEndpointChartIndex)
    (point : ℕ → X)
    (germCenter : SixNodeSignedEndpointChartIndex → X)
    (hpoint : ∀ j, Tendsto
      (fun n ↦ if chart n = j then point n else germCenter j)
      atTop (nhds (germCenter j)))
    (lowerPrimary upperPrimary lowerTransverse upperTransverse :
      SixNodeSignedEndpointChartIndex → X → ℝ)
    (hlowerPrimaryContinuous : ∀ j,
      ContinuousAt (lowerPrimary j) (germCenter j))
    (hupperPrimaryContinuous : ∀ j,
      ContinuousAt (upperPrimary j) (germCenter j))
    (hlowerTransverseContinuous : ∀ j,
      ContinuousAt (lowerTransverse j) (germCenter j))
    (hupperTransverseContinuous : ∀ j,
      ContinuousAt (upperTransverse j) (germCenter j))
    (lowerNominal upperNominal :
      SixNodeSignedEndpointChartIndex → ℝ)
    (hlowerZero : ∀ j,
      lowerPrimary j (germCenter j) = lowerNominal j)
    (hupperZero : ∀ j,
      upperPrimary j (germCenter j) = upperNominal j)
    (hlowerReference : Tendsto
      (fun n ↦
        sixNodeLowerRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n) -
          lowerNominal (chart n))
      atTop (nhds 0))
    (hupperReference : Tendsto
      (fun n ↦
        sixNodeUpperRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n) -
          upperNominal (chart n))
      atTop (nhds 0))
    (hlowerColon : ∀ᶠ n in atTop,
      rhoReturn n - rho n =
        sixNodeLowerRootGapWeight lam (rho n) *
          (data.lowerIncomingNormal n *
              lowerPrimary (chart n) (point n) +
            sixNodeUpperRootGapWeight lam (sigma n) *
              data.upperIncomingNormal n ^ 2 *
                lowerTransverse (chart n) (point n)))
    (hupperColon : ∀ᶠ n in atTop,
      sigmaReturn n - sigma n =
        sixNodeUpperRootGapWeight lam (sigma n) *
          (data.upperIncomingNormal n *
              upperPrimary (chart n) (point n) +
            sixNodeLowerRootGapWeight lam (rho n) *
              data.lowerIncomingNormal n ^ 2 *
                upperTransverse (chart n) (point n))) :
    ∃ N : ℕ, ∃ uniform :
        UniformCurrentReturnRootNormalForm hord (data.shift N),
      Tendsto (fun n ↦
        uniform.normalForm.coefficientRho n -
          sixNodeLowerRootPrincipalCoefficient lam
            (base (N + n) : Fin 6 → ℝ)
            (rho (N + n)) (sigma (N + n))) atTop (nhds 0) ∧
      Tendsto (fun n ↦
        uniform.normalForm.coefficientSigma n -
          sixNodeUpperRootPrincipalCoefficient lam
            (base (N + n) : Fin 6 → ℝ)
            (rho (N + n)) (sigma (N + n))) atTop (nhds 0) := by
  have hlowerTracking :=
    tendsto_sampledPrimary_sub_reference_of_pointwiseSignedEndpointGerms
      chart point germCenter hpoint lowerPrimary
      hlowerPrimaryContinuous lowerNominal hlowerZero
      (fun n ↦ sixNodeLowerRootPrincipalCoefficient lam
        (base n : Fin 6 → ℝ) (rho n) (sigma n)) hlowerReference
  have hupperTracking :=
    tendsto_sampledPrimary_sub_reference_of_pointwiseSignedEndpointGerms
      chart point germCenter hpoint upperPrimary
      hupperPrimaryContinuous upperNominal hupperZero
      (fun n ↦ sixNodeUpperRootPrincipalCoefficient lam
        (base n : Fin 6 → ℝ) (rho n) (sigma n)) hupperReference
  obtain ⟨N₁, M, hM, hbounds⟩ :=
    exists_tail_uniformBounds_of_pointwiseSignedEndpointGerms
      chart point germCenter hpoint
      lowerPrimary upperPrimary lowerTransverse upperTransverse
      hlowerPrimaryContinuous hupperPrimaryContinuous
      hlowerTransverseContinuous hupperTransverseContinuous
      lowerNominal upperNominal hlowerZero hupperZero
      (fun n ↦ sixNodeLowerRootPrincipalCoefficient lam
        (base n : Fin 6 → ℝ) (rho n) (sigma n))
      (fun n ↦ sixNodeUpperRootPrincipalCoefficient lam
        (base n : Fin 6 → ℝ) (rho n) (sigma n))
      hlowerReference hupperReference
      (sixNodeLowerRootPrincipalRate_pos hord)
      (sixNodeUpperRootPrincipalRate_pos hord)
  obtain ⟨N₂, hcolon⟩ :=
    eventually_atTop.mp (hlowerColon.and hupperColon)
  let N : ℕ := N₁ + N₂
  let lowerPrimaryTail : ℕ → ℝ := fun n ↦
    lowerPrimary (chart (N + n)) (point (N + n))
  let upperPrimaryTail : ℕ → ℝ := fun n ↦
    upperPrimary (chart (N + n)) (point (N + n))
  let lowerTransverseTail : ℕ → ℝ := fun n ↦
    lowerTransverse (chart (N + n)) (point (N + n))
  let upperTransverseTail : ℕ → ℝ := fun n ↦
    upperTransverse (chart (N + n)) (point (N + n))
  have hboundsTail (n : ℕ) :
      |lowerTransverseTail n| ≤ M ∧
      |upperTransverseTail n| ≤ M ∧
      |lowerPrimaryTail n -
          sixNodeLowerRootPrincipalCoefficient lam
            (base (N + n) : Fin 6 → ℝ)
            (rho (N + n)) (sigma (N + n))| ≤
        sixNodeLowerRootPrincipalRate lam / 2 ∧
      |upperPrimaryTail n -
          sixNodeUpperRootPrincipalCoefficient lam
            (base (N + n) : Fin 6 → ℝ)
            (rho (N + n)) (sigma (N + n))| ≤
        sixNodeUpperRootPrincipalRate lam / 2 := by
    simpa only [N, lowerPrimaryTail, upperPrimaryTail,
      lowerTransverseTail, upperTransverseTail, Nat.add_assoc] using
        hbounds (N₂ + n)
  have hlowerTail (n : ℕ) :
      rhoReturn (N + n) - rho (N + n) =
        sixNodeLowerRootGapWeight lam (rho (N + n)) *
          ((data.shift N).lowerIncomingNormal n * lowerPrimaryTail n +
            sixNodeUpperRootGapWeight lam (sigma (N + n)) *
              (data.shift N).upperIncomingNormal n ^ 2 *
                lowerTransverseTail n) := by
    have h := (hcolon (N + n) (by omega)).1
    simpa only [lowerPrimaryTail, lowerTransverseTail,
      shift_lowerIncomingNormal, shift_upperIncomingNormal] using h
  have hupperTail (n : ℕ) :
      sigmaReturn (N + n) - sigma (N + n) =
        sixNodeUpperRootGapWeight lam (sigma (N + n)) *
          ((data.shift N).upperIncomingNormal n * upperPrimaryTail n +
            sixNodeLowerRootGapWeight lam (rho (N + n)) *
              (data.shift N).lowerIncomingNormal n ^ 2 *
                upperTransverseTail n) := by
    have h := (hcolon (N + n) (by omega)).2
    simpa only [upperPrimaryTail, upperTransverseTail,
      shift_lowerIncomingNormal, shift_upperIncomingNormal] using h
  let uniform : UniformCurrentReturnRootNormalForm hord (data.shift N) :=
    uniformCurrentReturnRootNormalForm_of_scalarColonEquations
      hord (data.shift N) (fun n ↦ base (N + n))
      lowerPrimaryTail upperPrimaryTail
      lowerTransverseTail upperTransverseTail
      hlowerTail hupperTail hM
      (fun n ↦ (hboundsTail n).1)
      (fun n ↦ (hboundsTail n).2.1)
      (fun n ↦ (hboundsTail n).2.2.1)
      (fun n ↦ (hboundsTail n).2.2.2)
  refine ⟨N, uniform, ?_, ?_⟩
  · have htail := hlowerTracking.comp (tendsto_add_atTop_nat N)
    simpa only [uniform,
      uniformCurrentReturnRootNormalForm_of_scalarColonEquations,
      lowerPrimaryTail, Function.comp_def, Nat.add_comm] using htail
  · have htail := hupperTracking.comp (tendsto_add_atTop_nat N)
    simpa only [uniform,
      uniformCurrentReturnRootNormalForm_of_scalarColonEquations,
      upperPrimaryTail, Function.comp_def, Nat.add_comm] using htail

/-! ### Completion-energy transport of the moving principal coefficients -/

/-- The interior lower-root principal coefficient formed with the current
completion retraction converges uniformly along the moving root rectangle
to the endpoint-regular coefficient formed with the limiting completion
energy.  No convergence of either root is needed. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerRootPrincipal_sub_upperExceptionalDynamic_tendsto_zero
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) :
    Tendsto (fun n ↦
      sixNodeLowerRootPrincipalCoefficient
          (orderedCompletionSpectrum hlam completion hcard)
          (orderedCompletionRetraction hlam completion hcard (N + n))
          (rho n) (sigma n) -
        sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n) atTop (nhds 0) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let H : ℕ → ℝ := fun n ↦ threeStepWeightEnergy mu
    (orderedCompletionRetraction hlam completion hcard (N + n))
  let A : ℕ → ℝ := fun n ↦
    (2 * sixNodeLowerNodalGapQuotient mu (rho n)) / (rho n - sigma n)
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have henergy : Tendsto H atTop (nhds completion.energy) := by
    have h := completion.ordered_retraction_weightEnergy_tendsto
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    simpa only [H, mu, Function.comp_def, Nat.add_comm] using htail
  have hinvDiff : Tendsto
      (fun n ↦ (H n)⁻¹ - completion.energy⁻¹) atTop (nhds 0) := by
    have hinv := henergy.inv₀ completion.energy_pos.ne'
    simpa only [sub_self] using
      hinv.sub (tendsto_const_nhds : Tendsto
        (fun _ : ℕ ↦ completion.energy⁻¹) atTop
        (nhds completion.energy⁻¹))
  let gapMin := mu 3 - mu 2
  let C := (2 * sixNodeLowerNodalGapQuotientCeiling mu) / gapMin
  have hAbound : ∀ n, |A n| ≤ C := by
    intro n
    have hrho := (factorData.root0 n).2.1
    have hsigma := (factorData.root0 n).2.2
    have hrhoClosed : rho n ∈ Icc (mu 1) (mu 2) :=
      ⟨hrho.1.le, hrho.2.le⟩
    have hqPos := sixNodeLowerNodalGapQuotient_pos hord hrhoClosed
    have hqBound := sixNodeLowerNodalGapQuotient_le_ceiling
      hord hrhoClosed
    have hrs : rho n < sigma n :=
      hrho.2.trans (hord.2.2.1.trans hsigma.1)
    have hgapMin : 0 < gapMin := sub_pos.mpr hord.2.2.1
    have hsep : gapMin ≤ sigma n - rho n := by
      dsimp only [gapMin]
      exact sub_le_sub hsigma.1.le hrho.2.le
    have hceilNonneg : 0 ≤
        2 * sixNodeLowerNodalGapQuotientCeiling mu :=
      mul_nonneg (by norm_num)
        (sixNodeLowerNodalGapQuotientCeiling_pos hord).le
    dsimp only [A, C]
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos hqPos, abs_of_neg (sub_neg.mpr hrs)]
    rw [show -(rho n - sigma n) = sigma n - rho n by ring]
    apply (div_le_div_iff₀ (sub_pos.mpr hrs) hgapMin).2
    calc
      (2 * sixNodeLowerNodalGapQuotient mu (rho n)) * gapMin ≤
          (2 * sixNodeLowerNodalGapQuotientCeiling mu) * gapMin := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hqBound (by norm_num)) hgapMin.le
      _ ≤ (2 * sixNodeLowerNodalGapQuotientCeiling mu) *
          (sigma n - rho n) :=
        mul_le_mul_of_nonneg_left hsep hceilNonneg
  have hprod := bdd_le_mul_tendsto_zero' C
    (Filter.Eventually.of_forall hAbound) hinvDiff
  refine hprod.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  have hrs : rho n ≠ sigma n := by
    exact ((factorData.root0 n).2.1.2.trans
      (hord.2.2.1.trans (factorData.root0 n).2.2.1)).ne
  have hd : sixNodeLowerRootGapWeight mu (rho n) ≠ 0 :=
    (sixNodeLowerRootGapWeight_pos (factorData.root0 n).2.1).ne'
  have hH : H n ≠ 0 := by
    have hwpos : ∀ i, 0 <
        orderedCompletionRetraction hlam completion hcard (N + n) i := by
      intro i
      simpa [sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_positive (0 : Fin 4) i
    exact (sixNode_threeStepWeightEnergy_pos_of_positive
      hord.injective hwpos).ne'
  change A n * ((H n)⁻¹ - completion.energy⁻¹) =
    sixNodeLowerRootPrincipalCoefficient mu
        (orderedCompletionRetraction hlam completion hcard (N + n))
        (rho n) (sigma n) -
      sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
        hlam completion hcard factorData n
  rw [sixNodeLowerRootPrincipalCoefficient_eq_regularized hH hrs hd]
  unfold sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
  dsimp only [A, H, mu]
  field_simp [hH, completion.energy_pos.ne', hrs, hrs.symm]

/-- Reflected completion-energy transport for the upper labelled root. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperRootPrincipal_sub_lowerExceptionalDynamic_tendsto_zero
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) :
    Tendsto (fun n ↦
      sixNodeUpperRootPrincipalCoefficient
          (orderedCompletionSpectrum hlam completion hcard)
          (orderedCompletionRetraction hlam completion hcard (N + n))
          (rho n) (sigma n) -
        sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n) atTop (nhds 0) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let H : ℕ → ℝ := fun n ↦ threeStepWeightEnergy mu
    (orderedCompletionRetraction hlam completion hcard (N + n))
  let A : ℕ → ℝ := fun n ↦
    (2 * sixNodeUpperNodalGapQuotient mu (sigma n)) / (sigma n - rho n)
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have henergy : Tendsto H atTop (nhds completion.energy) := by
    have h := completion.ordered_retraction_weightEnergy_tendsto
      hlam hblock hcard
    have htail := h.comp (tendsto_add_atTop_nat N)
    simpa only [H, mu, Function.comp_def, Nat.add_comm] using htail
  have hinvDiff : Tendsto
      (fun n ↦ (H n)⁻¹ - completion.energy⁻¹) atTop (nhds 0) := by
    have hinv := henergy.inv₀ completion.energy_pos.ne'
    simpa only [sub_self] using
      hinv.sub (tendsto_const_nhds : Tendsto
        (fun _ : ℕ ↦ completion.energy⁻¹) atTop
        (nhds completion.energy⁻¹))
  let gapMin := mu 3 - mu 2
  let C := (2 * sixNodeUpperNodalGapQuotientCeiling mu) / gapMin
  have hAbound : ∀ n, |A n| ≤ C := by
    intro n
    have hrho := (factorData.root0 n).2.1
    have hsigma := (factorData.root0 n).2.2
    have hsigmaClosed : sigma n ∈ Icc (mu 3) (mu 4) :=
      ⟨hsigma.1.le, hsigma.2.le⟩
    have hqPos := sixNodeUpperNodalGapQuotient_pos hord hsigmaClosed
    have hqBound := sixNodeUpperNodalGapQuotient_le_ceiling
      hord hsigmaClosed
    have hrs : rho n < sigma n :=
      hrho.2.trans (hord.2.2.1.trans hsigma.1)
    have hgapMin : 0 < gapMin := sub_pos.mpr hord.2.2.1
    have hsep : gapMin ≤ sigma n - rho n := by
      dsimp only [gapMin]
      exact sub_le_sub hsigma.1.le hrho.2.le
    have hceilNonneg : 0 ≤
        2 * sixNodeUpperNodalGapQuotientCeiling mu :=
      mul_nonneg (by norm_num)
        (sixNodeUpperNodalGapQuotientCeiling_pos hord).le
    dsimp only [A, C]
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_pos hqPos, abs_of_pos (sub_pos.mpr hrs)]
    apply (div_le_div_iff₀ (sub_pos.mpr hrs) hgapMin).2
    calc
      (2 * sixNodeUpperNodalGapQuotient mu (sigma n)) * gapMin ≤
          (2 * sixNodeUpperNodalGapQuotientCeiling mu) * gapMin := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hqBound (by norm_num)) hgapMin.le
      _ ≤ (2 * sixNodeUpperNodalGapQuotientCeiling mu) *
          (sigma n - rho n) :=
        mul_le_mul_of_nonneg_left hsep hceilNonneg
  have hprod := bdd_le_mul_tendsto_zero' C
    (Filter.Eventually.of_forall hAbound) hinvDiff
  refine hprod.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
  have hrs : rho n ≠ sigma n := by
    exact ((factorData.root0 n).2.1.2.trans
      (hord.2.2.1.trans (factorData.root0 n).2.2.1)).ne
  have hd : sixNodeUpperRootGapWeight mu (sigma n) ≠ 0 :=
    (sixNodeUpperRootGapWeight_pos (factorData.root0 n).2.2).ne'
  have hH : H n ≠ 0 := by
    have hwpos : ∀ i, 0 <
        orderedCompletionRetraction hlam completion hcard (N + n) i := by
      intro i
      simpa [sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_positive (0 : Fin 4) i
    exact (sixNode_threeStepWeightEnergy_pos_of_positive
      hord.injective hwpos).ne'
  change A n * ((H n)⁻¹ - completion.energy⁻¹) =
    sixNodeUpperRootPrincipalCoefficient mu
        (orderedCompletionRetraction hlam completion hcard (N + n))
        (rho n) (sigma n) -
      sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
        hlam completion hcard factorData n
  rw [sixNodeUpperRootPrincipalCoefficient_eq_regularized hH hrs hd]
  unfold sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
  dsimp only [A, H, mu]
  field_simp [hH, completion.energy_pos.ne', hrs, hrs.symm]

/-- Transport a quantitative current/return normal form across a change in
the displayed weight-family type.  All scalar coefficients are retained;
the only dependent fields are the two incoming normals, which are invariant
under `castWeight`. -/
def UniformCurrentReturnRootNormalForm.castWeight
    {mu : Fin 6 → ℝ} (hord : SixNodeStrictOrder mu)
    {w₁ w₂ : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (h : w₁ = w₂)
    {data : SixNodePseudoOrbitFactorSequenceData
      mu w₂ rho sigma rhoReturn sigmaReturn}
    (uniform : UniformCurrentReturnRootNormalForm hord data) :
    UniformCurrentReturnRootNormalForm hord (data.castWeight h) := by
  let normalForm : CurrentReturnRootNormalForm (data.castWeight h) := {
    coefficientRho := uniform.normalForm.coefficientRho
    coefficientSigma := uniform.normalForm.coefficientSigma
    crossCoeffRho := uniform.normalForm.crossCoeffRho
    crossCoeffSigma := uniform.normalForm.crossCoeffSigma
    lower_currentToReturn := fun n ↦ by
      simpa using uniform.normalForm.lower_currentToReturn n
    upper_currentToReturn := fun n ↦ by
      simpa using uniform.normalForm.upper_currentToReturn n }
  exact {
    normalForm := normalForm
    lowerRate := uniform.lowerRate
    upperRate := uniform.upperRate
    crossBound := uniform.crossBound
    lowerRate_pos := uniform.lowerRate_pos
    upperRate_pos := uniform.upperRate_pos
    crossBound_nonneg := uniform.crossBound_nonneg
    coefficientRho_le := fun n ↦ by
      simpa only [normalForm] using uniform.coefficientRho_le n
    coefficientSigma_ge := fun n ↦ by
      simpa only [normalForm] using uniform.coefficientSigma_ge n
    crossCoeffRho_bound := fun n ↦ by
      simpa only [normalForm] using uniform.crossCoeffRho_bound n
    crossCoeffSigma_bound := fun n ↦ by
      simpa only [normalForm] using uniform.crossCoeffSigma_bound n }

/-- Reassociate a sampled normal-form tail to the completion weight
index and compose its moving-principal tracking with the completion-energy
transport. The result is exactly the pair of primary `Tendsto` facts used
by the exceptional witnesses. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_completionTail_uniformCurrentReturnRootNormalForm_with_dynamicPrimaryTendsto_of_principalTendsto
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
    (base : ℕ → SixNodeCleanFixedSheetWeight
      (orderedCompletionSpectrum hlam completion hcard))
    (hbase : ∀ n, (base n : Fin 6 → ℝ) =
      orderedCompletionRetraction hlam completion hcard (N + n))
    (hexists : ∃ M : ℕ, ∃ uniform :
        UniformCurrentReturnRootNormalForm hord (factorData.shift M),
      Tendsto (fun n ↦
        uniform.normalForm.coefficientRho n -
          sixNodeLowerRootPrincipalCoefficient
            (orderedCompletionSpectrum hlam completion hcard)
            (base (M + n) : Fin 6 → ℝ)
            (rho (M + n)) (sigma (M + n))) atTop (nhds 0) ∧
      Tendsto (fun n ↦
        uniform.normalForm.coefficientSigma n -
          sixNodeUpperRootPrincipalCoefficient
            (orderedCompletionSpectrum hlam completion hcard)
            (base (M + n) : Fin 6 → ℝ)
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
  obtain ⟨M, uniform, hlower, hupper⟩ := hexists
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
  have hlowerActual : Tendsto (fun n ↦
      uniform.normalForm.coefficientRho n -
        sixNodeLowerRootPrincipalCoefficient
          (orderedCompletionSpectrum hlam completion hcard)
          (orderedCompletionRetraction hlam completion hcard
            (N + (M + n)))
          (rho (M + n)) (sigma (M + n))) atTop (nhds 0) := by
    refine hlower.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [hbase (M + n)]
  have hupperActual : Tendsto (fun n ↦
      uniform.normalForm.coefficientSigma n -
        sixNodeUpperRootPrincipalCoefficient
          (orderedCompletionSpectrum hlam completion hcard)
          (orderedCompletionRetraction hlam completion hcard
            (N + (M + n)))
          (rho (M + n)) (sigma (M + n))) atTop (nhds 0) := by
    refine hupper.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    rw [hbase (M + n)]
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
        change
          uniform.normalForm.coefficientRho n - _ + (_ - _) =
            uniformTail.normalForm.coefficientRho n - _
        rw [huniformRho]
        ring))
  · have hsum := hupperActual.add hupperEnergyTail'
    simpa only [zero_add] using
      (hsum.congr' (Filter.Eventually.of_forall fun n ↦ by
        change
          uniform.normalForm.coefficientSigma n - _ + (_ - _) =
            uniformTail.normalForm.coefficientSigma n - _
        rw [huniformSigma]
        ring))

/-- Actual-completion sampling export: pointwise signed germs
and the two exact scalar-colon equations produce one completion tail carrying
a quantitative normal form whose primary coefficients track both endpoint-
regular coefficients. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_completionTail_uniformCurrentReturnRootNormalForm_with_dynamicPrimaryTendsto_of_pointwiseSignedEndpointGerms
    {X : Type*} [TopologicalSpace X]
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
    (base : ℕ → SixNodeCleanFixedSheetWeight
      (orderedCompletionSpectrum hlam completion hcard))
    (hbase : ∀ n, (base n : Fin 6 → ℝ) =
      orderedCompletionRetraction hlam completion hcard (N + n))
    (chart : ℕ → SixNodeSignedEndpointChartIndex)
    (point : ℕ → X)
    (germCenter : SixNodeSignedEndpointChartIndex → X)
    (hpoint : ∀ j, Tendsto
      (fun n ↦ if chart n = j then point n else germCenter j)
      atTop (nhds (germCenter j)))
    (lowerPrimary upperPrimary lowerTransverse upperTransverse :
      SixNodeSignedEndpointChartIndex → X → ℝ)
    (hlowerPrimaryContinuous : ∀ j,
      ContinuousAt (lowerPrimary j) (germCenter j))
    (hupperPrimaryContinuous : ∀ j,
      ContinuousAt (upperPrimary j) (germCenter j))
    (hlowerTransverseContinuous : ∀ j,
      ContinuousAt (lowerTransverse j) (germCenter j))
    (hupperTransverseContinuous : ∀ j,
      ContinuousAt (upperTransverse j) (germCenter j))
    (lowerNominal upperNominal :
      SixNodeSignedEndpointChartIndex → ℝ)
    (hlowerZero : ∀ j,
      lowerPrimary j (germCenter j) = lowerNominal j)
    (hupperZero : ∀ j,
      upperPrimary j (germCenter j) = upperNominal j)
    (hlowerReference : Tendsto
      (fun n ↦
        sixNodeLowerRootPrincipalCoefficient
            (orderedCompletionSpectrum hlam completion hcard)
            (base n : Fin 6 → ℝ) (rho n) (sigma n) -
          lowerNominal (chart n))
      atTop (nhds 0))
    (hupperReference : Tendsto
      (fun n ↦
        sixNodeUpperRootPrincipalCoefficient
            (orderedCompletionSpectrum hlam completion hcard)
            (base n : Fin 6 → ℝ) (rho n) (sigma n) -
          upperNominal (chart n))
      atTop (nhds 0))
    (hlowerColon : ∀ᶠ n in atTop,
      rhoReturn n - rho n =
        sixNodeLowerRootGapWeight
            (orderedCompletionSpectrum hlam completion hcard) (rho n) *
          (factorData.lowerIncomingNormal n *
              lowerPrimary (chart n) (point n) +
            sixNodeUpperRootGapWeight
                (orderedCompletionSpectrum hlam completion hcard) (sigma n) *
              factorData.upperIncomingNormal n ^ 2 *
                lowerTransverse (chart n) (point n)))
    (hupperColon : ∀ᶠ n in atTop,
      sigmaReturn n - sigma n =
        sixNodeUpperRootGapWeight
            (orderedCompletionSpectrum hlam completion hcard) (sigma n) *
          (factorData.upperIncomingNormal n *
              upperPrimary (chart n) (point n) +
            sixNodeLowerRootGapWeight
                (orderedCompletionSpectrum hlam completion hcard) (rho n) *
              factorData.lowerIncomingNormal n ^ 2 *
                upperTransverse (chart n) (point n))) :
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
  apply factorData.exists_completionTail_uniformCurrentReturnRootNormalForm_with_dynamicPrimaryTendsto_of_principalTendsto
    hlam hblock completion hcard hord base hbase
  exact
    exists_shift_uniformCurrentReturnRootNormalForm_with_primaryTendsto_of_pointwiseSignedEndpointGerms
      hord factorData base chart point germCenter hpoint
      lowerPrimary upperPrimary lowerTransverse upperTransverse
      hlowerPrimaryContinuous hupperPrimaryContinuous
      hlowerTransverseContinuous hupperTransverseContinuous
      lowerNominal upperNominal hlowerZero hupperZero
      hlowerReference hupperReference hlowerColon hupperColon

/-! ### Direct consumers of sampled dynamic-primary tracking -/

/-- A local upper payload and the continuity-rate sampled normal
form close the exact upper exceptional cocycle. The local quadratic exact-return field is not used by this route. -/
def sixNodeUpperExceptionalSummableCocycleWitness_of_tailCocycleLocalData_and_primaryTendsto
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1))
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (localData : SixNodeUpperExceptionalTailCocycleLocalData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn
        factorData external)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (uniform : UniformCurrentReturnRootNormalForm hord factorData)
    (hprimary : Tendsto (fun n ↦
      uniform.normalForm.coefficientRho n -
        sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n) atTop (nhds 0)) :
    SixNodeUpperExceptionalSummableCocycleWitness
      hlam completion hcard N rho external :=
  factorData.upperExceptionalSummableCocycleWitness_of_tailCocycle_and_primaryTendsto
    hlam hblock hnonzero completion hcard external hneutral hexternal
      hsigma hrootRho localData.kappa localData.epsilon localData.C localData.c
      localData.kappa_bounded localData.epsilon_tendsto_zero
      localData.C_nonnegative localData.c_nonnegative
      localData.adapted_descent hord uniform hprimary

/-- Reflected direct plus sampled-primary consumer. -/
def sixNodeLowerExceptionalSummableCocycleWitness_of_tailCocycleLocalData_and_primaryTendsto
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5))
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|))
    (localData : SixNodeLowerExceptionalTailCocycleLocalData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn
        factorData external)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (uniform : UniformCurrentReturnRootNormalForm hord factorData)
    (hprimary : Tendsto (fun n ↦
      uniform.normalForm.coefficientSigma n -
        sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n) atTop (nhds 0)) :
    SixNodeLowerExceptionalSummableCocycleWitness
      hlam completion hcard N sigma external :=
  factorData.lowerExceptionalSummableCocycleWitness_of_tailCocycle_and_primaryTendsto
    hlam hblock hnonzero completion hcard external hneutral hexternal
      hrho hrootSigma localData.kappa localData.epsilon localData.C localData.c
      localData.kappa_bounded localData.epsilon_tendsto_zero
      localData.C_nonnegative localData.c_nonnegative
      localData.adapted_descent hord uniform hprimary

/-- Raw signed-source/product data, after its existing product estimate to
reduction, feeds the continuity-rate upper witness directly. -/
noncomputable def sixNodeUpperExceptionalSummableCocycleWitness_of_tailCocycleRawChartData_and_primaryTendsto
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1))
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (raw : SixNodeUpperExceptionalTailCocycleRawChartData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn
        factorData external)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (uniform : UniformCurrentReturnRootNormalForm hord factorData)
    (hprimary : Tendsto (fun n ↦
      uniform.normalForm.coefficientRho n -
        sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n) atTop (nhds 0)) :
    SixNodeUpperExceptionalSummableCocycleWitness
      hlam completion hcard N rho external :=
  let localData := Classical.choice
    (raw.toLocalData hlam hblock hnonzero completion hcard
      factorData external hsigma)
  sixNodeUpperExceptionalSummableCocycleWitness_of_tailCocycleLocalData_and_primaryTendsto
    hlam hblock hnonzero completion hcard factorData external
      hneutral hexternal hsigma hrootRho localData hord uniform hprimary

/-- Reflected raw-data plus sampled-primary witness. -/
noncomputable def sixNodeLowerExceptionalSummableCocycleWitness_of_tailCocycleRawChartData_and_primaryTendsto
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5))
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|))
    (raw : SixNodeLowerExceptionalTailCocycleRawChartData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn
        factorData external)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (uniform : UniformCurrentReturnRootNormalForm hord factorData)
    (hprimary : Tendsto (fun n ↦
      uniform.normalForm.coefficientSigma n -
        sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n) atTop (nhds 0)) :
    SixNodeLowerExceptionalSummableCocycleWitness
      hlam completion hcard N sigma external :=
  let localData := Classical.choice
    (raw.toLocalData hlam hblock hnonzero completion hcard
      factorData external hrho)
  sixNodeLowerExceptionalSummableCocycleWitness_of_tailCocycleLocalData_and_primaryTendsto
    hlam hblock hnonzero completion hcard factorData external
      hneutral hexternal hrho hrootSigma localData hord uniform hprimary

/-- Concrete upper-exceptional endpoint conclusion from the raw
package and sampled signed-germ normal form. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerRoot_tendsto_upperEndpoint_of_tailCocycleRawChartData_and_primaryTendsto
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1))
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (raw : SixNodeUpperExceptionalTailCocycleRawChartData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn
        factorData external)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (uniform : UniformCurrentReturnRootNormalForm hord factorData)
    (hprimary : Tendsto (fun n ↦
      uniform.normalForm.coefficientRho n -
        sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n) atTop (nhds 0)) :
    Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 2)) := by
  apply factorData.lowerRoot_tendsto_upperEndpoint_of_upperExceptionalSummableCocycle
    hblock hnonzero hneutral hsigma
  exact sixNodeUpperExceptionalSummableCocycleWitness_of_tailCocycleRawChartData_and_primaryTendsto
    hlam hblock hnonzero completion hcard factorData external hneutral
      hexternal hsigma hrootRho raw hord uniform hprimary

/-- Reflected concrete exceptional endpoint conclusion. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperRoot_tendsto_lowerEndpoint_of_tailCocycleRawChartData_and_primaryTendsto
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5))
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|))
    (raw : SixNodeLowerExceptionalTailCocycleRawChartData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn
        factorData external)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (uniform : UniformCurrentReturnRootNormalForm hord factorData)
    (hprimary : Tendsto (fun n ↦
      uniform.normalForm.coefficientSigma n -
        sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n) atTop (nhds 0)) :
    Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 3)) := by
  apply factorData.upperRoot_tendsto_lowerEndpoint_of_lowerExceptionalSummableCocycle
    hblock hnonzero hneutral hrho
  exact sixNodeLowerExceptionalSummableCocycleWitness_of_tailCocycleRawChartData_and_primaryTendsto
    hlam hblock hnonzero completion hcard factorData external hneutral
      hexternal hrho hrootSigma raw hord uniform hprimary

/-! ### Minimal payload for the sampled-primary route -/

/-- The continuity-rate primary comparison does not use the exact-return error field of `SixNodeUpperExceptionalTailCocycleLocalData`. This
is the exact descent payload consumed by that route. -/
structure SixNodeUpperExceptionalTailCocycleDescentData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) where
  kappa : ℕ → ℝ
  epsilon : ℕ → ℝ
  C : ℝ
  c : ℝ
  kappa_bounded : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K
  epsilon_tendsto_zero : Tendsto epsilon atTop (nhds 0)
  C_nonnegative : 0 ≤ C
  c_nonnegative : 0 ≤ c
  adapted_descent : SixNodeUpperExceptionalBoundaryDissipationAdaptedDescentInequality
    hlam completion hcard N factorData kappa
      (sixNodeUpperExceptionalTailCocycleRemainder
        hlam completion hcard N factorData C epsilon) c

/-- Reflected minimal descent payload. -/
structure SixNodeLowerExceptionalTailCocycleDescentData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) where
  kappa : ℕ → ℝ
  epsilon : ℕ → ℝ
  C : ℝ
  c : ℝ
  kappa_bounded : ∃ K : ℝ, ∀ᶠ n in atTop, |kappa n| ≤ K
  epsilon_tendsto_zero : Tendsto epsilon atTop (nhds 0)
  C_nonnegative : 0 ≤ C
  c_nonnegative : 0 ≤ c
  adapted_descent : SixNodeLowerExceptionalBoundaryDissipationAdaptedDescentInequality
    hlam completion hcard N factorData kappa
      (sixNodeLowerExceptionalTailCocycleRemainder
        hlam completion hcard N factorData C epsilon) c

/-- The actual upper-face input left after the exact cancellation:
the signed source, the two product groups, and the finite
external Taylor remainder. In particular, it contains no exact-return
first-variation premise. -/
structure SixNodeUpperExceptionalTailCocycleSourceProductData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) where
  ell : ℕ → ℝ
  f₂ : ℕ → ℝ
  c0 : ℝ
  sourceCoeff : ℝ
  kappaBound : ℝ
  fixedProductCoeff : ℝ
  changeProductCoeff : ℝ
  externalTaylorCoeff : ℝ
  c0_pos : 0 < c0
  sourceCoeff_nonnegative : 0 ≤ sourceCoeff
  kappaBound_nonnegative : 0 ≤ kappaBound
  fixedProductCoeff_nonnegative : 0 ≤ fixedProductCoeff
  changeProductCoeff_nonnegative : 0 ≤ changeProductCoeff
  externalTaylorCoeff_nonnegative : 0 ≤ externalTaylorCoeff
  ell_ne_zero : ∀ n, ell n ≠ 0
  kappa_bounded : ∀ n,
    |sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| ≤ kappaBound
  signedSource : SixNodeUpperExceptionalFaceCoefficientSignedSourceData
    hlam completion hcard N factorData f₂ c0 sourceCoeff
  correction_fixed_product : ∀ n,
    |sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder
        hlam completion hcard N factorData ell n| *
          |factorData.upperExceptionalPhysicalQ n| +
      |sixNodeUpperExceptionalOmittedMass
        hlam completion hcard N n| *
          |factorData.upperExceptionalPhysicalQ (n + 1) -
            factorData.upperExceptionalPhysicalQ n| +
      |sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N (n + 1) -
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n| *
          |factorData.upperExceptionalPhysicalQ (n + 1) -
            factorData.upperExceptionalPhysicalQ n| ≤
      fixedProductCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
        hlam completion hcard N factorData n
  correction_kappa_change : ∀ n,
    |sixNodeExceptionalAdaptedQuotientKappa f₂ ell (n + 1) -
        sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| *
        |sixNodeUpperExceptionalOmittedMass
          hlam completion hcard N (n + 1)| *
        |factorData.upperExceptionalPhysicalQ (n + 1)| ≤
      changeProductCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
        hlam completion hcard N factorData n
  externalTaylor : ∀ n,
    |sixNodeUpperExceptionalExternalTaylorRemainder
        hlam completion hcard N factorData n| ≤
      externalTaylorCoeff *
        weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ^ 2

/-- Reflected actual signed-source/product input. -/
structure SixNodeLowerExceptionalTailCocycleSourceProductData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) where
  ell : ℕ → ℝ
  f₂ : ℕ → ℝ
  c0 : ℝ
  sourceCoeff : ℝ
  kappaBound : ℝ
  fixedProductCoeff : ℝ
  changeProductCoeff : ℝ
  externalTaylorCoeff : ℝ
  c0_pos : 0 < c0
  sourceCoeff_nonnegative : 0 ≤ sourceCoeff
  kappaBound_nonnegative : 0 ≤ kappaBound
  fixedProductCoeff_nonnegative : 0 ≤ fixedProductCoeff
  changeProductCoeff_nonnegative : 0 ≤ changeProductCoeff
  externalTaylorCoeff_nonnegative : 0 ≤ externalTaylorCoeff
  ell_ne_zero : ∀ n, ell n ≠ 0
  kappa_bounded : ∀ n,
    |sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| ≤ kappaBound
  signedSource : SixNodeLowerExceptionalFaceCoefficientSignedSourceData
    hlam completion hcard N factorData f₂ c0 sourceCoeff
  correction_fixed_product : ∀ n,
    |sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder
        hlam completion hcard N factorData ell n| *
          |factorData.lowerExceptionalPhysicalQ n| +
      |sixNodeLowerExceptionalOmittedMass
        hlam completion hcard N n| *
          |factorData.lowerExceptionalPhysicalQ (n + 1) -
            factorData.lowerExceptionalPhysicalQ n| +
      |sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N (n + 1) -
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n| *
          |factorData.lowerExceptionalPhysicalQ (n + 1) -
            factorData.lowerExceptionalPhysicalQ n| ≤
      fixedProductCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
        hlam completion hcard N factorData n
  correction_kappa_change : ∀ n,
    |sixNodeExceptionalAdaptedQuotientKappa f₂ ell (n + 1) -
        sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| *
        |sixNodeLowerExceptionalOmittedMass
          hlam completion hcard N (n + 1)| *
        |factorData.lowerExceptionalPhysicalQ (n + 1)| ≤
      changeProductCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
        hlam completion hcard N factorData n
  externalTaylor : ∀ n,
    |sixNodeLowerExceptionalExternalTaylorRemainder
        hlam completion hcard N factorData n| ≤
      externalTaylorCoeff *
        weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ^ 2

/-- The upper source and product bounds imply the
minimal descent payload. This is the cancellation and
Young-absorption step, with the already-proved finite-external Taylor
estimate as its only remainder input. -/
theorem SixNodeUpperExceptionalTailCocycleSourceProductData.toDescentData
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
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (data : SixNodeUpperExceptionalTailCocycleSourceProductData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData) :
    Nonempty (SixNodeUpperExceptionalTailCocycleDescentData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData) := by
  let kappa := sixNodeExceptionalAdaptedQuotientKappa data.f₂ data.ell
  let correctionCoeff :=
    data.kappaBound * data.fixedProductCoeff + data.changeProductCoeff
  let chartCoeff := data.sourceCoeff + correctionCoeff
  let eta := data.c0 / 2
  let small : ℕ → iota → ℝ := fun _ _ ↦ 0
  let remainder := sixNodeUpperExceptionalExternalTaylorRemainder
    hlam completion hcard N factorData
  let remainderCoeff :=
    sixNodeExceptionalRootGapFiniteRemainderCoefficient
      completion N data.externalTaylorCoeff small
  let epsilon := sixNodeUpperExceptionalTailCocycleSmallCoefficient
    hlam completion hcard N factorData chartCoeff remainderCoeff
  let descentCoeff := chartCoeff + chartCoeff ^ 2 *
    (orderedCompletionSpectrum hlam completion hcard 2 -
      orderedCompletionSpectrum hlam completion hcard 1) ^ 2 / (4 * eta)
  let coercivity := data.c0 - eta
  have hcorrectionCoeff : 0 ≤ correctionCoeff := by
    dsimp only [correctionCoeff]
    exact add_nonneg
      (mul_nonneg data.kappaBound_nonnegative
        data.fixedProductCoeff_nonnegative)
      data.changeProductCoeff_nonnegative
  have hchartCoeff : 0 ≤ chartCoeff := by
    dsimp only [chartCoeff]
    exact add_nonneg data.sourceCoeff_nonnegative hcorrectionCoeff
  have heta : 0 < eta := by
    dsimp only [eta]
    linarith [data.c0_pos]
  have hcoercivity : 0 ≤ coercivity := by
    dsimp only [coercivity, eta]
    linarith [data.c0_pos]
  have hdescentCoeff : 0 ≤ descentCoeff := by
    dsimp only [descentCoeff]
    positivity
  have hcorrection : ∀ n,
      sixNodeUpperExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData data.ell kappa n ≤
        correctionCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n := by
    simpa only [kappa, correctionCoeff] using
      factorData.upperExceptionalAdaptedQuotientCorrectionEnvelope_of_componentBounds
        hlam completion hcard data.ell
          (sixNodeExceptionalAdaptedQuotientKappa data.f₂ data.ell)
          data.kappaBound data.fixedProductCoeff data.changeProductCoeff
          data.kappaBound_nonnegative data.fixedProductCoeff_nonnegative
          data.changeProductCoeff_nonnegative data.kappa_bounded
          data.correction_fixed_product data.correction_kappa_change
  have hliteral : ∀ n,
      sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData data.f₂ n +
        sixNodeUpperExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData data.ell kappa n ≤
      -data.c0 *
          (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        chartCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n +
        |remainder n| := by
    simpa only [kappa, chartCoeff, remainder] using
      factorData.upperExceptionalLiteralProductEnvelope_of_signedSourceData_and_correction
        hlam completion hcard data.ell data.f₂
          (sixNodeExceptionalAdaptedQuotientKappa data.f₂ data.ell)
          data.c0 data.sourceCoeff correctionCoeff
          data.sourceCoeff_nonnegative data.signedSource hcorrection
  have hsmall : ∀ i,
      Tendsto (fun n ↦ small n i) atTop (nhds 0) := by
    intro i
    simp only [small, tendsto_const_nhds_iff]
  have hraw : ∀ n, |remainder n| ≤
      data.externalTaylorCoeff *
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ^ 2 +
        ∑ i, |small n i| *
          sixNodeCompletionExternalMass completion (N + n) i := by
    intro n
    simpa only [remainder, small, abs_zero, zero_mul, Finset.sum_const_zero,
      add_zero] using data.externalTaylor n
  have hproductEnvelope : ∀ n,
      sixNodeUpperExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData data.f₂ n +
        sixNodeUpperExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData data.ell kappa n ≤
      -data.c0 *
          (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        chartCoeff *
          (sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              (sixNodeUpperExceptionalPivotDissipation
                  (orderedCompletionSpectrum hlam completion hcard) rho n *
                  factorData.upperExceptionalPhysicalA n ^ 2 +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) +
            sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n ^ 2 *
              factorData.upperExceptionalPhysicalQ n ^ 2 +
            sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeUpperExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) rho n *
              |factorData.upperExceptionalPhysicalA n *
                factorData.upperExceptionalPhysicalQ n| +
            (|factorData.upperExceptionalPhysicalA n| +
                |factorData.upperExceptionalPhysicalQ n| +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) *
              sixNodeUpperExceptionalTailEnergy
                hlam completion hcard N factorData n) +
        |remainder n| := by
    intro n
    simpa only [sixNodeUpperExceptionalFactoredProductEnvelope] using hliteral n
  obtain ⟨hepsilon, hdescent⟩ :=
    factorData.upperExceptionalBoundaryDissipationAdaptedDescent_of_literalProductEnvelope_and_finiteExternalTaylor
      hlam hblock hnonzero completion hcard hsigma data.ell data.f₂
        small remainder data.c0 chartCoeff data.externalTaylorCoeff eta
        data.ell_ne_zero hchartCoeff data.externalTaylorCoeff_nonnegative
        heta hsmall hraw hproductEnvelope
  refine ⟨{
    kappa := kappa
    epsilon := epsilon
    C := descentCoeff
    c := coercivity
    kappa_bounded := ⟨data.kappaBound, Filter.Eventually.of_forall ?_⟩
    epsilon_tendsto_zero := ?_
    C_nonnegative := hdescentCoeff
    c_nonnegative := hcoercivity
    adapted_descent := ?_ }⟩
  · intro n
    simpa only [kappa] using data.kappa_bounded n
  · simpa only [epsilon, remainderCoeff, small] using hepsilon
  · simpa only [kappa, epsilon, remainderCoeff, small, descentCoeff,
      chartCoeff, correctionCoeff, eta, coercivity] using hdescent

/-- Reflected reduction. -/
theorem SixNodeLowerExceptionalTailCocycleSourceProductData.toDescentData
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
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (data : SixNodeLowerExceptionalTailCocycleSourceProductData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData) :
    Nonempty (SixNodeLowerExceptionalTailCocycleDescentData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData) := by
  let kappa := sixNodeExceptionalAdaptedQuotientKappa data.f₂ data.ell
  let correctionCoeff :=
    data.kappaBound * data.fixedProductCoeff + data.changeProductCoeff
  let chartCoeff := data.sourceCoeff + correctionCoeff
  let eta := data.c0 / 2
  let small : ℕ → iota → ℝ := fun _ _ ↦ 0
  let remainder := sixNodeLowerExceptionalExternalTaylorRemainder
    hlam completion hcard N factorData
  let remainderCoeff :=
    sixNodeExceptionalRootGapFiniteRemainderCoefficient
      completion N data.externalTaylorCoeff small
  let epsilon := sixNodeLowerExceptionalTailCocycleSmallCoefficient
    hlam completion hcard N factorData chartCoeff remainderCoeff
  let descentCoeff := chartCoeff + chartCoeff ^ 2 *
    (orderedCompletionSpectrum hlam completion hcard 4 -
      orderedCompletionSpectrum hlam completion hcard 3) ^ 2 / (4 * eta)
  let coercivity := data.c0 - eta
  have hcorrectionCoeff : 0 ≤ correctionCoeff := by
    dsimp only [correctionCoeff]
    exact add_nonneg
      (mul_nonneg data.kappaBound_nonnegative
        data.fixedProductCoeff_nonnegative)
      data.changeProductCoeff_nonnegative
  have hchartCoeff : 0 ≤ chartCoeff := by
    dsimp only [chartCoeff]
    exact add_nonneg data.sourceCoeff_nonnegative hcorrectionCoeff
  have heta : 0 < eta := by
    dsimp only [eta]
    linarith [data.c0_pos]
  have hcoercivity : 0 ≤ coercivity := by
    dsimp only [coercivity, eta]
    linarith [data.c0_pos]
  have hdescentCoeff : 0 ≤ descentCoeff := by
    dsimp only [descentCoeff]
    positivity
  have hcorrection : ∀ n,
      sixNodeLowerExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData data.ell kappa n ≤
        correctionCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n := by
    simpa only [kappa, correctionCoeff] using
      factorData.lowerExceptionalAdaptedQuotientCorrectionEnvelope_of_componentBounds
        hlam completion hcard data.ell
          (sixNodeExceptionalAdaptedQuotientKappa data.f₂ data.ell)
          data.kappaBound data.fixedProductCoeff data.changeProductCoeff
          data.kappaBound_nonnegative data.fixedProductCoeff_nonnegative
          data.changeProductCoeff_nonnegative data.kappa_bounded
          data.correction_fixed_product data.correction_kappa_change
  have hliteral : ∀ n,
      sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData data.f₂ n +
        sixNodeLowerExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData data.ell kappa n ≤
      -data.c0 *
          (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        chartCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n +
        |remainder n| := by
    simpa only [kappa, chartCoeff, remainder] using
      factorData.lowerExceptionalLiteralProductEnvelope_of_signedSourceData_and_correction
        hlam completion hcard data.ell data.f₂
          (sixNodeExceptionalAdaptedQuotientKappa data.f₂ data.ell)
          data.c0 data.sourceCoeff correctionCoeff
          data.sourceCoeff_nonnegative data.signedSource hcorrection
  have hsmall : ∀ i,
      Tendsto (fun n ↦ small n i) atTop (nhds 0) := by
    intro i
    simp only [small, tendsto_const_nhds_iff]
  have hraw : ∀ n, |remainder n| ≤
      data.externalTaylorCoeff *
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ^ 2 +
        ∑ i, |small n i| *
          sixNodeCompletionExternalMass completion (N + n) i := by
    intro n
    simpa only [remainder, small, abs_zero, zero_mul, Finset.sum_const_zero,
      add_zero] using data.externalTaylor n
  have hproductEnvelope : ∀ n,
      sixNodeLowerExceptionalFaceCoefficientQIncrementRemainder
          hlam completion hcard N factorData data.f₂ n +
        sixNodeLowerExceptionalProductCorrectionEnvelope
          hlam completion hcard N factorData data.ell kappa n ≤
      -data.c0 *
          (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2 +
            weightOutsideMass completion.completion
              (spectralWeight (y (2 * (N + n))))) +
        chartCoeff *
          (sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              (sixNodeLowerExceptionalPivotDissipation
                  (orderedCompletionSpectrum hlam completion hcard) sigma n *
                  factorData.lowerExceptionalPhysicalA n ^ 2 +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) +
            sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n ^ 2 *
              factorData.lowerExceptionalPhysicalQ n ^ 2 +
            sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeLowerExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) sigma n *
              |factorData.lowerExceptionalPhysicalA n *
                factorData.lowerExceptionalPhysicalQ n| +
            (|factorData.lowerExceptionalPhysicalA n| +
                |factorData.lowerExceptionalPhysicalQ n| +
                weightOutsideMass completion.completion
                  (spectralWeight (y (2 * (N + n))))) *
              sixNodeLowerExceptionalTailEnergy
                hlam completion hcard N factorData n) +
        |remainder n| := by
    intro n
    simpa only [sixNodeLowerExceptionalFactoredProductEnvelope] using hliteral n
  obtain ⟨hepsilon, hdescent⟩ :=
    factorData.lowerExceptionalBoundaryDissipationAdaptedDescent_of_literalProductEnvelope_and_finiteExternalTaylor
      hlam hblock hnonzero completion hcard hrho data.ell data.f₂
        small remainder data.c0 chartCoeff data.externalTaylorCoeff eta
        data.ell_ne_zero hchartCoeff data.externalTaylorCoeff_nonnegative
        heta hsmall hraw hproductEnvelope
  refine ⟨{
    kappa := kappa
    epsilon := epsilon
    C := descentCoeff
    c := coercivity
    kappa_bounded := ⟨data.kappaBound, Filter.Eventually.of_forall ?_⟩
    epsilon_tendsto_zero := ?_
    C_nonnegative := hdescentCoeff
    c_nonnegative := hcoercivity
    adapted_descent := ?_ }⟩
  · intro n
    simpa only [kappa] using data.kappa_bounded n
  · simpa only [epsilon, remainderCoeff, small] using hepsilon
  · simpa only [kappa, epsilon, remainderCoeff, small, descentCoeff,
      chartCoeff, correctionCoeff, eta, coercivity] using hdescent

/-- Forget the exact-return fields that are irrelevant once primary
tracking is available. -/
def SixNodeUpperExceptionalTailCocycleLocalData.toDescentData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota)
    (data : SixNodeUpperExceptionalTailCocycleLocalData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn
        factorData external) :
    SixNodeUpperExceptionalTailCocycleDescentData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData :=
  { kappa := data.kappa
    epsilon := data.epsilon
    C := data.C
    c := data.c
    kappa_bounded := data.kappa_bounded
    epsilon_tendsto_zero := data.epsilon_tendsto_zero
    C_nonnegative := data.C_nonnegative
    c_nonnegative := data.c_nonnegative
    adapted_descent := data.adapted_descent }

/-- Reflected forgetful map. -/
def SixNodeLowerExceptionalTailCocycleLocalData.toDescentData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (external : iota)
    (data : SixNodeLowerExceptionalTailCocycleLocalData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn
        factorData external) :
    SixNodeLowerExceptionalTailCocycleDescentData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData :=
  { kappa := data.kappa
    epsilon := data.epsilon
    C := data.C
    c := data.c
    kappa_bounded := data.kappa_bounded
    epsilon_tendsto_zero := data.epsilon_tendsto_zero
    C_nonnegative := data.C_nonnegative
    c_nonnegative := data.c_nonnegative
    adapted_descent := data.adapted_descent }

/-- The upper descent plus sampled-primary convergence is
already the complete exceptional cocycle input. -/
def sixNodeUpperExceptionalSummableCocycleWitness_of_tailCocycleDescentData_and_primaryTendsto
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1))
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (data : SixNodeUpperExceptionalTailCocycleDescentData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (uniform : UniformCurrentReturnRootNormalForm hord factorData)
    (hprimary : Tendsto (fun n ↦
      uniform.normalForm.coefficientRho n -
        sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n) atTop (nhds 0)) :
    SixNodeUpperExceptionalSummableCocycleWitness
      hlam completion hcard N rho external :=
  factorData.upperExceptionalSummableCocycleWitness_of_tailCocycle_and_primaryTendsto
    hlam hblock hnonzero completion hcard external hneutral hexternal
      hsigma hrootRho data.kappa data.epsilon data.C data.c
      data.kappa_bounded data.epsilon_tendsto_zero data.C_nonnegative
      data.c_nonnegative data.adapted_descent hord uniform hprimary

/-- Reflected direct consumer of the minimal descent. -/
def sixNodeLowerExceptionalSummableCocycleWitness_of_tailCocycleDescentData_and_primaryTendsto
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5))
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|))
    (data : SixNodeLowerExceptionalTailCocycleDescentData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (uniform : UniformCurrentReturnRootNormalForm hord factorData)
    (hprimary : Tendsto (fun n ↦
      uniform.normalForm.coefficientSigma n -
        sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n) atTop (nhds 0)) :
    SixNodeLowerExceptionalSummableCocycleWitness
      hlam completion hcard N sigma external :=
  factorData.lowerExceptionalSummableCocycleWitness_of_tailCocycle_and_primaryTendsto
    hlam hblock hnonzero completion hcard external hneutral hexternal
      hrho hrootSigma data.kappa data.epsilon data.C data.c
      data.kappa_bounded data.epsilon_tendsto_zero data.C_nonnegative
      data.c_nonnegative data.adapted_descent hord uniform hprimary

/-- Upper data feeds the sampled-primary witness;
no canonical exact-return estimate is required. -/
noncomputable def sixNodeUpperExceptionalSummableCocycleWitness_of_tailCocycleSourceProductData_and_primaryTendsto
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1))
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (raw : SixNodeUpperExceptionalTailCocycleSourceProductData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (uniform : UniformCurrentReturnRootNormalForm hord factorData)
    (hprimary : Tendsto (fun n ↦
      uniform.normalForm.coefficientRho n -
        sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n) atTop (nhds 0)) :
    SixNodeUpperExceptionalSummableCocycleWitness
      hlam completion hcard N rho external :=
  let descent := Classical.choice
    (raw.toDescentData hlam hblock hnonzero completion hcard
      factorData hsigma)
  sixNodeUpperExceptionalSummableCocycleWitness_of_tailCocycleDescentData_and_primaryTendsto
    hlam hblock hnonzero completion hcard factorData external hneutral
      hexternal hsigma hrootRho descent hord uniform hprimary

/-- Reflected sampled-primary witness. -/
noncomputable def sixNodeLowerExceptionalSummableCocycleWitness_of_tailCocycleSourceProductData_and_primaryTendsto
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5))
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|))
    (raw : SixNodeLowerExceptionalTailCocycleSourceProductData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (uniform : UniformCurrentReturnRootNormalForm hord factorData)
    (hprimary : Tendsto (fun n ↦
      uniform.normalForm.coefficientSigma n -
        sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n) atTop (nhds 0)) :
    SixNodeLowerExceptionalSummableCocycleWitness
      hlam completion hcard N sigma external :=
  let descent := Classical.choice
    (raw.toDescentData hlam hblock hnonzero completion hcard
      factorData hrho)
  sixNodeLowerExceptionalSummableCocycleWitness_of_tailCocycleDescentData_and_primaryTendsto
    hlam hblock hnonzero completion hcard factorData external hneutral
      hexternal hrho hrootSigma descent hord uniform hprimary

/-- Concrete upper exceptional endpoint convergence from exactly the
source/product chart data and the sampled-primary normal form. -/
theorem SixNodePseudoOrbitFactorSequenceData.lowerRoot_tendsto_upperEndpoint_of_tailCocycleSourceProductData_and_primaryTendsto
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 0)
      (orderedCompletionSpectrum hlam completion hcard 1))
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (hrootRho : Summable (fun n ↦ |rho (n + 1) - rhoReturn n|))
    (raw : SixNodeUpperExceptionalTailCocycleSourceProductData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (uniform : UniformCurrentReturnRootNormalForm hord factorData)
    (hprimary : Tendsto (fun n ↦
      uniform.normalForm.coefficientRho n -
        sixNodeUpperExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n) atTop (nhds 0)) :
    Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 2)) := by
  apply factorData.lowerRoot_tendsto_upperEndpoint_of_upperExceptionalSummableCocycle
    hblock hnonzero hneutral hsigma
  exact sixNodeUpperExceptionalSummableCocycleWitness_of_tailCocycleSourceProductData_and_primaryTendsto
    hlam hblock hnonzero completion hcard factorData external hneutral
      hexternal hsigma hrootRho raw hord uniform hprimary

/-- Reflected concrete endpoint convergence. -/
theorem SixNodePseudoOrbitFactorSequenceData.upperRoot_tendsto_lowerEndpoint_of_tailCocycleSourceProductData_and_primaryTendsto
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
    (hexternal : lam external ∈ Ioo
      (orderedCompletionSpectrum hlam completion hcard 4)
      (orderedCompletionSpectrum hlam completion hcard 5))
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (hrootSigma : Summable (fun n ↦ |sigma (n + 1) - sigmaReturn n|))
    (raw : SixNodeLowerExceptionalTailCocycleSourceProductData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (uniform : UniformCurrentReturnRootNormalForm hord factorData)
    (hprimary : Tendsto (fun n ↦
      uniform.normalForm.coefficientSigma n -
        sixNodeLowerExceptionalDynamicRootPrincipalCoefficient
          hlam completion hcard factorData n) atTop (nhds 0)) :
    Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 3)) := by
  apply factorData.upperRoot_tendsto_lowerEndpoint_of_lowerExceptionalSummableCocycle
    hblock hnonzero hneutral hrho
  exact sixNodeLowerExceptionalSummableCocycleWitness_of_tailCocycleSourceProductData_and_primaryTendsto
    hlam hblock hnonzero completion hcard factorData external hneutral
      hexternal hrho hrootSigma raw hord uniform hprimary

/-! ### Common-tail construction of the reduced source/product payload -/

/-- One tail shift turns the eventual upper estimates into
the all-indexed reduced payload. -/
theorem exists_completionTail_upperExceptionalTailCocycleSourceProductData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell f₂ : ℕ → ℝ)
    (c0 sourceCoeff kappaBound fixedProductCoeff changeProductCoeff
      externalTaylorCoeff : ℝ)
    (hc0 : 0 < c0)
    (hsourceCoeff : 0 ≤ sourceCoeff)
    (hkappaBound : 0 ≤ kappaBound)
    (hfixedProductCoeff : 0 ≤ fixedProductCoeff)
    (hchangeProductCoeff : 0 ≤ changeProductCoeff)
    (hexternalTaylorCoeff : 0 ≤ externalTaylorCoeff)
    (hell : ∀ᶠ n in atTop, ell n ≠ 0)
    (hkappa : ∀ᶠ n in atTop,
      |sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| ≤ kappaBound)
    (hintrinsic : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n ≤
        -c0 *
            (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2) +
          sourceCoeff *
            (sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeUpperExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) rho n *
              |factorData.upperExceptionalPhysicalA n *
                factorData.upperExceptionalPhysicalQ n|))
    (hexternal : ∀ᶠ n in atTop,
      c0 * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ≤
        ∑ i, sixNodeUpperExceptionalExternalSourceCoefficient
            hlam completion hcard N factorData n i *
          sixNodeCompletionExternalMass completion (N + n) i)
    (hfixed : ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData ell n| *
            |factorData.upperExceptionalPhysicalQ n| +
        |sixNodeUpperExceptionalOmittedMass
          hlam completion hcard N n| *
            |factorData.upperExceptionalPhysicalQ (n + 1) -
              factorData.upperExceptionalPhysicalQ n| +
        |sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N (n + 1) -
            sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n| *
            |factorData.upperExceptionalPhysicalQ (n + 1) -
              factorData.upperExceptionalPhysicalQ n| ≤
        fixedProductCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n)
    (hchange : ∀ᶠ n in atTop,
      |sixNodeExceptionalAdaptedQuotientKappa f₂ ell (n + 1) -
          sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| *
          |sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N (n + 1)| *
          |factorData.upperExceptionalPhysicalQ (n + 1)| ≤
        changeProductCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n)
    (hTaylor : ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalExternalTaylorRemainder
          hlam completion hcard N factorData n| ≤
        externalTaylorCoeff *
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ^ 2) :
    ∃ M : ℕ, Nonempty (SixNodeUpperExceptionalTailCocycleSourceProductData
      hlam completion hcard (N + M)
      (fun n ↦ rho (M + n)) (fun n ↦ sigma (M + n))
      (fun n ↦ rhoReturn (M + n)) (fun n ↦ sigmaReturn (M + n))
      (factorData.completionTail hlam completion hcard M)) := by
  have hall : ∀ᶠ n in atTop,
      ell n ≠ 0 ∧
      |sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| ≤ kappaBound ∧
      sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n ≤
        -c0 *
            (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2) +
          sourceCoeff *
            (sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeUpperExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) rho n *
              |factorData.upperExceptionalPhysicalA n *
                factorData.upperExceptionalPhysicalQ n|) ∧
      c0 * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ≤
        ∑ i, sixNodeUpperExceptionalExternalSourceCoefficient
            hlam completion hcard N factorData n i *
          sixNodeCompletionExternalMass completion (N + n) i ∧
      (|sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData ell n| *
            |factorData.upperExceptionalPhysicalQ n| +
        |sixNodeUpperExceptionalOmittedMass
          hlam completion hcard N n| *
            |factorData.upperExceptionalPhysicalQ (n + 1) -
              factorData.upperExceptionalPhysicalQ n| +
        |sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N (n + 1) -
            sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n| *
            |factorData.upperExceptionalPhysicalQ (n + 1) -
              factorData.upperExceptionalPhysicalQ n| ≤
        fixedProductCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n) ∧
      (|sixNodeExceptionalAdaptedQuotientKappa f₂ ell (n + 1) -
          sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| *
          |sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N (n + 1)| *
          |factorData.upperExceptionalPhysicalQ (n + 1)| ≤
        changeProductCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n) ∧
      |sixNodeUpperExceptionalExternalTaylorRemainder
          hlam completion hcard N factorData n| ≤
        externalTaylorCoeff *
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ^ 2 := by
    filter_upwards [hell, hkappa, hintrinsic, hexternal, hfixed, hchange,
      hTaylor] with n h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp hall
  refine ⟨M, ⟨{
    ell := fun n ↦ ell (M + n)
    f₂ := fun n ↦ f₂ (M + n)
    c0 := c0
    sourceCoeff := sourceCoeff
    kappaBound := kappaBound
    fixedProductCoeff := fixedProductCoeff
    changeProductCoeff := changeProductCoeff
    externalTaylorCoeff := externalTaylorCoeff
    c0_pos := hc0
    sourceCoeff_nonnegative := hsourceCoeff
    kappaBound_nonnegative := hkappaBound
    fixedProductCoeff_nonnegative := hfixedProductCoeff
    changeProductCoeff_nonnegative := hchangeProductCoeff
    externalTaylorCoeff_nonnegative := hexternalTaylorCoeff
    ell_ne_zero := by
      intro n
      exact (hM (M + n) (Nat.le_add_right M n)).1
    kappa_bounded := by
      intro n
      have hn := (hM (M + n) (Nat.le_add_right M n)).2.1
      simpa [sixNodeExceptionalAdaptedQuotientKappa] using hn
    signedSource := {
      intrinsic_coercive := by
        intro n
        have hn := (hM (M + n) (Nat.le_add_right M n)).2.2.1
        simpa [sixNodeUpperExceptionalPivotDissipation, Nat.add_assoc] using hn
      external_coercive := by
        intro n
        have hn := (hM (M + n) (Nat.le_add_right M n)).2.2.2.1
        simpa [sixNodeUpperExceptionalExternalSourceCoefficient,
          Nat.add_assoc] using hn }
    correction_fixed_product := by
      intro n
      have hn := (hM (M + n) (Nat.le_add_right M n)).2.2.2.2.1
      simpa [Nat.add_assoc] using hn
    correction_kappa_change := by
      intro n
      have hn := (hM (M + n) (Nat.le_add_right M n)).2.2.2.2.2.1
      simpa [sixNodeExceptionalAdaptedQuotientKappa, Nat.add_assoc] using hn
    externalTaylor := by
      intro n
      have hn := (hM (M + n) (Nat.le_add_right M n)).2.2.2.2.2.2
      simpa [Nat.add_assoc] using hn
  }⟩⟩

/-- Reflected common-tail construction of the reduced payload. -/
theorem exists_completionTail_lowerExceptionalTailCocycleSourceProductData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (ell f₂ : ℕ → ℝ)
    (c0 sourceCoeff kappaBound fixedProductCoeff changeProductCoeff
      externalTaylorCoeff : ℝ)
    (hc0 : 0 < c0)
    (hsourceCoeff : 0 ≤ sourceCoeff)
    (hkappaBound : 0 ≤ kappaBound)
    (hfixedProductCoeff : 0 ≤ fixedProductCoeff)
    (hchangeProductCoeff : 0 ≤ changeProductCoeff)
    (hexternalTaylorCoeff : 0 ≤ externalTaylorCoeff)
    (hell : ∀ᶠ n in atTop, ell n ≠ 0)
    (hkappa : ∀ᶠ n in atTop,
      |sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| ≤ kappaBound)
    (hintrinsic : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n ≤
        -c0 *
            (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2) +
          sourceCoeff *
            (sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeLowerExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) sigma n *
              |factorData.lowerExceptionalPhysicalA n *
                factorData.lowerExceptionalPhysicalQ n|))
    (hexternal : ∀ᶠ n in atTop,
      c0 * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ≤
        ∑ i, sixNodeLowerExceptionalExternalSourceCoefficient
            hlam completion hcard N factorData n i *
          sixNodeCompletionExternalMass completion (N + n) i)
    (hfixed : ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData ell n| *
            |factorData.lowerExceptionalPhysicalQ n| +
        |sixNodeLowerExceptionalOmittedMass
          hlam completion hcard N n| *
            |factorData.lowerExceptionalPhysicalQ (n + 1) -
              factorData.lowerExceptionalPhysicalQ n| +
        |sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N (n + 1) -
            sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n| *
            |factorData.lowerExceptionalPhysicalQ (n + 1) -
              factorData.lowerExceptionalPhysicalQ n| ≤
        fixedProductCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n)
    (hchange : ∀ᶠ n in atTop,
      |sixNodeExceptionalAdaptedQuotientKappa f₂ ell (n + 1) -
          sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| *
          |sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N (n + 1)| *
          |factorData.lowerExceptionalPhysicalQ (n + 1)| ≤
        changeProductCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n)
    (hTaylor : ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalExternalTaylorRemainder
          hlam completion hcard N factorData n| ≤
        externalTaylorCoeff *
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ^ 2) :
    ∃ M : ℕ, Nonempty (SixNodeLowerExceptionalTailCocycleSourceProductData
      hlam completion hcard (N + M)
      (fun n ↦ rho (M + n)) (fun n ↦ sigma (M + n))
      (fun n ↦ rhoReturn (M + n)) (fun n ↦ sigmaReturn (M + n))
      (factorData.completionTail hlam completion hcard M)) := by
  have hall : ∀ᶠ n in atTop,
      ell n ≠ 0 ∧
      |sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| ≤ kappaBound ∧
      sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n ≤
        -c0 *
            (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2) +
          sourceCoeff *
            (sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeLowerExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) sigma n *
              |factorData.lowerExceptionalPhysicalA n *
                factorData.lowerExceptionalPhysicalQ n|) ∧
      c0 * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ≤
        ∑ i, sixNodeLowerExceptionalExternalSourceCoefficient
            hlam completion hcard N factorData n i *
          sixNodeCompletionExternalMass completion (N + n) i ∧
      (|sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData ell n| *
            |factorData.lowerExceptionalPhysicalQ n| +
        |sixNodeLowerExceptionalOmittedMass
          hlam completion hcard N n| *
            |factorData.lowerExceptionalPhysicalQ (n + 1) -
              factorData.lowerExceptionalPhysicalQ n| +
        |sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N (n + 1) -
            sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n| *
            |factorData.lowerExceptionalPhysicalQ (n + 1) -
              factorData.lowerExceptionalPhysicalQ n| ≤
        fixedProductCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n) ∧
      (|sixNodeExceptionalAdaptedQuotientKappa f₂ ell (n + 1) -
          sixNodeExceptionalAdaptedQuotientKappa f₂ ell n| *
          |sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N (n + 1)| *
          |factorData.lowerExceptionalPhysicalQ (n + 1)| ≤
        changeProductCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n) ∧
      |sixNodeLowerExceptionalExternalTaylorRemainder
          hlam completion hcard N factorData n| ≤
        externalTaylorCoeff *
          weightOutsideMass completion.completion
            (spectralWeight (y (2 * (N + n)))) ^ 2 := by
    filter_upwards [hell, hkappa, hintrinsic, hexternal, hfixed, hchange,
      hTaylor] with n h1 h2 h3 h4 h5 h6 h7
    exact ⟨h1, h2, h3, h4, h5, h6, h7⟩
  obtain ⟨M, hM⟩ := eventually_atTop.mp hall
  refine ⟨M, ⟨{
    ell := fun n ↦ ell (M + n)
    f₂ := fun n ↦ f₂ (M + n)
    c0 := c0
    sourceCoeff := sourceCoeff
    kappaBound := kappaBound
    fixedProductCoeff := fixedProductCoeff
    changeProductCoeff := changeProductCoeff
    externalTaylorCoeff := externalTaylorCoeff
    c0_pos := hc0
    sourceCoeff_nonnegative := hsourceCoeff
    kappaBound_nonnegative := hkappaBound
    fixedProductCoeff_nonnegative := hfixedProductCoeff
    changeProductCoeff_nonnegative := hchangeProductCoeff
    externalTaylorCoeff_nonnegative := hexternalTaylorCoeff
    ell_ne_zero := by
      intro n
      exact (hM (M + n) (Nat.le_add_right M n)).1
    kappa_bounded := by
      intro n
      have hn := (hM (M + n) (Nat.le_add_right M n)).2.1
      simpa [sixNodeExceptionalAdaptedQuotientKappa] using hn
    signedSource := {
      intrinsic_coercive := by
        intro n
        have hn := (hM (M + n) (Nat.le_add_right M n)).2.2.1
        simpa [sixNodeLowerExceptionalPivotDissipation, Nat.add_assoc] using hn
      external_coercive := by
        intro n
        have hn := (hM (M + n) (Nat.le_add_right M n)).2.2.2.1
        simpa [sixNodeLowerExceptionalExternalSourceCoefficient,
          Nat.add_assoc] using hn }
    correction_fixed_product := by
      intro n
      have hn := (hM (M + n) (Nat.le_add_right M n)).2.2.2.2.1
      simpa [Nat.add_assoc] using hn
    correction_kappa_change := by
      intro n
      have hn := (hM (M + n) (Nat.le_add_right M n)).2.2.2.2.2.1
      simpa [sixNodeExceptionalAdaptedQuotientKappa, Nat.add_assoc] using hn
    externalTaylor := by
      intro n
      have hn := (hM (M + n) (Nat.le_add_right M n)).2.2.2.2.2.2
      simpa [Nat.add_assoc] using hn
  }⟩⟩

/-! ### Actual external-field and adapters for the reduced payload -/

/-- Existing completion compactness discharges the upper external source,
external Taylor, `ell ≠ 0`, and bounded-`kappa` fields. Thus only the
intrinsic Taylor coefficient and the two raw products remain. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_completionTail_upperExceptionalTailCocycleSourceProductData_of_actualExternal_LinearCoefficient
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
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      lam k < orderedCompletionSpectrum hlam completion hcard 3)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    (f₂ : ℕ → ℝ)
    (hf₂ : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, |f₂ n| ≤ B)
    (cIntrinsic sourceCoeff fixedProductCoeff changeProductCoeff : ℝ)
    (hcIntrinsic : 0 < cIntrinsic)
    (hsourceCoeff : 0 ≤ sourceCoeff)
    (hfixedProductCoeff : 0 ≤ fixedProductCoeff)
    (hchangeProductCoeff : 0 ≤ changeProductCoeff)
    (hintrinsic : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n ≤
        -cIntrinsic *
            (sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
              factorData.upperExceptionalPhysicalA n ^ 2) +
          sourceCoeff *
            (sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeUpperExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) rho n *
              |factorData.upperExceptionalPhysicalA n *
                factorData.upperExceptionalPhysicalQ n|))
    (hfixed : ∀ᶠ n in atTop,
      |sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData
            (fun j ↦ sixNodeUpperExceptionalEnergySlope
              (orderedCompletionSpectrum hlam completion hcard)
              completion.energy (sigma j)) n| *
            |factorData.upperExceptionalPhysicalQ n| +
        |sixNodeUpperExceptionalOmittedMass
          hlam completion hcard N n| *
            |factorData.upperExceptionalPhysicalQ (n + 1) -
              factorData.upperExceptionalPhysicalQ n| +
        |sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N (n + 1) -
            sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n| *
            |factorData.upperExceptionalPhysicalQ (n + 1) -
              factorData.upperExceptionalPhysicalQ n| ≤
        fixedProductCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n)
    (hchange : ∀ᶠ n in atTop,
      |sixNodeExceptionalAdaptedQuotientKappa f₂
            (fun j ↦ sixNodeUpperExceptionalEnergySlope
              (orderedCompletionSpectrum hlam completion hcard)
              completion.energy (sigma j)) (n + 1) -
          sixNodeExceptionalAdaptedQuotientKappa f₂
            (fun j ↦ sixNodeUpperExceptionalEnergySlope
              (orderedCompletionSpectrum hlam completion hcard)
              completion.energy (sigma j)) n| *
          |sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N (n + 1)| *
          |factorData.upperExceptionalPhysicalQ (n + 1)| ≤
        changeProductCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n) :
    ∃ M : ℕ, Nonempty (SixNodeUpperExceptionalTailCocycleSourceProductData
      hlam completion hcard (N + M)
      (fun n ↦ rho (M + n)) (fun n ↦ sigma (M + n))
      (fun n ↦ rhoReturn (M + n)) (fun n ↦ sigmaReturn (M + n))
      (factorData.completionTail hlam completion hcard M)) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let ell : ℕ → ℝ := fun n ↦
    sixNodeUpperExceptionalEnergySlope mu completion.energy (sigma n)
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  obtain ⟨cExternal, A, hcExternal, hA, hexternal, hTaylor⟩ :=
    factorData.exists_eventually_upperExceptionalActualExternalFields
      hlam hblock hnonzero completion hcard hneutral hside
  obtain ⟨kappaBound, hkappaBound, hkappa⟩ :=
    exists_eventually_upperExceptionalAdaptedQuotientKappaBound_of_bounded_f₂
      hord completion.energy_pos hsigma hf₂
  let c0 := min cIntrinsic cExternal
  have hc0 : 0 < c0 := lt_min hcIntrinsic hcExternal
  have hell : ∀ᶠ n in atTop, ell n ≠ 0 :=
    Filter.Eventually.of_forall fun n ↦
      (factorData.upperExceptionalEnergySlope_pos
        hord completion.energy_pos n).ne'
  have hintrinsic' : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n ≤
        -c0 *
            (sixNodeUpperExceptionalPivotDissipation mu rho n *
              factorData.upperExceptionalPhysicalA n ^ 2) +
          sourceCoeff *
            (sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeUpperExceptionalPivotDissipation mu rho n *
              |factorData.upperExceptionalPhysicalA n *
                factorData.upperExceptionalPhysicalQ n|) := by
    filter_upwards [hintrinsic] with n hn
    have hD : 0 ≤ sixNodeUpperExceptionalPivotDissipation mu rho n *
        factorData.upperExceptionalPhysicalA n ^ 2 :=
      mul_nonneg (factorData.upperExceptionalPivotDissipation_nonnegative n)
        (sq_nonneg _)
    have hc : c0 ≤ cIntrinsic := min_le_left _ _
    nlinarith
  have hexternal' : ∀ᶠ n in atTop,
      c0 * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ≤
        ∑ i, sixNodeUpperExceptionalExternalSourceCoefficient
            hlam completion hcard N factorData n i *
          sixNodeCompletionExternalMass completion (N + n) i := by
    filter_upwards [hexternal] with n hn
    have hE : 0 ≤ weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n)))) := by
      unfold weightOutsideMass
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hE).trans hn
  exact exists_completionTail_upperExceptionalTailCocycleSourceProductData
    hlam completion hcard factorData ell f₂ c0 sourceCoeff
      kappaBound fixedProductCoeff changeProductCoeff A hc0 hsourceCoeff
      hkappaBound hfixedProductCoeff hchangeProductCoeff hA hell hkappa
      hintrinsic' hexternal' hfixed hchange hTaylor

/-- Reflected actual external-field/adapter. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_completionTail_lowerExceptionalTailCocycleSourceProductData_of_actualExternal_LinearCoefficient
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
    (hneutral : (threeStepCompletionNeutralIndices completion).Nonempty)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      orderedCompletionSpectrum hlam completion hcard 2 < lam k)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    (f₂ : ℕ → ℝ)
    (hf₂ : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, |f₂ n| ≤ B)
    (cIntrinsic sourceCoeff fixedProductCoeff changeProductCoeff : ℝ)
    (hcIntrinsic : 0 < cIntrinsic)
    (hsourceCoeff : 0 ≤ sourceCoeff)
    (hfixedProductCoeff : 0 ≤ fixedProductCoeff)
    (hchangeProductCoeff : 0 ≤ changeProductCoeff)
    (hintrinsic : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n ≤
        -cIntrinsic *
            (sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2) +
          sourceCoeff *
            (sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeLowerExceptionalPivotDissipation
                (orderedCompletionSpectrum hlam completion hcard) sigma n *
              |factorData.lowerExceptionalPhysicalA n *
                factorData.lowerExceptionalPhysicalQ n|))
    (hfixed : ∀ᶠ n in atTop,
      |sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder
          hlam completion hcard N factorData
            (fun j ↦ sixNodeLowerExceptionalEnergySlope
              (orderedCompletionSpectrum hlam completion hcard)
              completion.energy (rho j)) n| *
            |factorData.lowerExceptionalPhysicalQ n| +
        |sixNodeLowerExceptionalOmittedMass
          hlam completion hcard N n| *
            |factorData.lowerExceptionalPhysicalQ (n + 1) -
              factorData.lowerExceptionalPhysicalQ n| +
        |sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N (n + 1) -
            sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n| *
            |factorData.lowerExceptionalPhysicalQ (n + 1) -
              factorData.lowerExceptionalPhysicalQ n| ≤
        fixedProductCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n)
    (hchange : ∀ᶠ n in atTop,
      |sixNodeExceptionalAdaptedQuotientKappa f₂
            (fun j ↦ sixNodeLowerExceptionalEnergySlope
              (orderedCompletionSpectrum hlam completion hcard)
              completion.energy (rho j)) (n + 1) -
          sixNodeExceptionalAdaptedQuotientKappa f₂
            (fun j ↦ sixNodeLowerExceptionalEnergySlope
              (orderedCompletionSpectrum hlam completion hcard)
              completion.energy (rho j)) n| *
          |sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N (n + 1)| *
          |factorData.lowerExceptionalPhysicalQ (n + 1)| ≤
        changeProductCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
          hlam completion hcard N factorData n) :
    ∃ M : ℕ, Nonempty (SixNodeLowerExceptionalTailCocycleSourceProductData
      hlam completion hcard (N + M)
      (fun n ↦ rho (M + n)) (fun n ↦ sigma (M + n))
      (fun n ↦ rhoReturn (M + n)) (fun n ↦ sigmaReturn (M + n))
      (factorData.completionTail hlam completion hcard M)) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let ell : ℕ → ℝ := fun n ↦
    sixNodeLowerExceptionalEnergySlope mu completion.energy (rho n)
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  obtain ⟨cExternal, A, hcExternal, hA, hexternal, hTaylor⟩ :=
    factorData.exists_eventually_lowerExceptionalActualExternalFields
      hlam hblock hnonzero completion hcard hneutral hside
  obtain ⟨kappaBound, hkappaBound, hkappa⟩ :=
    exists_eventually_lowerExceptionalAdaptedQuotientKappaBound_of_bounded_f₂
      hord completion.energy_pos hrho hf₂
  let c0 := min cIntrinsic cExternal
  have hc0 : 0 < c0 := lt_min hcIntrinsic hcExternal
  have hell : ∀ᶠ n in atTop, ell n ≠ 0 :=
    Filter.Eventually.of_forall fun n ↦
      (factorData.lowerExceptionalEnergySlope_pos
        hord completion.energy_pos n).ne'
  have hintrinsic' : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n ≤
        -c0 *
            (sixNodeLowerExceptionalPivotDissipation mu sigma n *
              factorData.lowerExceptionalPhysicalA n ^ 2) +
          sourceCoeff *
            (sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n *
              sixNodeLowerExceptionalPivotDissipation mu sigma n *
              |factorData.lowerExceptionalPhysicalA n *
                factorData.lowerExceptionalPhysicalQ n|) := by
    filter_upwards [hintrinsic] with n hn
    have hD : 0 ≤ sixNodeLowerExceptionalPivotDissipation mu sigma n *
        factorData.lowerExceptionalPhysicalA n ^ 2 :=
      mul_nonneg (factorData.lowerExceptionalPivotDissipation_nonnegative n)
        (sq_nonneg _)
    have hc : c0 ≤ cIntrinsic := min_le_left _ _
    nlinarith
  have hexternal' : ∀ᶠ n in atTop,
      c0 * weightOutsideMass completion.completion
          (spectralWeight (y (2 * (N + n)))) ≤
        ∑ i, sixNodeLowerExceptionalExternalSourceCoefficient
            hlam completion hcard N factorData n i *
          sixNodeCompletionExternalMass completion (N + n) i := by
    filter_upwards [hexternal] with n hn
    have hE : 0 ≤ weightOutsideMass completion.completion
        (spectralWeight (y (2 * (N + n)))) := by
      unfold weightOutsideMass
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hE).trans hn
  exact exists_completionTail_lowerExceptionalTailCocycleSourceProductData
    hlam completion hcard factorData ell f₂ c0 sourceCoeff
      kappaBound fixedProductCoeff changeProductCoeff A hc0 hsourceCoeff
      hkappaBound hfixedProductCoeff hchangeProductCoeff hA hell hkappa
      hintrinsic' hexternal' hfixed hchange hTaylor

/-! ### Exact synchronization of independently extracted exceptional tails -/

/-- A completion-indexed quantitative normal form restricts to an exactly
reassociated completion tail.  This is the dependent-type bridge needed to
synchronize the signed-source and primary-coefficient tails. -/
def UniformCurrentReturnRootNormalForm.completionTail
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (uniform : UniformCurrentReturnRootNormalForm hord factorData)
    (M : ℕ) :
    UniformCurrentReturnRootNormalForm hord
      (factorData.completionTail hlam completion hcard M) := by
  let hWeight :
      (fun n ↦ orderedCompletionRetraction hlam completion hcard
        ((N + M) + n)) =
      (fun n ↦ orderedCompletionRetraction hlam completion hcard
        (N + (M + n))) := by
    funext n
    rw [Nat.add_assoc]
  unfold SixNodePseudoOrbitFactorSequenceData.completionTail
  exact UniformCurrentReturnRootNormalForm.castWeight
    hord hWeight (uniform.shift M)

/-- Forget the completion-index reassociation on a sampled tail.  The
factor blocks, roots, and incoming normals are unchanged, so all scalar
normal-form coefficients transport verbatim to the generic `shift`. -/
def UniformCurrentReturnRootNormalForm.toShift_of_completionTail
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (M : ℕ)
    (uniform : UniformCurrentReturnRootNormalForm hord
      (factorData.completionTail hlam completion hcard M)) :
    UniformCurrentReturnRootNormalForm hord (factorData.shift M) := by
  let normalForm : CurrentReturnRootNormalForm (factorData.shift M) := {
    coefficientRho := uniform.normalForm.coefficientRho
    coefficientSigma := uniform.normalForm.coefficientSigma
    crossCoeffRho := uniform.normalForm.crossCoeffRho
    crossCoeffSigma := uniform.normalForm.crossCoeffSigma
    lower_currentToReturn := fun n ↦ by
      simpa [SixNodePseudoOrbitFactorSequenceData.completionTail] using
        uniform.normalForm.lower_currentToReturn n
    upper_currentToReturn := fun n ↦ by
      simpa [SixNodePseudoOrbitFactorSequenceData.completionTail] using
        uniform.normalForm.upper_currentToReturn n }
  exact {
    normalForm := normalForm
    lowerRate := uniform.lowerRate
    upperRate := uniform.upperRate
    crossBound := uniform.crossBound
    lowerRate_pos := uniform.lowerRate_pos
    upperRate_pos := uniform.upperRate_pos
    crossBound_nonneg := uniform.crossBound_nonneg
    coefficientRho_le := fun n ↦ by
      simpa only [normalForm] using uniform.coefficientRho_le n
    coefficientSigma_ge := fun n ↦ by
      simpa only [normalForm] using uniform.coefficientSigma_ge n
    crossCoeffRho_bound := fun n ↦ by
      simpa only [normalForm] using uniform.crossCoeffRho_bound n
    crossCoeffSigma_bound := fun n ↦ by
      simpa only [normalForm] using uniform.crossCoeffSigma_bound n }

/-- The upper payload is stable under an arbitrary
completion-tail restriction. -/
noncomputable def SixNodeUpperExceptionalTailCocycleSourceProductData.completionTail
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (raw : SixNodeUpperExceptionalTailCocycleSourceProductData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (M : ℕ) :
    SixNodeUpperExceptionalTailCocycleSourceProductData
      hlam completion hcard (N + M)
      (fun n ↦ rho (M + n)) (fun n ↦ sigma (M + n))
      (fun n ↦ rhoReturn (M + n)) (fun n ↦ sigmaReturn (M + n))
      (factorData.completionTail hlam completion hcard M) where
  ell n := raw.ell (M + n)
  f₂ n := raw.f₂ (M + n)
  c0 := raw.c0
  sourceCoeff := raw.sourceCoeff
  kappaBound := raw.kappaBound
  fixedProductCoeff := raw.fixedProductCoeff
  changeProductCoeff := raw.changeProductCoeff
  externalTaylorCoeff := raw.externalTaylorCoeff
  c0_pos := raw.c0_pos
  sourceCoeff_nonnegative := raw.sourceCoeff_nonnegative
  kappaBound_nonnegative := raw.kappaBound_nonnegative
  fixedProductCoeff_nonnegative := raw.fixedProductCoeff_nonnegative
  changeProductCoeff_nonnegative := raw.changeProductCoeff_nonnegative
  externalTaylorCoeff_nonnegative := raw.externalTaylorCoeff_nonnegative
  ell_ne_zero n := raw.ell_ne_zero (M + n)
  kappa_bounded n := by
    simpa [sixNodeExceptionalAdaptedQuotientKappa] using raw.kappa_bounded (M + n)
  signedSource := {
    intrinsic_coercive := fun n ↦ by
      simpa [sixNodeUpperExceptionalPivotDissipation, Nat.add_assoc] using
        raw.signedSource.intrinsic_coercive (M + n)
    external_coercive := fun n ↦ by
      simpa [sixNodeUpperExceptionalExternalSourceCoefficient,
        Nat.add_assoc] using
          raw.signedSource.external_coercive (M + n) }
  correction_fixed_product n := by
    simpa [Nat.add_assoc] using raw.correction_fixed_product (M + n)
  correction_kappa_change n := by
    simpa [sixNodeExceptionalAdaptedQuotientKappa, Nat.add_assoc] using
      raw.correction_kappa_change (M + n)
  externalTaylor n := by
    simpa [Nat.add_assoc] using raw.externalTaylor (M + n)

/-- Reflected tail stability of the source/product payload. -/
noncomputable def SixNodeLowerExceptionalTailCocycleSourceProductData.completionTail
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (raw : SixNodeLowerExceptionalTailCocycleSourceProductData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (M : ℕ) :
    SixNodeLowerExceptionalTailCocycleSourceProductData
      hlam completion hcard (N + M)
      (fun n ↦ rho (M + n)) (fun n ↦ sigma (M + n))
      (fun n ↦ rhoReturn (M + n)) (fun n ↦ sigmaReturn (M + n))
      (factorData.completionTail hlam completion hcard M) where
  ell n := raw.ell (M + n)
  f₂ n := raw.f₂ (M + n)
  c0 := raw.c0
  sourceCoeff := raw.sourceCoeff
  kappaBound := raw.kappaBound
  fixedProductCoeff := raw.fixedProductCoeff
  changeProductCoeff := raw.changeProductCoeff
  externalTaylorCoeff := raw.externalTaylorCoeff
  c0_pos := raw.c0_pos
  sourceCoeff_nonnegative := raw.sourceCoeff_nonnegative
  kappaBound_nonnegative := raw.kappaBound_nonnegative
  fixedProductCoeff_nonnegative := raw.fixedProductCoeff_nonnegative
  changeProductCoeff_nonnegative := raw.changeProductCoeff_nonnegative
  externalTaylorCoeff_nonnegative := raw.externalTaylorCoeff_nonnegative
  ell_ne_zero n := raw.ell_ne_zero (M + n)
  kappa_bounded n := by
    simpa [sixNodeExceptionalAdaptedQuotientKappa] using raw.kappa_bounded (M + n)
  signedSource := {
    intrinsic_coercive := fun n ↦ by
      simpa [sixNodeLowerExceptionalPivotDissipation, Nat.add_assoc] using
        raw.signedSource.intrinsic_coercive (M + n)
    external_coercive := fun n ↦ by
      simpa [sixNodeLowerExceptionalExternalSourceCoefficient,
        Nat.add_assoc] using
          raw.signedSource.external_coercive (M + n) }
  correction_fixed_product n := by
    simpa [Nat.add_assoc] using raw.correction_fixed_product (M + n)
  correction_kappa_change n := by
    simpa [sixNodeExceptionalAdaptedQuotientKappa, Nat.add_assoc] using
      raw.correction_kappa_change (M + n)
  externalTaylor n := by
    simpa [Nat.add_assoc] using raw.externalTaylor (M + n)

/-- A reduced upper witness proved on a completion tail extends over
the discarded finite prefix. Only eventual tracking and increment bounds
enter the witness, while summability is invariant under a finite shift. -/
noncomputable def SixNodeUpperExceptionalSummableCocycleWitness.of_completionTail
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N M : ℕ} {rho : ℕ → ℝ} {external : iota}
    (witness : SixNodeUpperExceptionalSummableCocycleWitness
      hlam completion hcard (N + M) (fun n ↦ rho (M + n)) external) :
    SixNodeUpperExceptionalSummableCocycleWitness
      hlam completion hcard N rho external where
  beta := witness.beta
  beta_omitted := witness.beta_omitted
  theta n := witness.theta (n - M)
  theta_tracks := by
    apply (tendsto_add_atTop_iff_nat M).mp
    simpa [Nat.add_comm] using witness.theta_tracks
  correction := witness.correction
  correction_continuous := witness.correction_continuous
  beta_pos_at_nonselected_lower_zero :=
    witness.beta_pos_at_nonselected_lower_zero
  error n := witness.error (n - M)
  error_summable := by
    apply (summable_nat_add_iff M).mp
    simpa using witness.error_summable
  eventually_increment_ge_neg_error := by
    have htail := (tendsto_sub_atTop_nat M).eventually
      witness.eventually_increment_ge_neg_error
    filter_upwards [eventually_ge_atTop M, htail] with n hn hstep
    have hsubSucc : n + 1 - M = (n - M) + 1 := by omega
    have hindex : (N + M) + (n - M) = N + n := by omega
    have hindexSucc : (N + M) + ((n - M) + 1) = N + (n + 1) := by
      omega
    simpa [sixNodeCompletionUpperExceptionalLogCocycle, hsubSucc,
      hindex, hindexSucc] using hstep

/-- Reflected finite-prefix extension of a lower witness. -/
noncomputable def SixNodeLowerExceptionalSummableCocycleWitness.of_completionTail
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N M : ℕ} {sigma : ℕ → ℝ} {external : iota}
    (witness : SixNodeLowerExceptionalSummableCocycleWitness
      hlam completion hcard (N + M) (fun n ↦ sigma (M + n)) external) :
    SixNodeLowerExceptionalSummableCocycleWitness
      hlam completion hcard N sigma external where
  beta := witness.beta
  beta_omitted := witness.beta_omitted
  theta n := witness.theta (n - M)
  theta_tracks := by
    apply (tendsto_add_atTop_iff_nat M).mp
    simpa [Nat.add_comm] using witness.theta_tracks
  correction := witness.correction
  correction_continuous := witness.correction_continuous
  beta_pos_at_nonselected_upper_zero :=
    witness.beta_pos_at_nonselected_upper_zero
  error n := witness.error (n - M)
  error_summable := by
    apply (summable_nat_add_iff M).mp
    simpa using witness.error_summable
  eventually_increment_ge_neg_error := by
    have htail := (tendsto_sub_atTop_nat M).eventually
      witness.eventually_increment_ge_neg_error
    filter_upwards [eventually_ge_atTop M, htail] with n hn hstep
    have hsubSucc : n + 1 - M = (n - M) + 1 := by omega
    have hindex : (N + M) + (n - M) = N + n := by omega
    have hindexSucc : (N + M) + ((n - M) + 1) = N + (n + 1) := by
      omega
    simpa [sixNodeCompletionLowerExceptionalLogCocycle,
      sixNodeCompletionUpperExceptionalLogCocycle, hsubSucc,
      hindex, hindexSucc] using hstep

/-! ### Actual reduced inputs and the common sampled-primary tail -/

/-- Exact output interface of the already-proved signed-germ sampler.  It
is independent of either exceptional face: one sampled tail
tracks both endpoint-regular primary coefficients. -/
def SixNodeCompletionDynamicPrimaryTailSampler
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
        atTop (nhds 0)

/-- The three local upper-face estimates needed after the
completion supplies the external source, Taylor remainder, and unit: intrinsic coercivity and the two product bounds. -/
structure SixNodeUpperExceptionalFaceCoefficientAndQuotientActualData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) where
  f₂ : ℕ → ℝ
  f₂_bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, |f₂ n| ≤ B
  cIntrinsic : ℝ
  sourceCoeff : ℝ
  fixedProductCoeff : ℝ
  changeProductCoeff : ℝ
  cIntrinsic_pos : 0 < cIntrinsic
  sourceCoeff_nonnegative : 0 ≤ sourceCoeff
  fixedProductCoeff_nonnegative : 0 ≤ fixedProductCoeff
  changeProductCoeff_nonnegative : 0 ≤ changeProductCoeff
  intrinsic : ∀ᶠ n in atTop,
    sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
        hlam completion hcard N factorData f₂ n ≤
      -cIntrinsic *
          (sixNodeUpperExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) rho n *
            factorData.upperExceptionalPhysicalA n ^ 2) +
        sourceCoeff *
          (sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n *
            sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
            |factorData.upperExceptionalPhysicalA n *
              factorData.upperExceptionalPhysicalQ n|)
  fixed_product : ∀ᶠ n in atTop,
    |sixNodeUpperExceptionalAdaptedQuotientaVIncrementRemainder
        hlam completion hcard N factorData
          (fun j ↦ sixNodeUpperExceptionalEnergySlope
            (orderedCompletionSpectrum hlam completion hcard)
            completion.energy (sigma j)) n| *
          |factorData.upperExceptionalPhysicalQ n| +
      |sixNodeUpperExceptionalOmittedMass
        hlam completion hcard N n| *
          |factorData.upperExceptionalPhysicalQ (n + 1) -
            factorData.upperExceptionalPhysicalQ n| +
      |sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N (n + 1) -
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n| *
          |factorData.upperExceptionalPhysicalQ (n + 1) -
            factorData.upperExceptionalPhysicalQ n| ≤
      fixedProductCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
        hlam completion hcard N factorData n
  kappa_change_product : ∀ᶠ n in atTop,
    |sixNodeExceptionalAdaptedQuotientKappa f₂
          (fun j ↦ sixNodeUpperExceptionalEnergySlope
            (orderedCompletionSpectrum hlam completion hcard)
            completion.energy (sigma j)) (n + 1) -
        sixNodeExceptionalAdaptedQuotientKappa f₂
          (fun j ↦ sixNodeUpperExceptionalEnergySlope
            (orderedCompletionSpectrum hlam completion hcard)
            completion.energy (sigma j)) n| *
        |sixNodeUpperExceptionalOmittedMass
          hlam completion hcard N (n + 1)| *
        |factorData.upperExceptionalPhysicalQ (n + 1)| ≤
      changeProductCoeff * sixNodeUpperExceptionalFactoredProductEnvelope
        hlam completion hcard N factorData n

/-- Reflected three-field local source/product input. -/
structure SixNodeLowerExceptionalFaceCoefficientAndQuotientActualData
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (N : ℕ) (rho sigma rhoReturn sigmaReturn : ℕ → ℝ)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn) where
  f₂ : ℕ → ℝ
  f₂_bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, |f₂ n| ≤ B
  cIntrinsic : ℝ
  sourceCoeff : ℝ
  fixedProductCoeff : ℝ
  changeProductCoeff : ℝ
  cIntrinsic_pos : 0 < cIntrinsic
  sourceCoeff_nonnegative : 0 ≤ sourceCoeff
  fixedProductCoeff_nonnegative : 0 ≤ fixedProductCoeff
  changeProductCoeff_nonnegative : 0 ≤ changeProductCoeff
  intrinsic : ∀ᶠ n in atTop,
    sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
        hlam completion hcard N factorData f₂ n ≤
      -cIntrinsic *
          (sixNodeLowerExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) sigma n *
            factorData.lowerExceptionalPhysicalA n ^ 2) +
        sourceCoeff *
          (sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n *
            sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
            |factorData.lowerExceptionalPhysicalA n *
              factorData.lowerExceptionalPhysicalQ n|)
  fixed_product : ∀ᶠ n in atTop,
    |sixNodeLowerExceptionalAdaptedQuotientaVIncrementRemainder
        hlam completion hcard N factorData
          (fun j ↦ sixNodeLowerExceptionalEnergySlope
            (orderedCompletionSpectrum hlam completion hcard)
            completion.energy (rho j)) n| *
          |factorData.lowerExceptionalPhysicalQ n| +
      |sixNodeLowerExceptionalOmittedMass
        hlam completion hcard N n| *
          |factorData.lowerExceptionalPhysicalQ (n + 1) -
            factorData.lowerExceptionalPhysicalQ n| +
      |sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N (n + 1) -
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n| *
          |factorData.lowerExceptionalPhysicalQ (n + 1) -
            factorData.lowerExceptionalPhysicalQ n| ≤
      fixedProductCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
        hlam completion hcard N factorData n
  kappa_change_product : ∀ᶠ n in atTop,
    |sixNodeExceptionalAdaptedQuotientKappa f₂
          (fun j ↦ sixNodeLowerExceptionalEnergySlope
            (orderedCompletionSpectrum hlam completion hcard)
            completion.energy (rho j)) (n + 1) -
        sixNodeExceptionalAdaptedQuotientKappa f₂
          (fun j ↦ sixNodeLowerExceptionalEnergySlope
            (orderedCompletionSpectrum hlam completion hcard)
            completion.energy (rho j)) n| *
        |sixNodeLowerExceptionalOmittedMass
          hlam completion hcard N (n + 1)| *
        |factorData.lowerExceptionalPhysicalQ (n + 1)| ≤
      changeProductCoeff * sixNodeLowerExceptionalFactoredProductEnvelope
        hlam completion hcard N factorData n

/-- Upper witness from the three remaining estimates and the face-independent sampled-primary tail.
The two independently extracted tails are synchronized exactly and the
resulting cocycle witness is extended across both finite prefixes. -/
theorem nonempty_sixNodeUpperExceptionalSummableCocycleWitness_of_actualFaceCoefficientAndQuotient_and_dynamicPrimaryTailSampler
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
    (actual : SixNodeUpperExceptionalFaceCoefficientAndQuotientActualData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (hprimary : SixNodeCompletionDynamicPrimaryTailSampler
      hlam completion hcard hord) :
    Nonempty (SixNodeUpperExceptionalSummableCocycleWitness
      hlam completion hcard N rho external) := by
  have hneutralSet :
      (threeStepCompletionNeutralIndices completion).Nonempty :=
    ⟨external,
      (mem_threeStepCompletionNeutralIndices_iff completion external).2
        hneutral⟩
  obtain ⟨M, ⟨raw⟩⟩ :=
    factorData.exists_completionTail_upperExceptionalTailCocycleSourceProductData_of_actualExternal_LinearCoefficient
      hlam hblock hnonzero completion hcard hneutralSet hside hsigma
        actual.f₂ actual.f₂_bounded actual.cIntrinsic
        actual.sourceCoeff actual.fixedProductCoeff actual.changeProductCoeff
        actual.cIntrinsic_pos actual.sourceCoeff_nonnegative
        actual.fixedProductCoeff_nonnegative
        actual.changeProductCoeff_nonnegative actual.intrinsic
        actual.fixed_product actual.kappa_change_product
  let factorM := factorData.completionTail hlam completion hcard M
  obtain ⟨L, uniform, hprimaryRho, _hprimarySigma⟩ :=
    hprimary factorM
  let factorML := factorM.completionTail hlam completion hcard L
  let rawL := raw.completionTail hlam completion hcard L
  have hsigmaM : Tendsto (fun n ↦ sigma (M + n)) atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)) := by
    have h := hsigma.comp (tendsto_add_atTop_nat M)
    simpa [Function.comp_def, Nat.add_comm] using h
  have hsigmaML : Tendsto (fun n ↦ sigma (M + (L + n))) atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)) := by
    have h := hsigmaM.comp (tendsto_add_atTop_nat L)
    simpa [Function.comp_def, Nat.add_comm] using h
  have hrootRhoM : Summable (fun n ↦
      |rho (M + (n + 1)) - rhoReturn (M + n)|) :=
    factorData.summable_shift_lowerRootCoordinateError M hrootRho
  have hrootRhoML : Summable (fun n ↦
      |rho (M + (L + (n + 1))) - rhoReturn (M + (L + n))|) := by
    simpa [factorM, Nat.add_assoc] using
      factorM.summable_shift_lowerRootCoordinateError L hrootRhoM
  let witnessML : SixNodeUpperExceptionalSummableCocycleWitness
      hlam completion hcard ((N + M) + L)
        (fun n ↦ rho (M + (L + n))) external :=
    sixNodeUpperExceptionalSummableCocycleWitness_of_tailCocycleSourceProductData_and_primaryTendsto
      hlam hblock hnonzero completion hcard factorML external hneutral
        hexternal hsigmaML hrootRhoML rawL hord uniform hprimaryRho
  let witnessM : SixNodeUpperExceptionalSummableCocycleWitness
      hlam completion hcard (N + M) (fun n ↦ rho (M + n)) external :=
    SixNodeUpperExceptionalSummableCocycleWitness.of_completionTail
      hlam completion hcard witnessML
  exact ⟨SixNodeUpperExceptionalSummableCocycleWitness.of_completionTail
    hlam completion hcard witnessM⟩

/-- Reflected actual witness. -/
theorem nonempty_sixNodeLowerExceptionalSummableCocycleWitness_of_actualFaceCoefficientAndQuotient_and_dynamicPrimaryTailSampler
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
    (actual : SixNodeLowerExceptionalFaceCoefficientAndQuotientActualData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (hprimary : SixNodeCompletionDynamicPrimaryTailSampler
      hlam completion hcard hord) :
    Nonempty (SixNodeLowerExceptionalSummableCocycleWitness
      hlam completion hcard N sigma external) := by
  have hneutralSet :
      (threeStepCompletionNeutralIndices completion).Nonempty :=
    ⟨external,
      (mem_threeStepCompletionNeutralIndices_iff completion external).2
        hneutral⟩
  obtain ⟨M, ⟨raw⟩⟩ :=
    factorData.exists_completionTail_lowerExceptionalTailCocycleSourceProductData_of_actualExternal_LinearCoefficient
      hlam hblock hnonzero completion hcard hneutralSet hside hrho
        actual.f₂ actual.f₂_bounded actual.cIntrinsic
        actual.sourceCoeff actual.fixedProductCoeff actual.changeProductCoeff
        actual.cIntrinsic_pos actual.sourceCoeff_nonnegative
        actual.fixedProductCoeff_nonnegative
        actual.changeProductCoeff_nonnegative actual.intrinsic
        actual.fixed_product actual.kappa_change_product
  let factorM := factorData.completionTail hlam completion hcard M
  obtain ⟨L, uniform, _hprimaryRho, hprimarySigma⟩ :=
    hprimary factorM
  let factorML := factorM.completionTail hlam completion hcard L
  let rawL := raw.completionTail hlam completion hcard L
  have hrhoM : Tendsto (fun n ↦ rho (M + n)) atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)) := by
    have h := hrho.comp (tendsto_add_atTop_nat M)
    simpa [Function.comp_def, Nat.add_comm] using h
  have hrhoML : Tendsto (fun n ↦ rho (M + (L + n))) atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)) := by
    have h := hrhoM.comp (tendsto_add_atTop_nat L)
    simpa [Function.comp_def, Nat.add_comm] using h
  have hrootSigmaM : Summable (fun n ↦
      |sigma (M + (n + 1)) - sigmaReturn (M + n)|) :=
    factorData.summable_shift_upperRootCoordinateError M hrootSigma
  have hrootSigmaML : Summable (fun n ↦
      |sigma (M + (L + (n + 1))) - sigmaReturn (M + (L + n))|) := by
    simpa [factorM, Nat.add_assoc] using
      factorM.summable_shift_upperRootCoordinateError L hrootSigmaM
  let witnessML : SixNodeLowerExceptionalSummableCocycleWitness
      hlam completion hcard ((N + M) + L)
        (fun n ↦ sigma (M + (L + n))) external :=
    sixNodeLowerExceptionalSummableCocycleWitness_of_tailCocycleSourceProductData_and_primaryTendsto
      hlam hblock hnonzero completion hcard factorML external hneutral
        hexternal hrhoML hrootSigmaML rawL hord uniform hprimarySigma
  let witnessM : SixNodeLowerExceptionalSummableCocycleWitness
      hlam completion hcard (N + M) (fun n ↦ sigma (M + n)) external :=
    SixNodeLowerExceptionalSummableCocycleWitness.of_completionTail
      hlam completion hcard witnessML
  exact ⟨SixNodeLowerExceptionalSummableCocycleWitness.of_completionTail
    hlam completion hcard witnessM⟩

/-! ### Root-budget assembly with the exact one-face/two-face split -/

/-- Unique-zero cluster input left by the signed returned-normal splitter. -/
def SixNodeCompletionOneFaceForwardProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn,
    ∀ (base : Fin 6 → ℝ),
      ∀ hw : MapClusterPt base atTop
        (orderedCompletionRetraction hlam completion hcard),
      ∀ cluster : SixNodeCompletionClusterFixedPairData
        (orderedCompletionSpectrum hlam completion hcard) base
        (threeStepLimitPolynomial completion.cEven)
        (threeStepLimitPolynomial completion.cOdd) completion.energy,
      (∃! alpha : Fin 6, base alpha = 0) →
        Nonempty (SixNodeClusterSubsequenceForwardData factorData base)

/-- Two-zero input consumed by the signed returned-normal
splitter. It is independent of the particular pseudo-orbit factor tail. -/
def SixNodeCompletionTwoFaceReturnTransverseProductProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ (base : Fin 6 → ℝ),
    ∀ hw : MapClusterPt base atTop
      (orderedCompletionRetraction hlam completion hcard),
    ∀ cluster : SixNodeCompletionClusterFixedPairData
      (orderedCompletionSpectrum hlam completion hcard) base
      (threeStepLimitPolynomial completion.cEven)
      (threeStepLimitPolynomial completion.cOdd) completion.energy,
    (∃ gamma beta : Fin 6,
      gamma ≠ beta ∧ base gamma = 0 ∧ base beta = 0) →
      Nonempty (SixNodeNeutralClusterTwoFaceReturnTransverseProductInput
        hlam completion hcard cluster)

/-- Upper exceptional provider stated only in terms of the three remaining
estimates. -/
def SixNodeCompletionUpperFaceCoefficientAndQuotientActualProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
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
      Nonempty (SixNodeUpperExceptionalFaceCoefficientAndQuotientActualData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)

/-- Reflected provider. -/
def SixNodeCompletionLowerFaceCoefficientAndQuotientActualProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ},
    ∀ factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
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
      Nonempty (SixNodeLowerExceptionalFaceCoefficientAndQuotientActualData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)

/-- Root convergence for a six-node completion. In the neutral case, split the
signed returned normal according to whether one or two faces are present.
In the absence of a neutral mode, convergence of the even orbit suffices. -/
theorem sixNodeCompletionRootConvergenceFromBudgets_of_actualFaceCoefficientAndQuotient_dynamicPrimary_oneFaceTwoFace
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hprimary : SixNodeCompletionDynamicPrimaryTailSampler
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
    (hupperActual : SixNodeCompletionUpperFaceCoefficientAndQuotientActualProvider
      hlam completion hcard)
    (hlowerActual : SixNodeCompletionLowerFaceCoefficientAndQuotientActualProvider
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
  · obtain ⟨M, uniform, _hprimaryRho, _hprimarySigma⟩ :=
      hprimary factorData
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
      obtain ⟨actual⟩ := hupperActual factorData external
        hneutralExternal hexternal hside hsigma
      exact
        nonempty_sixNodeUpperExceptionalSummableCocycleWitness_of_actualFaceCoefficientAndQuotient_and_dynamicPrimaryTailSampler
          hlam hblock hnonzero completion hcard factorData external
            hneutralExternal hside hexternal hsigma hrootRho actual hord
              hprimary
    · intro external hneutralExternal hexternal hside hrho
      obtain ⟨actual⟩ := hlowerActual factorData external
        hneutralExternal hexternal hside hrho
      exact
        nonempty_sixNodeLowerExceptionalSummableCocycleWitness_of_actualFaceCoefficientAndQuotient_and_dynamicPrimaryTailSampler
          hlam hblock hnonzero completion hcard factorData external
            hneutralExternal hside hexternal hrho hrootSigma actual hord
              hprimary
    · exact hneutral
  · obtain ⟨u, heven⟩ := hneutralFreeEven hneutral
    exact (sixNodeCompletionRootConvergenceFromBudgets_of_evenOrbit_tendsto
      hlam hblock hnonzero completion hcard heven)
        N rho sigma rhoReturn sigmaReturn factorData
          hrootRho hrootSigma _hnormalRho _hnormalSigma
            hweightedRho hweightedSigma

/-! ### Quantitative intrinsic square coefficient at a two-face cluster -/

/-- The products do more than give a fixed-multiplier
forward law. Combined with the canonical square identity, they give
one strictly positive coefficient which controls both transverse
signed-amplitude squares on a whole neighbourhood of the two-face corner.

This is the quantitative local input needed by the intrinsic part of the exceptional-face coefficient: after the endpoint recovery identity replaces the signed amplitude
square by its root-gap product, the two displayed terms become the
`d_theta * a^2` sources. -/
theorem
    SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData.exists_canonical_transverseSquare_coercive_of_transverseProducts
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {rho sigma : ℝ}
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot)
    (hord : SixNodeStrictOrder lam)
    (hbase : ∀ i, 0 ≤ base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base))
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hrho : rho ∈ Icc (lam 1) (lam 2))
    (hsigma : sigma ∈ Icc (lam 3) (lam 4))
    (products : SixNodeSignedEndpointReturnedNormalTransverseProductData
      lam base gamma beta pivot rho sigma d) :
    ∃ canonical : SixNodeSignedEndpointCanonicalReturnedNormalPairCore
        lam base gamma beta pivot d,
      ∃ c0 : ℝ, 0 < c0 ∧
        (∀ᶠ p in nhds 0,
          c0 * p.2 ^ 2 *
                sixNodeSignedEndpointLowerRawOppositeNormal
                  lam base gamma beta pivot p ^ 2 ≤
            sixNodeSignedEndpointLowerRawReturnedNormal
                lam base gamma beta pivot p -
              sixNodeSignedEndpointLowerRawPrimaryNormal
                  lam base gamma beta pivot p * canonical.lowerR p) ∧
        (∀ᶠ p in nhds 0,
          c0 * p.2 ^ 2 *
                sixNodeSignedEndpointUpperRawOppositeNormal
                  lam base gamma beta pivot p ^ 2 ≤
            sixNodeSignedEndpointUpperRawReturnedNormal
                lam base gamma beta pivot p -
              sixNodeSignedEndpointUpperRawPrimaryNormal
                  lam base gamma beta pivot p * canonical.upperR p) := by
  obtain ⟨canonical⟩ :=
    nonempty_sixNodeSignedEndpointCanonicalReturnedNormalPairCore_of_twoFaceReturnCoreData
      hord.injective hdet henergy.ne' hdetNext henergyNext.ne' hfixed hgb
        hbaseGamma hbaseBeta d
  obtain ⟨hlowerDerivative, hupperDerivative⟩ :=
    d.transverseDerivatives_pos_of_transverseProduct_products
      hord hbase hdet henergy hdetNext henergyNext hfixed hrho hsigma
        products.lowerUnit_pos products.upperUnit_pos
          products.lower_product products.upper_product
  let lower0 := fderiv ℝ d.lowerColonAmp 0 (0, 1)
  let upper0 := fderiv ℝ d.upperColonAmp 0 (0, 1)
  let c0 := min lower0 upper0 / 2
  have hlower0 : 0 < lower0 := by
    simpa only [lower0] using hlowerDerivative
  have hupper0 : 0 < upper0 := by
    simpa only [upper0] using hupperDerivative
  have hc0 : 0 < c0 := by
    exact div_pos (lt_min hlower0 hupper0) (by norm_num)
  have hc0Lower : c0 < canonical.lowerQ 0 := by
    rw [canonical.lowerQ_zero]
    dsimp only [c0, lower0, upper0]
    have hmin := min_le_left lower0 upper0
    linarith
  have hc0Upper : c0 < canonical.upperQ 0 := by
    rw [canonical.upperQ_zero]
    dsimp only [c0, lower0, upper0]
    have hmin := min_le_right lower0 upper0
    linarith
  have hlowerCoefficient : ∀ᶠ p in nhds 0,
      c0 ≤ canonical.lowerQ p :=
    (canonical.lowerQ_continuousAt.tendsto.eventually
      (eventually_gt_nhds hc0Lower)).mono fun _ hp ↦ hp.le
  have hupperCoefficient : ∀ᶠ p in nhds 0,
      c0 ≤ canonical.upperQ p :=
    (canonical.upperQ_continuousAt.tendsto.eventually
      (eventually_gt_nhds hc0Upper)).mono fun _ hp ↦ hp.le
  refine ⟨canonical, c0, hc0, ?_, ?_⟩
  · filter_upwards [canonical.lower_identity, hlowerCoefficient] with p hp hq
    have hfactor : 0 ≤ p.2 ^ 2 *
        sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot p ^ 2 := by positivity
    calc
      c0 * p.2 ^ 2 *
            sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot p ^ 2 ≤
          (p.2 ^ 2 *
            sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot p ^ 2) * canonical.lowerQ p := by
        simpa only [mul_comm, mul_left_comm, mul_assoc] using
          mul_le_mul_of_nonneg_left hq hfactor
      _ = sixNodeSignedEndpointLowerRawReturnedNormal
              lam base gamma beta pivot p -
            sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p * canonical.lowerR p := by
        rw [hp]
        ring
  · filter_upwards [canonical.upper_identity, hupperCoefficient] with p hp hq
    have hfactor : 0 ≤ p.2 ^ 2 *
        sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot p ^ 2 := by positivity
    calc
      c0 * p.2 ^ 2 *
            sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot p ^ 2 ≤
          (p.2 ^ 2 *
            sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot p ^ 2) * canonical.upperQ p := by
        simpa only [mul_comm, mul_left_comm, mul_assoc] using
          mul_le_mul_of_nonneg_left hq hfactor
      _ = sixNodeSignedEndpointUpperRawReturnedNormal
              lam base gamma beta pivot p -
            sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p * canonical.upperR p := by
        rw [hp]
        ring

/-- Sampling the preceding two-face coercivity on the direct signed source
turns the two signed amplitude squares into the *actual* endpoint weights
and the four raw normals into the corresponding pseudo-orbit normals.

This is the completion intrinsic part of exceptional-face coefficient before endpoint
recovery replaces `w gamma` and `w beta` by the two root-gap products. It
uses no coprime factor chart. -/
theorem
    SixNodePseudoOrbitFactorSequenceData.exists_eventually_twoFaceReturn_transverseProduct_transverseSquare_coercive_of_tendsto
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseNonnegative : ∀ i, 0 ≤ base i)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : 0 < threeStepWeightEnergy lam base)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam base))
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    {rhoBase sigmaBase : ℝ}
    (hrhoBase : rhoBase ∈ Icc (lam 1) (lam 2))
    (hsigmaBase : sigmaBase ∈ Icc (lam 3) (lam 4))
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto w atTop (nhds base))
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot)
    (products : SixNodeSignedEndpointReturnedNormalTransverseProductData
      lam base gamma beta pivot rhoBase sigmaBase d) :
    ∃ canonical : SixNodeSignedEndpointCanonicalReturnedNormalPairCore
        lam base gamma beta pivot d,
      ∃ c0 : ℝ, 0 < c0 ∧
        (∀ᶠ n in atTop,
          c0 * w n beta * data.upperIncomingNormal n ^ 2 ≤
            data.lowerReturnedNormal n -
              data.lowerIncomingNormal n *
                canonical.lowerR
                  (sixNodeSignedEndpointLowerRawSourceOfWeight
                    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
                      hbaseSum (w n) (hwSum n))) ∧
        (∀ᶠ n in atTop,
          c0 * w n gamma * data.lowerIncomingNormal n ^ 2 ≤
            data.upperReturnedNormal n -
              data.upperIncomingNormal n *
                canonical.upperR
                  (sixNodeSignedEndpointUpperRawSourceOfWeight
                    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
                      hbaseSum (w n) (hwSum n))) := by
  obtain ⟨canonical, c0, hc0, hlowerLocal, hupperLocal⟩ :=
    d.exists_canonical_transverseSquare_coercive_of_transverseProducts
      hord hbaseNonnegative hdet henergy hdetNext henergyNext hfixed hgb
        hbaseGamma hbaseBeta hrhoBase hsigmaBase products
  let lowerSource : ℕ →
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
    fun n ↦ sixNodeSignedEndpointLowerRawSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (w n) (hwSum n)
  let upperSource : ℕ →
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
    fun n ↦ sixNodeSignedEndpointUpperRawSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (w n) (hwSum n)
  have hlowerSource : Tendsto lowerSource atTop (nhds 0) := by
    simpa only [lowerSource] using
      tendsto_sixNodeSignedEndpointLowerRawSourceOfWeight_zero
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hw
  have hupperSource : Tendsto upperSource atTop (nhds 0) := by
    simpa only [upperSource] using
      tendsto_sixNodeSignedEndpointUpperRawSourceOfWeight_zero
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hw
  have hlower := hlowerSource.eventually hlowerLocal
  have hupper := hupperSource.eventually hupperLocal
  refine ⟨canonical, c0, hc0, ?_, ?_⟩
  · filter_upwards [hlower] with n hn
    have hamp : (lowerSource n).2 ^ 2 = w n beta := by
      change Real.sqrt (w n beta) ^ 2 = w n beta
      exact Real.sq_sqrt (hwNonneg n beta)
    have hprimary :=
      data.sixNodeSignedEndpointLowerRawPrimaryNormal_sourceOfWeight_eq
        hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg n
    have hprimaryLocal :
        sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot (lowerSource n) =
          data.lowerIncomingNormal n := by
      simpa only [lowerSource] using hprimary
    have hopposite :
        sixNodeSignedEndpointLowerRawOppositeNormal
            lam base gamma beta pivot (lowerSource n) =
          data.upperIncomingNormal n := by
      have hupperPrimary :=
        data.sixNodeSignedEndpointUpperRawPrimaryNormal_sourceOfWeight_eq
          hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg n
      calc
        sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot (lowerSource n) =
            sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot (upperSource n) := by
          rfl
        _ = data.upperIncomingNormal n := hupperPrimary
    have hreturned :
        sixNodeSignedEndpointLowerRawReturnedNormal
            lam base gamma beta pivot (lowerSource n) =
          data.lowerReturnedNormal n := by
      rw [show lowerSource n =
          sixNodeSignedEndpointLowerRawSourceOfWeight
            base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
              hbaseSum (w n) (hwSum n) by rfl]
      rw [sixNodeSignedEndpointLowerRawReturnedNormal_sourceOfWeight_eq
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum (hwSum n)
          (hwNonneg n gamma) (hwNonneg n beta)]
      exact data.actualWeightMovingLowerRootNormalReturn_eq_returned hord n
    rw [hamp, hprimaryLocal, hopposite, hreturned] at hn
    simpa only [lowerSource] using hn
  · filter_upwards [hupper] with n hn
    have hamp : (upperSource n).2 ^ 2 = w n gamma := by
      change Real.sqrt (w n gamma) ^ 2 = w n gamma
      exact Real.sq_sqrt (hwNonneg n gamma)
    have hprimary :=
      data.sixNodeSignedEndpointUpperRawPrimaryNormal_sourceOfWeight_eq
        hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg n
    have hprimaryLocal :
        sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot (upperSource n) =
          data.upperIncomingNormal n := by
      simpa only [upperSource] using hprimary
    have hopposite :
        sixNodeSignedEndpointUpperRawOppositeNormal
            lam base gamma beta pivot (upperSource n) =
          data.lowerIncomingNormal n := by
      have hlowerPrimary :=
        data.sixNodeSignedEndpointLowerRawPrimaryNormal_sourceOfWeight_eq
          hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg n
      calc
        sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot (upperSource n) =
            sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot (lowerSource n) := by
          rfl
        _ = data.lowerIncomingNormal n := hlowerPrimary
    have hreturned :
        sixNodeSignedEndpointUpperRawReturnedNormal
            lam base gamma beta pivot (upperSource n) =
          data.upperReturnedNormal n := by
      rw [show upperSource n =
          sixNodeSignedEndpointUpperRawSourceOfWeight
            base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
              hbaseSum (w n) (hwSum n) by rfl]
      rw [sixNodeSignedEndpointUpperRawReturnedNormal_sourceOfWeight_eq
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum (hwSum n)
          (hwNonneg n gamma) (hwNonneg n beta)]
      exact data.actualWeightMovingUpperRootNormalReturn_eq_returned hord n
    rw [hamp, hprimaryLocal, hopposite, hreturned] at hn
    simpa only [upperSource] using hn

/-! ### Exact normalized-square expansion in normalized square -/

/-- Exact algebraic remainder after subtracting the `ell q` first
variation from the normalized square multiplier in the normalized square. The four
terms on the right are, respectively, the phase-energy increment, the
`ell_a a` term, the replacement of the current energy by `C_*`, and the
quadratic Taylor remainder. -/
theorem abs_exceptional_normalizedSquare_sub_linear_le
    {v H₀ H₁ Cstar A B a q : ℝ}
    (hH₀ : H₀ ≠ 0) (hH₁ : H₁ ≠ 0) (hCstar : Cstar ≠ 0) :
    |v * (H₁ + A * a - B * q) ^ 2 / (H₀ * H₁) - v -
        v * (-2 * B / Cstar) * q| ≤
      |v * (H₁ - H₀) / H₀| +
        |2 * v * A * a / H₀| +
        |2 * v * B * q * (H₀ - Cstar) / (H₀ * Cstar)| +
        |v * (A * a - B * q) ^ 2 / (H₀ * H₁)| := by
  have hid :
      v * (H₁ + A * a - B * q) ^ 2 / (H₀ * H₁) - v -
          v * (-2 * B / Cstar) * q =
        v * (H₁ - H₀) / H₀ +
          2 * v * A * a / H₀ +
          2 * v * B * q * (H₀ - Cstar) / (H₀ * Cstar) +
          v * (A * a - B * q) ^ 2 / (H₀ * H₁) := by
    field_simp [hH₀, hH₁, hCstar]
    ring
  rw [hid]
  let x₁ := v * (H₁ - H₀) / H₀
  let x₂ := 2 * v * A * a / H₀
  let x₃ := 2 * v * B * q * (H₀ - Cstar) / (H₀ * Cstar)
  let x₄ := v * (A * a - B * q) ^ 2 / (H₀ * H₁)
  change |x₁ + x₂ + x₃ + x₄| ≤ |x₁| + |x₂| + |x₃| + |x₄|
  calc
    |x₁ + x₂ + x₃ + x₄| ≤ |x₁ + x₂ + x₃| + |x₄| := abs_add_le _ _
    _ ≤ (|x₁ + x₂| + |x₃|) + |x₄| := by
      gcongr
      exact abs_add_le _ _
    _ ≤ ((|x₁| + |x₂|) + |x₃|) + |x₄| := by
      gcongr
      exact abs_add_le _ _

/-! ### Quadratic phase-energy part of adapted quotient on a six-node face -/

/-- The actual odd energy and the intermediate energy of the retracted
six-node completion face differ by `O(X_n^2)`.  This is the card-six
counterpart of the face-energy estimate used in the five-node multiplier
expansion.  The proof takes place in ambient weights, so it is uniform at
root endpoints and factor collisions. -/
theorem
    eventually_abs_sixNodeCompletion_faceIntermediateEnergy_sub_oddEnergy_le_energyDefect_sq
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let w := orderedCompletionRetraction hlam data hcard
      |threeStepWeightEnergy mu (threeStepWeightMap mu (w n)) -
          threeStepOrbitEnergy lam y (2 * n + 1)| ≤
        C * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  let W : ℕ → iota → ℝ := fun n ↦ spectralWeight (y (2 * n))
  let R : ℕ → iota → ℝ := fun n ↦ faceRetraction data.completion (W n)
  obtain ⟨Kout, hKout, hout⟩ :=
    eventually_fiveNodeCompletion_outsideMass_quadratic_for_pseudodefect
      hblock hnonzero data hneutral
  have houtZero : Tendsto
      (fun n ↦ weightOutsideMass data.completion (W n))
      atTop (nhds 0) := by
    simpa [W] using data.even_outside_summable.tendsto_atTop_zero
  have hprob (n : ℕ) : W n ∈ stdSimplex ℝ iota := by
    exact ⟨fun i ↦ sq_nonneg _, by
      simpa [W, spectralWeight] using
        isThreeStepSpectralBlock_source_unit (hblock (2 * n))⟩
  obtain ⟨delta0, energy0, hdelta0, henergy0, hstrong0⟩ :=
    threeStepOrbit_even_weights_eventually_transitionCompact hblock
  let delta := delta0 / 2
  let energy := energy0 / 2
  have hdelta : 0 < delta := div_pos hdelta0 (by norm_num)
  have henergy : 0 < energy := div_pos henergy0 (by norm_num)
  have hstrong : ∀ᶠ n in atTop,
      W n ∈ threeStepWeightTransitionCompact lam
        (2 * delta) (2 * energy) := by
    have hd : 2 * delta = delta0 := by dsimp only [delta]; ring
    have he : 2 * energy = energy0 := by dsimp only [energy]; ring
    simpa [W, hd, he] using hstrong0
  obtain ⟨N, _Lreturn, _hLreturn, htail⟩ :=
    exists_threeStep_retraction_regular_lipschitz_tail
      hdelta henergy hprob hstrong houtZero
  obtain ⟨Lmap, hLmap, hmapLip⟩ :=
    exists_real_lipschitz_bound_threeStepWeightMap_regularCompact
      lam hdelta henergy
  obtain ⟨LE, hLE, henergyLip⟩ :=
    exists_real_lipschitz_bound_threeStepWeightEnergy_regularCompact
      lam hdelta (energy := energy)
  let C0 := 2 * LE * Lmap * Kout
  let C := C0 + 1
  have hC : 0 < C := by dsimp only [C, C0]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [hout, eventually_ge_atTop N] with n houtN hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have ht := htail k
  have hWR : dist (W (N + k)) (R (N + k)) ≤
      2 * weightOutsideMass data.completion (W (N + k)) := by
    rw [dist_comm]
    exact faceRetraction_dist_le_twice_outsideMass
      (hprob (N + k)).1 (hprob (N + k)).2 (by
        simpa [weightOutsideMass] using ht.1)
  have hmapDist :
      dist (threeStepWeightMap lam (W (N + k)))
          (threeStepWeightMap lam (R (N + k))) ≤
        Lmap * dist (W (N + k)) (R (N + k)) :=
    hmapLip _ ht.2.1.1 _ ht.2.2.1.1
  have henergyDist :
      dist
          (threeStepWeightEnergy lam
            (threeStepWeightMap lam (W (N + k))))
          (threeStepWeightEnergy lam
            (threeStepWeightMap lam (R (N + k)))) ≤
        LE * dist (threeStepWeightMap lam (W (N + k)))
          (threeStepWeightMap lam (R (N + k))) :=
    henergyLip _ ht.2.1.2 _ ht.2.2.1.2
  have hambient :
      |threeStepWeightEnergy lam (threeStepWeightMap lam (R (N + k))) -
          threeStepWeightEnergy lam (threeStepWeightMap lam (W (N + k)))| ≤
        C * fiveNodeCompletionEnergyDefect data (N + k) ^ 2 := by
    have hdistBound :
        dist
            (threeStepWeightEnergy lam (threeStepWeightMap lam (W (N + k))))
            (threeStepWeightEnergy lam (threeStepWeightMap lam (R (N + k)))) ≤
          C0 * fiveNodeCompletionEnergyDefect data (N + k) ^ 2 := by
      calc
        _ ≤ LE * dist (threeStepWeightMap lam (W (N + k)))
            (threeStepWeightMap lam (R (N + k))) := henergyDist
        _ ≤ LE * (Lmap * dist (W (N + k)) (R (N + k))) := by gcongr
        _ ≤ LE * (Lmap *
            (2 * weightOutsideMass data.completion (W (N + k)))) := by gcongr
        _ ≤ LE * (Lmap *
            (2 * (Kout * fiveNodeCompletionEnergyDefect data (N + k) ^ 2))) := by
          gcongr
        _ = C0 * fiveNodeCompletionEnergyDefect data (N + k) ^ 2 := by
          dsimp only [C0]
          ring
    rw [← Real.dist_eq, dist_comm]
    exact hdistBound.trans (by
      dsimp only [C]
      nlinarith [sq_nonneg (fiveNodeCompletionEnergyDefect data (N + k))])
  let mu := orderedCompletionSpectrum hlam data hcard
  let w := orderedCompletionRetraction hlam data hcard
  have hface :
      threeStepWeightEnergy mu (threeStepWeightMap mu (w (N + k))) =
        threeStepWeightEnergy lam (threeStepWeightMap lam (R (N + k))) := by
    rw [threeStepWeightEnergy_orderedCompletionExtension
      hlam data hcard]
    rw [orderedCompletionExtension_threeStepWeightMap,
      orderedCompletionExtension_orderedCompletionRetraction]
  have hactual :
      threeStepWeightEnergy lam (threeStepWeightMap lam (W (N + k))) =
        threeStepOrbitEnergy lam y (2 * (N + k) + 1) := by
    rw [← spectralWeight_eq_threeStepWeightMap (hblock (2 * (N + k))),
      threeStepWeightEnergy_spectralWeight]
    rfl
  simpa only [mu, w, hface, hactual] using hambient

/-- The card-six face intermediate energy may therefore replace the exact
two-parity geometric multiplier scale with a quadratic energy-defect
error. This is the radial/energy part of the normalized square-to-Taylor
expansion. -/
theorem
    eventually_abs_sixNodeCompletion_faceIntermediateEnergy_sub_geometricScale_le_energyDefect_sq
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      let mu := orderedCompletionSpectrum hlam data hcard
      let w := orderedCompletionRetraction hlam data hcard
      |threeStepWeightEnergy mu (threeStepWeightMap mu (w n)) -
          Real.sqrt (threeStepOrbitEnergy lam y (2 * n) *
            threeStepOrbitEnergy lam y (2 * n + 1))| ≤
        C * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  obtain ⟨C0, hC0, hface⟩ :=
    eventually_abs_sixNodeCompletion_faceIntermediateEnergy_sub_oddEnergy_le_energyDefect_sq
      hlam hblock hnonzero data hcard hneutral
  obtain ⟨C1, hC1, hscale⟩ :=
    eventually_abs_threeStepOrbit_oddEnergy_sub_geometricScale_le_energyDefect_sq
      hblock hnonzero data hneutral
  refine ⟨C0 + C1, add_pos hC0 hC1, ?_⟩
  filter_upwards [hface, hscale] with n hfn hsn
  dsimp only at hfn ⊢
  calc
    |threeStepWeightEnergy
          (orderedCompletionSpectrum hlam data hcard)
          (threeStepWeightMap
            (orderedCompletionSpectrum hlam data hcard)
            (orderedCompletionRetraction hlam data hcard n)) -
        Real.sqrt (threeStepOrbitEnergy lam y (2 * n) *
          threeStepOrbitEnergy lam y (2 * n + 1))| ≤
      |threeStepWeightEnergy
          (orderedCompletionSpectrum hlam data hcard)
          (threeStepWeightMap
            (orderedCompletionSpectrum hlam data hcard)
            (orderedCompletionRetraction hlam data hcard n)) -
        threeStepOrbitEnergy lam y (2 * n + 1)| +
      |threeStepOrbitEnergy lam y (2 * n + 1) -
        Real.sqrt (threeStepOrbitEnergy lam y (2 * n) *
          threeStepOrbitEnergy lam y (2 * n + 1))| := by
        simpa using abs_sub_le _ _ _
    _ ≤ C0 * fiveNodeCompletionEnergyDefect data n ^ 2 +
        C1 * fiveNodeCompletionEnergyDefect data n ^ 2 :=
      add_le_add hfn hsn
    _ = (C0 + C1) * fiveNodeCompletionEnergyDefect data n ^ 2 := by ring

end

end ProofProject
