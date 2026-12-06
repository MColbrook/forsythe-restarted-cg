module

public import ProofProject.SixNodeCompletionNeutralFreeFixedForwardAssembly
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnCoefficientReflection
public import ProofProject.SixNodeSignedSourceReturnedNormalFixedExpansion

@[expose] public section


/-!
# Support decomposition of the self-dual fixed-forward branch

The completion-wide self-dual provider is needed at positive, one-loss, and
two-loss cluster points. The one-loss case is already exactly the ordinary
one-face provider. At a two-loss point, the existing completion input
supplies the products for any paired core; consequently the only
additional local datum is the paired core itself at the fully tied cubic.

This file makes that reduction explicit. It does not assert the remaining
self-dual ordinary-square theorem.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped Topology

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- The positive-support part of the fully self-dual fixed-forward branch. -/
def SixNodeCompletionPositiveSelfDualFixedForwardProvider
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
      (∀ i, 0 < base i) →
      threeStepLimitPolynomial completion.cEven =
        threeStepLimitPolynomial completion.cOdd →
        ∀ {m : ℝ}, m < 1 →
          Nonempty (SixNodeClusterSubsequenceFixedForwardData
            factorData base m)

/-- The local weight-space statement underlying the positive self-dual
provider. This is phrased before any choice of a factor-chart
inverse: at a fully tied cubic that inverse is singular, whereas the current
and returned moving normals are still analytic functions of the
weight. This germ expresses the positive-support estimate. -/
def SixNodeCompletionPositiveSelfDualWeightGermProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ (base : Fin 6 → ℝ),
    ∀ cluster : SixNodeCompletionClusterFixedPairData
      (orderedCompletionSpectrum hlam completion hcard) base
      (threeStepLimitPolynomial completion.cEven)
      (threeStepLimitPolynomial completion.cOdd) completion.energy,
    (∀ i, 0 < base i) →
    threeStepLimitPolynomial completion.cEven =
      threeStepLimitPolynomial completion.cOdd →
    ∀ {m : ℝ}, m < 1 →
      let mu := orderedCompletionSpectrum hlam completion hcard
      ((∀ᶠ v : Fin 6 → ℝ in nhds base,
          0 ≤ sixNodeCleanFactorCoordinateCurrentLowerNormal
              (sixNodeExplicitFactorCoordinates mu v) →
            m * sixNodeCleanFactorCoordinateCurrentLowerNormal
                (sixNodeExplicitFactorCoordinates mu v) ≤
              sixNodeActualWeightMovingLowerRootNormalReturn mu v) ∧
        ∀ᶠ v : Fin 6 → ℝ in nhds base,
          0 ≤ sixNodeCleanFactorCoordinateCurrentUpperNormal
              (sixNodeExplicitFactorCoordinates mu v) →
            m * sixNodeCleanFactorCoordinateCurrentUpperNormal
                (sixNodeExplicitFactorCoordinates mu v) ≤
              sixNodeActualWeightMovingUpperRootNormalReturn mu v)

/-- A coefficient-level intrinsic-square jet for the two returned
moving normals in positive weight space. This is the positive-support output: the two current moving normals need not be
coordinates, and only continuity of the coefficient representatives is
used by the forward barrier. -/
structure SixNodePositiveSelfDualWeightIntrinsicSquareData
    (lam base : Fin 6 → ℝ) where
  lowerQuad : (Fin 6 → ℝ) → ℝ
  lowerCross : (Fin 6 → ℝ) → ℝ
  lowerB : (Fin 6 → ℝ) → ℝ
  lowerQuad_continuousAt : ContinuousAt lowerQuad base
  lowerCross_continuousAt : ContinuousAt lowerCross base
  lowerB_continuousAt : ContinuousAt lowerB base
  lowerB_pos : 0 < lowerB base
  lower_intrinsicSquare : ∀ᶠ v in nhds base,
    sixNodeActualWeightMovingLowerRootNormalReturn lam v -
        sixNodeCleanFactorCoordinateCurrentLowerNormal
          (sixNodeExplicitFactorCoordinates lam v) =
      sixNodeCleanFactorCoordinateCurrentLowerNormal
            (sixNodeExplicitFactorCoordinates lam v) ^ 2 * lowerQuad v +
        sixNodeCleanFactorCoordinateCurrentLowerNormal
            (sixNodeExplicitFactorCoordinates lam v) *
          sixNodeCleanFactorCoordinateCurrentUpperNormal
            (sixNodeExplicitFactorCoordinates lam v) * lowerCross v +
        sixNodeCleanFactorCoordinateCurrentUpperNormal
            (sixNodeExplicitFactorCoordinates lam v) ^ 2 * lowerB v
  upperQuad : (Fin 6 → ℝ) → ℝ
  upperCross : (Fin 6 → ℝ) → ℝ
  upperB : (Fin 6 → ℝ) → ℝ
  upperQuad_continuousAt : ContinuousAt upperQuad base
  upperCross_continuousAt : ContinuousAt upperCross base
  upperB_continuousAt : ContinuousAt upperB base
  upperB_pos : 0 < upperB base
  upper_intrinsicSquare : ∀ᶠ v in nhds base,
    sixNodeActualWeightMovingUpperRootNormalReturn lam v -
        sixNodeCleanFactorCoordinateCurrentUpperNormal
          (sixNodeExplicitFactorCoordinates lam v) =
      sixNodeCleanFactorCoordinateCurrentUpperNormal
            (sixNodeExplicitFactorCoordinates lam v) ^ 2 * upperQuad v +
        sixNodeCleanFactorCoordinateCurrentUpperNormal
            (sixNodeExplicitFactorCoordinates lam v) *
          sixNodeCleanFactorCoordinateCurrentLowerNormal
            (sixNodeExplicitFactorCoordinates lam v) * upperCross v +
        sixNodeCleanFactorCoordinateCurrentLowerNormal
            (sixNodeExplicitFactorCoordinates lam v) ^ 2 * upperB v

/-- The preceding intrinsic-square data gives both fixed-multiplier weight
germs once continuity and the zero base values of the current normals are
known. -/
theorem SixNodePositiveSelfDualWeightIntrinsicSquareData.eventually_fixedMultiplier
    {lam base : Fin 6 → ℝ}
    (d : SixNodePositiveSelfDualWeightIntrinsicSquareData lam base)
    (hlower : ContinuousAt
      (fun v ↦ sixNodeCleanFactorCoordinateCurrentLowerNormal
        (sixNodeExplicitFactorCoordinates lam v)) base)
    (hlower0 : sixNodeCleanFactorCoordinateCurrentLowerNormal
      (sixNodeExplicitFactorCoordinates lam base) = 0)
    (hupper : ContinuousAt
      (fun v ↦ sixNodeCleanFactorCoordinateCurrentUpperNormal
        (sixNodeExplicitFactorCoordinates lam v)) base)
    (hupper0 : sixNodeCleanFactorCoordinateCurrentUpperNormal
      (sixNodeExplicitFactorCoordinates lam base) = 0)
    {m : ℝ} (hm : m < 1) :
    ((∀ᶠ v in nhds base,
        0 ≤ sixNodeCleanFactorCoordinateCurrentLowerNormal
            (sixNodeExplicitFactorCoordinates lam v) →
          m * sixNodeCleanFactorCoordinateCurrentLowerNormal
              (sixNodeExplicitFactorCoordinates lam v) ≤
            sixNodeActualWeightMovingLowerRootNormalReturn lam v) ∧
      ∀ᶠ v in nhds base,
        0 ≤ sixNodeCleanFactorCoordinateCurrentUpperNormal
            (sixNodeExplicitFactorCoordinates lam v) →
          m * sixNodeCleanFactorCoordinateCurrentUpperNormal
              (sixNodeExplicitFactorCoordinates lam v) ≤
            sixNodeActualWeightMovingUpperRootNormalReturn lam v) := by
  constructor
  · have hjet : ∀ᶠ v in nhds base,
        sixNodeActualWeightMovingLowerRootNormalReturn lam v =
          sixNodeCleanFactorCoordinateCurrentLowerNormal
              (sixNodeExplicitFactorCoordinates lam v) * (1 : ℝ) +
            sixNodeCleanFactorCoordinateCurrentLowerNormal
                (sixNodeExplicitFactorCoordinates lam v) ^ 2 * d.lowerQuad v +
            sixNodeCleanFactorCoordinateCurrentLowerNormal
                (sixNodeExplicitFactorCoordinates lam v) *
              sixNodeCleanFactorCoordinateCurrentUpperNormal
                (sixNodeExplicitFactorCoordinates lam v) * d.lowerCross v +
            sixNodeCleanFactorCoordinateCurrentUpperNormal
                (sixNodeExplicitFactorCoordinates lam v) ^ 2 * d.lowerB v := by
      filter_upwards [d.lower_intrinsicSquare] with v hv
      linarith
    exact eventually_fixedMultiplier_forward_of_intrinsicSquareJet
      hlower hlower0 hupper hupper0 continuousAt_const rfl
        d.lowerQuad_continuousAt d.lowerCross_continuousAt
          d.lowerB_continuousAt d.lowerB_pos hm hjet
  · have hjet : ∀ᶠ v in nhds base,
        sixNodeActualWeightMovingUpperRootNormalReturn lam v =
          sixNodeCleanFactorCoordinateCurrentUpperNormal
              (sixNodeExplicitFactorCoordinates lam v) * (1 : ℝ) +
            sixNodeCleanFactorCoordinateCurrentUpperNormal
                (sixNodeExplicitFactorCoordinates lam v) ^ 2 * d.upperQuad v +
            sixNodeCleanFactorCoordinateCurrentUpperNormal
                (sixNodeExplicitFactorCoordinates lam v) *
              sixNodeCleanFactorCoordinateCurrentLowerNormal
                (sixNodeExplicitFactorCoordinates lam v) * d.upperCross v +
            sixNodeCleanFactorCoordinateCurrentLowerNormal
                (sixNodeExplicitFactorCoordinates lam v) ^ 2 * d.upperB v := by
      filter_upwards [d.upper_intrinsicSquare] with v hv
      linarith
    exact eventually_fixedMultiplier_forward_of_intrinsicSquareJet
      hupper hupper0 hlower hlower0 continuousAt_const rfl
        d.upperQuad_continuousAt d.upperCross_continuousAt
          d.upperB_continuousAt d.upperB_pos hm hjet

/-- The remaining positive self-dual local-algebra provider, stated at the
smallest coefficient-jet level used by the dynamics. -/
def SixNodeCompletionPositiveSelfDualIntrinsicSquareProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) : Prop :=
  ∀ (base : Fin 6 → ℝ),
    ∀ cluster : SixNodeCompletionClusterFixedPairData
      (orderedCompletionSpectrum hlam completion hcard) base
      (threeStepLimitPolynomial completion.cEven)
      (threeStepLimitPolynomial completion.cOdd) completion.energy,
    (∀ i, 0 < base i) →
    threeStepLimitPolynomial completion.cEven =
      threeStepLimitPolynomial completion.cOdd →
    Nonempty (SixNodePositiveSelfDualWeightIntrinsicSquareData
      (orderedCompletionSpectrum hlam completion hcard) base)

/-- The coefficient-level positive provider supplies the exact
weight germ; all regularity, separated-root, and zero-base obligations are
automatic from the positive completion cluster package. -/
theorem sixNodeCompletionPositiveSelfDualWeightGermProvider_of_intrinsicSquares
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hsquare : SixNodeCompletionPositiveSelfDualIntrinsicSquareProvider
      hlam completion hcard) :
    SixNodeCompletionPositiveSelfDualWeightGermProvider
      hlam completion hcard := by
  intro base cluster hbasePos hself m hm
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam completion hcard).injective
  obtain ⟨d⟩ := hsquare base cluster hbasePos hself
  have heval : ∀ i, threeStepWeightEval mu base (mu i) ≠ 0 :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hmu hbasePos cluster.fixedSheet
  have hcoords : ContDiffAt ℝ ⊤
      (sixNodeExplicitFactorCoordinates mu) base :=
    contDiffAt_sixNodeExplicitFactorCoordinates_of_positive_regular
      hmu hbasePos heval
  have hrs : cluster.lowerRoot < cluster.upperRoot :=
    cluster.lowerRoot_mem.2.trans_lt
      ((orderedCompletionSpectrum_strictMono hlam completion hcard
          (by decide)).trans_le
        cluster.upperRoot_mem.1)
  let a := sixNodeExplicitFactorCoordinates mu base
  have ha0 : a.2.1 0 = cluster.lowerRoot * cluster.upperRoot := by
    change (sixNodeExplicitRecoveredQuadratic mu base).coeff 0 = _
    rw [cluster.recovered_eq]
    exact sixNode_factoredMonicQuadratic_coeff_zero _ _
  have ha1 : a.2.1 1 = -(cluster.lowerRoot + cluster.upperRoot) := by
    change (sixNodeExplicitRecoveredQuadratic mu base).coeff 1 = _
    rw [cluster.recovered_eq]
    exact sixNode_factoredMonicQuadratic_coeff_one _ _
  have hdisc : sixNodeQuadraticDiscriminant a.2.1 ≠ 0 := by
    have heq : sixNodeQuadraticDiscriminant a.2.1 =
        (cluster.upperRoot - cluster.lowerRoot) ^ 2 := by
      rw [sixNodeQuadraticDiscriminant, ha0, ha1]
      ring
    rw [heq]
    exact pow_ne_zero 2 (sub_ne_zero.mpr hrs.ne')
  have hlower : ContinuousAt
      (fun v ↦ sixNodeCleanFactorCoordinateCurrentLowerNormal
        (sixNodeExplicitFactorCoordinates mu v)) base :=
    by
      simpa only [Function.comp_def] using
        ((contDiffAt_sixNodeCleanFactorCoordinateCurrentLowerNormal hdisc).comp
          base hcoords).continuousAt
  have hupper : ContinuousAt
      (fun v ↦ sixNodeCleanFactorCoordinateCurrentUpperNormal
        (sixNodeExplicitFactorCoordinates mu v)) base :=
    by
      simpa only [Function.comp_def] using
        ((contDiffAt_sixNodeCleanFactorCoordinateCurrentUpperNormal hdisc).comp
          base hcoords).continuousAt
  have hnormalBase := sixNode_explicit_fixedSheet_base_coordinates
    hmu hbasePos cluster.fixedSheet
  have hnormalCoeff : a.2.2 = 0 := by
    funext j
    simpa [a, sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients, hnormalBase.2.2]
  have hlower0 : sixNodeCleanFactorCoordinateCurrentLowerNormal a = 0 := by
    simp [sixNodeCleanFactorCoordinateCurrentLowerNormal, hnormalCoeff]
  have hupper0 : sixNodeCleanFactorCoordinateCurrentUpperNormal a = 0 := by
    simp [sixNodeCleanFactorCoordinateCurrentUpperNormal, hnormalCoeff]
  exact d.eventually_fixedMultiplier hlower hlower0 hupper hupper0 hm

/-- The positive self-dual completion provider is exactly the preceding
local weight germ followed by the pseudo-orbit sampling
identities. -/
theorem sixNodeCompletionPositiveSelfDualFixedForwardProvider_of_weightGerms
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hgerm : SixNodeCompletionPositiveSelfDualWeightGermProvider
      hlam completion hcard) :
    SixNodeCompletionPositiveSelfDualFixedForwardProvider
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData base _hw cluster
    hbasePos hself m hm
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  obtain ⟨hlower, hupper⟩ :=
    hgerm base cluster hbasePos hself hm
  refine ⟨⟨?_⟩⟩
  intro phi _hphi hw
  have hlowerTail := hw.eventually hlower
  have hupperTail := hw.eventually hupper
  constructor
  · filter_upwards [hlowerTail] with n hn
    have hcurrent :=
      factorData.cleanFactorCoordinateCurrentLowerNormal_eq_incoming
        hord (phi n)
    have hreturned :=
      factorData.actualWeightMovingLowerRootNormalReturn_eq_returned
        hord (phi n)
    simpa only [mu, hcurrent, hreturned] using hn
  · filter_upwards [hupperTail] with n hn
    have hcurrent :=
      factorData.cleanFactorCoordinateCurrentUpperNormal_eq_incoming
        hord (phi n)
    have hreturned :=
      factorData.actualWeightMovingUpperRootNormalReturn_eq_returned
        hord (phi n)
    simpa only [mu, hcurrent, hreturned] using hn

/-- The precise input needed at a fully self-dual two-face
cluster: construct the paired ordinary-square/reduced-colon core in
the concrete signed endpoint chart selected by the completion input. -/
def SixNodeCompletionTwoFaceSelfDualTwoFaceReturnCoreProvider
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
    ∀ input : SixNodeNeutralClusterTwoFaceReturnTransverseProductInput
      hlam completion hcard cluster,
    threeStepLimitPolynomial completion.cEven =
      threeStepLimitPolynomial completion.cOdd →
      Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
        (orderedCompletionSpectrum hlam completion hcard) base
          input.gamma input.beta input.pivot)

/-! ## The exact coefficient-square interface for the tied two-face core -/

/-- The four ordinary-square coefficient statements in (two
affine-normal coefficients and two corrected recovered-quadratic
coefficients) supply both reflected intrinsic-square germs. Together with
the separately displayed horizontal-face and reduced-colon conclusions,
they construct the complete paired core.

The four `I²` hypotheses below are the narrow coefficient-level residual:
reflection supplies the corresponding four upper-order statements. The
face/colon hypotheses are retained explicitly because they are logically
distinct uses of the radical signed-face ideals in ideal-membership criterion and the colon-ideal identity; ordinary-square membership alone does not imply them. -/
theorem
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_fourCoefficientSquares_and_faceColon
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (horder : lam gamma < lam beta)
    (hU : ∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawFactorNormalCoefficientIncrementGerm
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext henergyNext hfixed j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2)
    (hKcleared : ∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm
            (gamma := gamma) (beta := beta) (pivot := pivot)
              hlam hdet henergy hdetNext henergyNext hfixed j +
          sixNodeSignedEndpointLowerRawIdealMembershipQuadraticCorrectionGerm
            (pivot := pivot) hlam hdet henergy hdetNext j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2)
    (hlowerFace : AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointLowerRawReturnedNormal
        lam base gamma beta pivot)
      (fun p : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta ↦ p.2)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hlowerColon : AnalyticPairColonCancellationAt
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta ↦ p.2)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hupperFace : AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointUpperRawReturnedNormal
        lam base gamma beta pivot)
      (fun p : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta ↦ p.2)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hupperColon : AnalyticPairColonCancellationAt
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : SixNodeSignedEndpointTwoFaceReturnRaw gamma beta ↦ p.2)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) := by
  obtain ⟨hlowerSquare, hupperSquare⟩ :=
    analyticPairSquareMembershipAt_sixNodeSignedEndpointRaw_pair_of_lowerClearedIdealMembership
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta horder hU hKcleared
  exact
    nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_analyticGerms
      hlam hdet henergy hdetNext henergyNext hgb hbaseGamma hbaseBeta
        hlowerSquare hlowerFace hlowerColon hupperSquare hupperFace
          hupperColon

/-- At a fully tied two-face cluster, a paired core and the available completion products give the fixed-multiplier subsequence
law. -/
theorem SixNodeClusterSubsequenceFixedForwardData.nonempty_of_selfDualTwoFaceCore
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {base : Fin 6 → ℝ}
    (cluster : SixNodeCompletionClusterFixedPairData
      (orderedCompletionSpectrum hlam completion hcard) base
      (threeStepLimitPolynomial completion.cEven)
      (threeStepLimitPolynomial completion.cOdd) completion.energy)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard) w
      rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (input : SixNodeNeutralClusterTwoFaceReturnTransverseProductInput
      hlam completion hcard cluster)
    (core : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      (orderedCompletionSpectrum hlam completion hcard) base
        input.gamma input.beta input.pivot)
    {m : ℝ} (hm : m < 1) :
    Nonempty (SixNodeClusterSubsequenceFixedForwardData
      factorData base m) := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  obtain ⟨products⟩ := input.transverseProduct core
  have henergyPos : 0 < threeStepWeightEnergy mu base := by
    rw [cluster.energy_eq]
    exact completion.energy_pos
  obtain ⟨hlower, hupper⟩ := core.eventually_forward_of_transverseProduct_products
    hord cluster.weight_nonneg cluster.det_ne henergyPos
      cluster.next_det_ne cluster.next_energy_pos cluster.fixedSheet
      input.gamma_ne_beta input.base_gamma input.base_beta
      cluster.lowerRoot_mem cluster.upperRoot_mem
      products.lowerUnit_pos products.upperUnit_pos
      products.lower_product products.upper_product hm
  let germ : SixNodeSignedEndpointRawFixedForwardGermData mu base m := {
    gamma := input.gamma
    beta := input.beta
    pivot := input.pivot
    base_gamma := input.base_gamma
    base_beta := input.base_beta
    gamma_ne_beta := input.gamma_ne_beta
    gamma_ne_pivot := input.gamma_ne_pivot
    beta_ne_pivot := input.beta_ne_pivot
    base_sum := cluster.weight_sum
    lower_forward := hlower
    upper_forward := hupper }
  exact SixNodeClusterSubsequenceFixedForwardData.nonempty_of_rawSignedEndpointGerm
    hord factorData hwSum hwNonneg germ

/-- Support decomposition of the old completion-wide self-dual provider.
The unique-zero case is delegated to the ordinary one-face theorem, while
the two-zero case consumes exactly one self-dual core. -/
theorem sixNodeCompletionSelfDualFixedForwardProvider_of_supportGeometry
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hone : SixNodeCompletionOneFaceFixedForwardProvider
      hlam completion hcard)
    (hpositive : SixNodeCompletionPositiveSelfDualFixedForwardProvider
      hlam completion hcard)
    (htwo : SixNodeCompletionTwoFaceReturnTransverseProductProvider
      hlam completion hcard)
    (hcore : SixNodeCompletionTwoFaceSelfDualTwoFaceReturnCoreProvider
      hlam completion hcard) :
    SixNodeCompletionSelfDualFixedForwardProvider
      hlam completion hcard := by
  intro N rho sigma rhoReturn sigmaReturn factorData base hw cluster
    hself m hm
  let w : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  have hwSimplex (n : ℕ) : w n ∈ stdSimplex ℝ (Fin 6) :=
    orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero completion hcard (by omega) (N + n)
  by_cases hpositiveBase : ∀ i, 0 < base i
  · exact hpositive factorData base hw cluster hpositiveBase hself hm
  · have hsomeZero : ∃ alpha : Fin 6, base alpha = 0 := by
      push_neg at hpositiveBase
      obtain ⟨alpha, halpha⟩ := hpositiveBase
      exact ⟨alpha, le_antisymm halpha (cluster.weight_nonneg alpha)⟩
    by_cases htwoZero : ∃ gamma beta : Fin 6,
        gamma ≠ beta ∧ base gamma = 0 ∧ base beta = 0
    · obtain ⟨input⟩ := htwo base hw cluster htwoZero
      obtain ⟨core⟩ := hcore base hw cluster input hself
      exact
        SixNodeClusterSubsequenceFixedForwardData.nonempty_of_selfDualTwoFaceCore
          hlam completion hcard cluster factorData
            (fun n ↦ (hwSimplex n).2) (fun n ↦ (hwSimplex n).1)
              input core hm
    · obtain ⟨alpha, halpha⟩ := hsomeZero
      have hunique : ∃! i : Fin 6, base i = 0 := by
        refine ⟨alpha, halpha, ?_⟩
        intro i hi
        by_contra hne
        exact htwoZero ⟨alpha, i, Ne.symm hne, halpha, hi⟩
      exact hone factorData base hw cluster hunique hm

end

end ProofProject
