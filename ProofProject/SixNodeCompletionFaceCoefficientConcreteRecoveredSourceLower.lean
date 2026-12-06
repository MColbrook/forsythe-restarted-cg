module

public import ProofProject.AnalyticPairSquareSelectedSourceCompletion
public import ProofProject.SixNodeCompletionRawRootColonSampling

@[expose] public section


/-!
# Concrete reflected sampling on a fixed two-face chart

The returned normal and its denominator are evaluated on the same exact
two-block return graph. The chart reconstructs the current weight and feeds
it to the moving-root physical-`q` map at zero external mass; no
next-pseudo-orbit gap is introduced as an independent coordinate.

The final theorem in this file reduces the lower selected-source construction
to the local analytic remainder decomposition (including its negative
leading coefficient) and to the separate analytic-kappa estimate. It
does not assert the corresponding upper-face construction and does not make a
completion-level compact-family selection.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators Topology

set_option maxHeartbeats 4000000

/-- The full reflected chart. Its last two scalar coordinates are,
in order, the upper-pivot signed amplitude and the omitted-lower signed
amplitude. -/
abbrev SixNodeLowerFaceCoefficientConcreteChart (gamma beta : Fin 6) :=
  ((sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ)

/-- Read a point in the upper raw signed-amplitude ordering. -/
def sixNodeLowerFaceCoefficientUpperRawPoint {gamma beta : Fin 6}
    (x : SixNodeLowerFaceCoefficientConcreteChart gamma beta) :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
  x

/-- The same point read in the reflected lower raw ordering. -/
def sixNodeLowerFaceCoefficientLowerRawPoint {gamma beta : Fin 6}
    (x : SixNodeLowerFaceCoefficientConcreteChart gamma beta) :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
  ((x.1.1, x.2), x.1.2)

/-- Current weight reconstructed by the signed two-face chart. -/
def sixNodeLowerFaceCoefficientCurrentWeight
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeLowerFaceCoefficientConcreteChart gamma beta) : Fin 6 → ℝ :=
  sixNodeSignedEndpointWeight base gamma beta pivot
    (sixNodeSignedEndpointUpperRawColonPack
      (sixNodeLowerFaceCoefficientUpperRawPoint x))

/-- The current lower root, reconstructed in the fixed signed chart. -/
def sixNodeLowerFaceCoefficientCurrentLowerRoot
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeLowerFaceCoefficientConcreteChart gamma beta) : ℝ :=
  sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
    (sixNodeSignedEndpointUpperRawColonPack
      (sixNodeLowerFaceCoefficientUpperRawPoint x))

/-- The current upper root, reconstructed in the fixed signed chart. -/
def sixNodeLowerFaceCoefficientCurrentUpperRoot
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeLowerFaceCoefficientConcreteChart gamma beta) : ℝ :=
  sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
    (sixNodeSignedEndpointUpperRawColonPack
      (sixNodeLowerFaceCoefficientUpperRawPoint x))

/-- The reflected pivot factor `d_theta`. -/
def sixNodeLowerFaceCoefficientPivotD
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeLowerFaceCoefficientConcreteChart gamma beta) : ℝ :=
  (sixNodeLowerFaceCoefficientCurrentUpperRoot lam base gamma beta pivot x - lam 3) *
    (lam 4 - sixNodeLowerFaceCoefficientCurrentUpperRoot
      lam base gamma beta pivot x)

/-- The reflected source coordinate `a=-U(sigma)`. -/
def sixNodeLowerFaceCoefficientPhysicalA
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeLowerFaceCoefficientConcreteChart gamma beta) : ℝ :=
  -sixNodeSignedEndpointUpperRawPrimaryNormal lam base gamma beta pivot
    (sixNodeLowerFaceCoefficientUpperRawPoint x)

/-- The reflected oriented full normal `q=-U(rho)/(sigma-rho)`. -/
def sixNodeLowerFaceCoefficientPhysicalQ
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeLowerFaceCoefficientConcreteChart gamma beta) : ℝ :=
  -sixNodeSignedEndpointLowerRawPrimaryNormal lam base gamma beta pivot
      (sixNodeLowerFaceCoefficientLowerRawPoint x) /
    (sixNodeLowerFaceCoefficientCurrentUpperRoot lam base gamma beta pivot x -
      sixNodeLowerFaceCoefficientCurrentLowerRoot lam base gamma beta pivot x)

/-- The exact-return reflected physical coordinate on the moving-root
graph. Numerator and returned gap are evaluated on the same graph. -/
def sixNodeLowerFaceCoefficientReturnedPhysicalQ
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeLowerFaceCoefficientConcreteChart gamma beta) : ℝ :=
  -sixNodeSignedEndpointLowerRawReturnedNormal
      lam base gamma beta pivot (sixNodeLowerFaceCoefficientLowerRawPoint x) /
    (sixNodeSignedEndpointReturnedUpperRoot lam base gamma beta pivot
        (sixNodeSignedEndpointUpperRawColonPack
          (sixNodeLowerFaceCoefficientUpperRawPoint x)) -
      sixNodeSignedEndpointReturnedLowerRoot lam base gamma beta pivot
        (sixNodeSignedEndpointUpperRawColonPack
          (sixNodeLowerFaceCoefficientUpperRawPoint x)))

/-- The normalized reflected exact-return source difference sampled
in the exceptional-face coefficient. -/
def sixNodeLowerFaceCoefficientRawSourceDifference
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeLowerFaceCoefficientConcreteChart gamma beta) : ℝ :=
  sixNodeLowerFaceCoefficientReturnedPhysicalQ lam base gamma beta pivot x -
    sixNodeLowerFaceCoefficientPhysicalQ lam base gamma beta pivot x

/-- Embed the actual upper-ordered signed source in the fixed reflected
chart. -/
def sixNodeLowerFaceCoefficientConcreteSample
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (w : ℕ → Fin 6 → ℝ) (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (_rho _sigma : ℕ → ℝ) (n : ℕ) :
    SixNodeLowerFaceCoefficientConcreteChart gamma beta :=
  sixNodeSignedEndpointUpperRawSourceOfWeight
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
      (w n) (hwSum n)

namespace SixNodePseudoOrbitFactorSequenceData

/-- The concrete reflected sample tends to the chart origin. -/
theorem tendsto_sixNodeLowerFaceCoefficientConcreteSample_zero
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto w atTop (nhds base)) :
    Tendsto
      (sixNodeLowerFaceCoefficientConcreteSample lam base gamma beta pivot
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum w hwSum rho sigma)
      atTop (nhds 0) := by
  let raw : ℕ →
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
    fun n ↦ sixNodeSignedEndpointUpperRawSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (w n) (hwSum n)
  have hraw : Tendsto raw atTop (nhds 0) := by
    simpa only [raw] using
      tendsto_sixNodeSignedEndpointUpperRawSourceOfWeight_zero
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hw
  change Tendsto raw atTop (nhds 0)
  exact hraw

/-- Every physical sampling identity needed by the reflected selected-source theorem holds at the concrete enlarged-chart sample. -/
theorem sixNodeLowerFaceCoefficientConcreteSample_physicalIdentities
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hgamma : gamma = 1)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i) (n : ℕ) :
    let sample := sixNodeLowerFaceCoefficientConcreteSample
      lam base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
        hbaseSum w hwSum rho sigma n
    sixNodeLowerFaceCoefficientPivotD lam base gamma beta pivot sample =
        sixNodeLowerExceptionalPivotDissipation lam sigma n ∧
      sample.2 ^ 2 = w n 1 ∧
      sixNodeLowerFaceCoefficientPhysicalA lam base gamma beta pivot sample =
        data.lowerExceptionalPhysicalA n ∧
      sixNodeLowerFaceCoefficientPhysicalQ lam base gamma beta pivot sample =
        data.lowerExceptionalPhysicalQ n ∧
      sixNodeLowerFaceCoefficientRawSourceDifference
          lam base gamma beta pivot sample =
        -data.lowerReturnedNormal n /
            (sigmaReturn n - rhoReturn n) -
          data.lowerExceptionalPhysicalQ n := by
  dsimp only
  let upperSource := sixNodeSignedEndpointUpperRawSourceOfWeight
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
      (w n) (hwSum n)
  let lowerSource := sixNodeSignedEndpointLowerRawSourceOfWeight
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
      (w n) (hwSum n)
  have hroots := data.sixNodeSignedEndpointUpperRaw_currentRoots_sourceOfWeight_eq
    hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg n
  have hupperPrimary :=
    data.sixNodeSignedEndpointUpperRawPrimaryNormal_sourceOfWeight_eq
      hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg n
  have hlowerPrimary :=
    data.sixNodeSignedEndpointLowerRawPrimaryNormal_sourceOfWeight_eq
      hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg n
  have hlowerReturned :
      sixNodeSignedEndpointLowerRawReturnedNormal
          lam base gamma beta pivot lowerSource =
        data.lowerReturnedNormal n := by
    rw [show lowerSource =
        sixNodeSignedEndpointLowerRawSourceOfWeight
          base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
            hbaseSum (w n) (hwSum n) by rfl]
    rw [sixNodeSignedEndpointLowerRawReturnedNormal_sourceOfWeight_eq
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum (hwSum n)
        (hwNonneg n gamma) (hwNonneg n beta)]
    exact data.actualWeightMovingLowerRootNormalReturn_eq_returned hord n
  have hamp : (upperSource.2) ^ 2 = w n 1 := by
    change Real.sqrt (w n gamma) ^ 2 = w n 1
    rw [Real.sq_sqrt (hwNonneg n gamma), hgamma]
  have hrawPoints :
      sixNodeLowerFaceCoefficientUpperRawPoint
          (sixNodeLowerFaceCoefficientConcreteSample
            lam base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
              hbaseSum w hwSum rho sigma n) = upperSource ∧
        sixNodeLowerFaceCoefficientLowerRawPoint
          (sixNodeLowerFaceCoefficientConcreteSample
            lam base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
              hbaseSum w hwSum rho sigma n) = lowerSource := by
    exact ⟨rfl, rfl⟩
  rcases hrawPoints with ⟨hupperPoint, hlowerPoint⟩
  have hweight :
      sixNodeLowerFaceCoefficientCurrentWeight base gamma beta pivot
          (sixNodeLowerFaceCoefficientConcreteSample
            lam base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
              hbaseSum w hwSum rho sigma n) = w n := by
    unfold sixNodeLowerFaceCoefficientCurrentWeight
    rw [hupperPoint]
    have h := sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum (hwSum n)
        (hwNonneg n gamma) (hwNonneg n beta)
    simpa only [upperSource, sixNodeSignedEndpointUpperRawSourceOfWeight,
      sixNodeSignedEndpointUpperRawColonPack,
      sixNodeSignedEndpointParameterizedWeight] using h
  have hweightRaw :
      sixNodeSignedEndpointWeight base gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack upperSource) = w n := by
    simpa only [sixNodeLowerFaceCoefficientCurrentWeight, hupperPoint] using hweight
  have hfactorReturn :=
    data.explicitRecoveredQuadratic_return_factorization hord.injective n
  have hrsReturn : rhoReturn n < sigmaReturn n :=
    (data.rootReturn n).2.1.2.trans
      (hord.2.2.1.trans (data.rootReturn n).2.2.1)
  have hreturnedLowerRoot :
      sixNodeSignedEndpointReturnedLowerRoot lam base gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack upperSource) =
        rhoReturn n :=
    sixNodeSignedEndpointReturnedLowerRoot_eq_of_reconstruction
      hweightRaw hfactorReturn hrsReturn
  have hreturnedUpperRoot :
      sixNodeSignedEndpointReturnedUpperRoot lam base gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack upperSource) =
        sigmaReturn n :=
    sixNodeSignedEndpointReturnedUpperRoot_eq_of_reconstruction
      hweightRaw hfactorReturn hrsReturn
  have hreturnedPhysical :
      sixNodeLowerFaceCoefficientReturnedPhysicalQ lam base gamma beta pivot
          (sixNodeLowerFaceCoefficientConcreteSample
            lam base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
              hbaseSum w hwSum rho sigma n) =
        -data.lowerReturnedNormal n /
          (sigmaReturn n - rhoReturn n) := by
    unfold sixNodeLowerFaceCoefficientReturnedPhysicalQ
    rw [hlowerPoint, hupperPoint, hlowerReturned,
      hreturnedUpperRoot, hreturnedLowerRoot]
  have hphysicalQ :
      sixNodeLowerFaceCoefficientPhysicalQ lam base gamma beta pivot
          (sixNodeLowerFaceCoefficientConcreteSample
            lam base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
              hbaseSum w hwSum rho sigma n) =
        data.lowerExceptionalPhysicalQ n := by
    unfold sixNodeLowerFaceCoefficientPhysicalQ
      sixNodeLowerFaceCoefficientCurrentUpperRoot
      sixNodeLowerFaceCoefficientCurrentLowerRoot
    rw [hlowerPoint, hupperPoint, hroots.1, hroots.2]
    simpa [lowerExceptionalPhysicalQ, lowerSource] using
      congrArg (fun t : ℝ ↦ -t / (sigma n - rho n)) hlowerPrimary
  constructor
  · unfold sixNodeLowerFaceCoefficientPivotD
      sixNodeLowerFaceCoefficientCurrentUpperRoot
    rw [hupperPoint, hroots.2]
    rfl
  constructor
  · simpa only [sixNodeLowerFaceCoefficientConcreteSample, upperSource] using hamp
  constructor
  · unfold sixNodeLowerFaceCoefficientPhysicalA
    rw [hupperPoint]
    simpa [lowerExceptionalPhysicalA, upperSource] using congrArg Neg.neg hupperPrimary
  constructor
  · exact hphysicalQ
  · unfold sixNodeLowerFaceCoefficientRawSourceDifference
    rw [hreturnedPhysical, hphysicalQ]

/-- Selection on the lower face from a local analytic decomposition with negative
leading coefficient and the representation and step estimate for `kappa`. -/
theorem exists_lowerSelectedSource_of_concrete_FaceCoefficient_recovered_chart
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam0 : iota → ℝ} (hlam0 : Function.Injective lam0)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam0 y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam0 completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam0 completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    {base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hgamma : gamma = 1)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (horder : orderedCompletionSpectrum hlam0 completion hcard gamma <
      orderedCompletionSpectrum hlam0 completion hcard beta)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3
      (orderedCompletionSpectrum hlam0 completion hcard) base).det ≠ 0)
    (henergy : threeStepWeightEnergy
      (orderedCompletionSpectrum hlam0 completion hcard) base ≠ 0)
    (hw : Tendsto
      (fun n ↦ orderedCompletionRetraction hlam0 completion hcard (N + n))
      atTop (nhds base))
    {coeffA coeffMixed f₂ :
      SixNodeLowerFaceCoefficientConcreteChart gamma beta → ℝ}
    (hcoeffA : AnalyticAt ℝ coeffA 0) (hcoeffA_neg : coeffA 0 < 0)
    (hcoeffMixed : AnalyticAt ℝ coeffMixed 0)
    (hf₂ : AnalyticAt ℝ f₂ 0)
    (hdecomp : ∀ᶠ x in nhds 0,
      sixNodeLowerFaceCoefficientRawSourceDifference
            (orderedCompletionSpectrum hlam0 completion hcard)
            base gamma beta pivot x =
        sixNodeLowerFaceCoefficientPivotD
              (orderedCompletionSpectrum hlam0 completion hcard)
              base gamma beta pivot x *
            sixNodeLowerFaceCoefficientPhysicalA
              (orderedCompletionSpectrum hlam0 completion hcard)
              base gamma beta pivot x ^ 2 * coeffA x +
        sixNodeLowerFaceCoefficientPivotD
              (orderedCompletionSpectrum hlam0 completion hcard)
              base gamma beta pivot x * x.2 ^ 2 *
            sixNodeLowerFaceCoefficientPhysicalA
              (orderedCompletionSpectrum hlam0 completion hcard)
              base gamma beta pivot x *
            sixNodeLowerFaceCoefficientPhysicalQ
              (orderedCompletionSpectrum hlam0 completion hcard)
              base gamma beta pivot x * coeffMixed x +
        x.2 ^ 2 *
            sixNodeLowerFaceCoefficientPhysicalQ
              (orderedCompletionSpectrum hlam0 completion hcard)
              base gamma beta pivot x ^ 2 * f₂ x)
    {z : ℕ → E} {z₀ : E} {kappa : E → ℝ}
    (hkappa : AnalyticAt ℝ kappa z₀)
    (hz : Tendsto z atTop (nhds z₀))
    (hkappaRepresentation : ∀ᶠ n in atTop,
      -f₂ (sixNodeLowerFaceCoefficientConcreteSample
          (orderedCompletionSpectrum hlam0 completion hcard)
          base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
            hbaseSum
            (fun n ↦ orderedCompletionRetraction
              hlam0 completion hcard (N + n))
            (fun n ↦ by
              simpa [sixNodeCanonicalWeightOrbit] using
                (data.block n).weight_sum (0 : Fin 4))
            rho sigma n) /
          sixNodeLowerExceptionalDynamicEnergySlope
            hlam0 completion hcard data n = kappa (z n))
    {Cstep : ℝ} (hCstep : 0 ≤ Cstep)
    (hstep : ∀ᶠ n in atTop,
      ‖z (n + 1) - z n‖ ≤ Cstep *
        sixNodeLowerExceptionalAdaptedQuotientParameterScale
          hlam0 completion hcard N data n) :
    ∃ source : SixNodeLowerExceptionalFaceCoefficientIntrinsicData
        hlam0 completion hcard N rho sigma rhoReturn sigmaReturn data,
      Nonempty (SixNodeLowerExceptionalAdaptedQuotientSelectedDynamicKappaData
        hlam0 completion hcard N rho sigma rhoReturn sigmaReturn data
          source) := by
  let mu := orderedCompletionSpectrum hlam0 completion hcard
  let w : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam0 completion hcard (N + n)
  have hord : SixNodeStrictOrder mu := by
    have hmono := orderedCompletionSpectrum_strictMono hlam0 completion hcard
    exact ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hwSum : ∀ n, ∑ i : Fin 6, w n i = 1 := by
    intro n
    simpa [w, sixNodeCanonicalWeightOrbit] using
      (data.block n).weight_sum (0 : Fin 4)
  have hwNonneg : ∀ n i, 0 ≤ w n i := by
    intro n i
    have hp : 0 < w n i := by
      simpa [w, sixNodeCanonicalWeightOrbit] using
        (data.block n).weight_positive (0 : Fin 4) i
    exact hp.le
  let sample := sixNodeLowerFaceCoefficientConcreteSample
    mu base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
      w hwSum rho sigma
  have hsample : Tendsto sample atTop (nhds 0) := by
    exact data.tendsto_sixNodeLowerFaceCoefficientConcreteSample_zero
      hord hbaseGamma hbaseBeta hgb hgp hbp horder hbaseSum hdet henergy
        hwSum hwNonneg (by simpa only [mu, w] using hw)
  have hident (n : ℕ) :=
    data.sixNodeLowerFaceCoefficientConcreteSample_physicalIdentities
      hord hgamma hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        hwSum hwNonneg n
  have hd : ∀ᶠ n in atTop,
      sixNodeLowerFaceCoefficientPivotD mu base gamma beta pivot (sample n) =
        sixNodeLowerExceptionalPivotDissipation mu sigma n :=
    Filter.Eventually.of_forall fun n ↦ (hident n).1
  have hv : ∀ᶠ n in atTop,
      (sample n).2 ^ 2 =
        sixNodeLowerExceptionalOmittedMass hlam0 completion hcard N n := by
    apply Filter.Eventually.of_forall
    intro n
    simpa only [sixNodeLowerExceptionalOmittedMass, w, hgamma] using
      (hident n).2.1
  have ha : ∀ᶠ n in atTop,
      sixNodeLowerFaceCoefficientPhysicalA mu base gamma beta pivot (sample n) =
        data.lowerExceptionalPhysicalA n :=
    Filter.Eventually.of_forall fun n ↦ (hident n).2.2.1
  have hq : ∀ᶠ n in atTop,
      sixNodeLowerFaceCoefficientPhysicalQ mu base gamma beta pivot (sample n) =
        data.lowerExceptionalPhysicalQ n :=
    Filter.Eventually.of_forall fun n ↦ (hident n).2.2.2.1
  have hraw : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalExternalPhysicalQSlice
            hlam0 completion hcard N data n 0 -
          data.lowerExceptionalPhysicalQ n =
        sixNodeLowerFaceCoefficientRawSourceDifference
          mu base gamma beta pivot (sample n) := by
    apply Filter.Eventually.of_forall
    intro n
    rw [data.lowerExceptionalExternalPhysicalQSlice_zero_eq_returned
      hlam0 completion hcard n]
    exact (hident n).2.2.2.2.symm
  exact data.exists_lowerSelectedSource_of_sampled_recovered_and_analyticKappa
    hlam0 completion hcard hcoeffA hcoeffA_neg hcoeffMixed hf₂ hdecomp
      hsample hraw hd hv ha hq hkappa hz hkappaRepresentation hCstep hstep

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
