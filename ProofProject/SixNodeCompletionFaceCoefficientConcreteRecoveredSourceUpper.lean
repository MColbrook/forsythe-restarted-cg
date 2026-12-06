module

public import ProofProject.AnalyticPairSquareSelectedSourceCompletion
public import ProofProject.SixNodeCompletionRawRootColonSampling

@[expose] public section


/-!
# Concrete upper sampling on a fixed two-face chart

The returned normal and its denominator must be evaluated on the same exact
two-block return graph. The chart below therefore reconstructs the current
weight and feeds it to the moving-root physical-`q` map at zero
external mass. No next-pseudo-orbit gap is introduced as an independent
coordinate.

The final theorem isolates the two local inputs which remain:
the recovered analytic square-ideal decomposition with negative leading
coefficient, and the independent analytic-kappa step estimate.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators Topology

set_option maxHeartbeats 4000000

/-- The full upper chart. Its final scalar coordinate is the
omitted-upper signed amplitude. -/
abbrev SixNodeUpperFaceCoefficientConcreteChart (gamma beta : Fin 6) :=
  ((sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ)

/-- Read a point in lower raw order. -/
def sixNodeUpperFaceCoefficientLowerRawPoint {gamma beta : Fin 6}
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
  x

/-- Read the same point in reflected upper raw order. -/
def sixNodeUpperFaceCoefficientUpperRawPoint {gamma beta : Fin 6}
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) :
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
  ((x.1.1, x.2), x.1.2)

/-- Current weight reconstructed by the signed two-face chart. -/
def sixNodeUpperFaceCoefficientCurrentWeight
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) : Fin 6 → ℝ :=
  sixNodeSignedEndpointWeight base gamma beta pivot
    (sixNodeSignedEndpointLowerRawColonPack
      (sixNodeUpperFaceCoefficientLowerRawPoint x))

/-- The current lower root reconstructed in the fixed signed chart. -/
def sixNodeUpperFaceCoefficientCurrentLowerRoot
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) : ℝ :=
  sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
    (sixNodeSignedEndpointLowerRawColonPack
      (sixNodeUpperFaceCoefficientLowerRawPoint x))

/-- The current upper root reconstructed in the fixed signed chart. -/
def sixNodeUpperFaceCoefficientCurrentUpperRoot
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) : ℝ :=
  sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
    (sixNodeSignedEndpointLowerRawColonPack
      (sixNodeUpperFaceCoefficientLowerRawPoint x))

/-- The upper-face pivot factor `d_theta`. -/
def sixNodeUpperFaceCoefficientPivotD
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) : ℝ :=
  (sixNodeUpperFaceCoefficientCurrentLowerRoot lam base gamma beta pivot x - lam 1) *
    (lam 2 - sixNodeUpperFaceCoefficientCurrentLowerRoot
      lam base gamma beta pivot x)

/-- The upper source coordinate `a=-U(rho)`. -/
def sixNodeUpperFaceCoefficientPhysicalA
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) : ℝ :=
  -sixNodeSignedEndpointLowerRawPrimaryNormal lam base gamma beta pivot
    (sixNodeUpperFaceCoefficientLowerRawPoint x)

/-- The oriented full upper normal `q=-U(sigma)/(sigma-rho)`. -/
def sixNodeUpperFaceCoefficientPhysicalQ
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) : ℝ :=
  -sixNodeSignedEndpointUpperRawPrimaryNormal lam base gamma beta pivot
      (sixNodeUpperFaceCoefficientUpperRawPoint x) /
    (sixNodeUpperFaceCoefficientCurrentUpperRoot lam base gamma beta pivot x -
      sixNodeUpperFaceCoefficientCurrentLowerRoot lam base gamma beta pivot x)

/-- The exact-return upper physical coordinate on the moving-root
graph. Numerator and returned gap are evaluated on the same graph. -/
def sixNodeUpperFaceCoefficientReturnedPhysicalQ
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) : ℝ :=
  -sixNodeSignedEndpointUpperRawReturnedNormal
      lam base gamma beta pivot (sixNodeUpperFaceCoefficientUpperRawPoint x) /
    (sixNodeSignedEndpointReturnedUpperRoot lam base gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack
          (sixNodeUpperFaceCoefficientLowerRawPoint x)) -
      sixNodeSignedEndpointReturnedLowerRoot lam base gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack
          (sixNodeUpperFaceCoefficientLowerRawPoint x)))

/-- The normalized upper exact-return source difference in the exceptional-face coefficient. -/
def sixNodeUpperFaceCoefficientRawSourceDifference
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (x : SixNodeUpperFaceCoefficientConcreteChart gamma beta) : ℝ :=
  sixNodeUpperFaceCoefficientReturnedPhysicalQ lam base gamma beta pivot x -
    sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot x

/-- Embed the actual lower-ordered signed source in the fixed upper chart. -/
def sixNodeUpperFaceCoefficientConcreteSample
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (w : ℕ → Fin 6 → ℝ) (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (_rho _sigma : ℕ → ℝ) (n : ℕ) :
    SixNodeUpperFaceCoefficientConcreteChart gamma beta :=
  sixNodeSignedEndpointLowerRawSourceOfWeight
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
      (w n) (hwSum n)

namespace SixNodePseudoOrbitFactorSequenceData

/-- The concrete upper sample tends to the chart origin. -/
theorem tendsto_sixNodeUpperFaceCoefficientConcreteSample_zero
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
      (sixNodeUpperFaceCoefficientConcreteSample lam base gamma beta pivot
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum w hwSum rho sigma)
      atTop (nhds 0) := by
  let raw : ℕ →
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
    fun n ↦ sixNodeSignedEndpointLowerRawSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (w n) (hwSum n)
  have hraw : Tendsto raw atTop (nhds 0) := by
    simpa only [raw] using
      tendsto_sixNodeSignedEndpointLowerRawSourceOfWeight_zero
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hw
  change Tendsto raw atTop (nhds 0)
  exact hraw

/-- The four physical upper sampling identities. -/
theorem sixNodeUpperFaceCoefficientConcreteSample_physicalIdentities
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hbeta : beta = 4)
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
    let sample := sixNodeUpperFaceCoefficientConcreteSample
      lam base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
        hbaseSum w hwSum rho sigma n
    sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot sample =
        sixNodeUpperExceptionalPivotDissipation lam rho n ∧
      sample.2 ^ 2 = w n 4 ∧
      sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot sample =
        data.upperExceptionalPhysicalA n ∧
      sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot sample =
        data.upperExceptionalPhysicalQ n ∧
      sixNodeUpperFaceCoefficientRawSourceDifference
          lam base gamma beta pivot sample =
        -data.upperReturnedNormal n /
            (sigmaReturn n - rhoReturn n) -
          data.upperExceptionalPhysicalQ n := by
  dsimp only
  let lowerSource := sixNodeSignedEndpointLowerRawSourceOfWeight
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
      (w n) (hwSum n)
  let upperSource := sixNodeSignedEndpointUpperRawSourceOfWeight
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
      (w n) (hwSum n)
  have hroots := data.sixNodeSignedEndpointLowerRaw_currentRoots_sourceOfWeight_eq
    hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg n
  have hlowerPrimary :=
    data.sixNodeSignedEndpointLowerRawPrimaryNormal_sourceOfWeight_eq
      hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg n
  have hupperPrimary :=
    data.sixNodeSignedEndpointUpperRawPrimaryNormal_sourceOfWeight_eq
      hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg n
  have hupperReturned :
      sixNodeSignedEndpointUpperRawReturnedNormal
          lam base gamma beta pivot upperSource =
        data.upperReturnedNormal n := by
    rw [show upperSource =
        sixNodeSignedEndpointUpperRawSourceOfWeight
          base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
            hbaseSum (w n) (hwSum n) by rfl]
    rw [sixNodeSignedEndpointUpperRawReturnedNormal_sourceOfWeight_eq
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum (hwSum n)
        (hwNonneg n gamma) (hwNonneg n beta)]
    exact data.actualWeightMovingUpperRootNormalReturn_eq_returned hord n
  have hamp : (lowerSource.2) ^ 2 = w n 4 := by
    change Real.sqrt (w n beta) ^ 2 = w n 4
    rw [Real.sq_sqrt (hwNonneg n beta), hbeta]
  have hrawPoints :
      sixNodeUpperFaceCoefficientLowerRawPoint
          (sixNodeUpperFaceCoefficientConcreteSample
            lam base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
              hbaseSum w hwSum rho sigma n) = lowerSource ∧
        sixNodeUpperFaceCoefficientUpperRawPoint
          (sixNodeUpperFaceCoefficientConcreteSample
            lam base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
              hbaseSum w hwSum rho sigma n) = upperSource := by
    exact ⟨rfl, rfl⟩
  rcases hrawPoints with ⟨hlowerPoint, hupperPoint⟩
  have hweight :
      sixNodeUpperFaceCoefficientCurrentWeight base gamma beta pivot
          (sixNodeUpperFaceCoefficientConcreteSample
            lam base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
              hbaseSum w hwSum rho sigma n) = w n := by
    unfold sixNodeUpperFaceCoefficientCurrentWeight
    rw [hlowerPoint]
    have h := sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum (hwSum n)
        (hwNonneg n gamma) (hwNonneg n beta)
    simpa only [lowerSource, sixNodeSignedEndpointLowerRawSourceOfWeight,
      sixNodeSignedEndpointLowerRawColonPack,
      sixNodeSignedEndpointParameterizedWeight] using h
  have hweightRaw :
      sixNodeSignedEndpointWeight base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack lowerSource) = w n := by
    simpa only [sixNodeUpperFaceCoefficientCurrentWeight, hlowerPoint] using hweight
  have hfactorReturn :=
    data.explicitRecoveredQuadratic_return_factorization hord.injective n
  have hrsReturn : rhoReturn n < sigmaReturn n :=
    (data.rootReturn n).2.1.2.trans
      (hord.2.2.1.trans (data.rootReturn n).2.2.1)
  have hreturnedLower :
      sixNodeSignedEndpointReturnedLowerRoot lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack lowerSource) =
        rhoReturn n :=
    sixNodeSignedEndpointReturnedLowerRoot_eq_of_reconstruction
      hweightRaw hfactorReturn hrsReturn
  have hreturnedUpper :
      sixNodeSignedEndpointReturnedUpperRoot lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack lowerSource) =
        sigmaReturn n :=
    sixNodeSignedEndpointReturnedUpperRoot_eq_of_reconstruction
      hweightRaw hfactorReturn hrsReturn
  have hreturnedPhysical :
      sixNodeUpperFaceCoefficientReturnedPhysicalQ lam base gamma beta pivot
          (sixNodeUpperFaceCoefficientConcreteSample
            lam base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
              hbaseSum w hwSum rho sigma n) =
        -data.upperReturnedNormal n /
          (sigmaReturn n - rhoReturn n) := by
    unfold sixNodeUpperFaceCoefficientReturnedPhysicalQ
    rw [hupperPoint, hlowerPoint, hupperReturned,
      hreturnedUpper, hreturnedLower]
  have hphysicalQ :
      sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot
          (sixNodeUpperFaceCoefficientConcreteSample
            lam base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
              hbaseSum w hwSum rho sigma n) =
        data.upperExceptionalPhysicalQ n := by
    unfold sixNodeUpperFaceCoefficientPhysicalQ
      sixNodeUpperFaceCoefficientCurrentUpperRoot
      sixNodeUpperFaceCoefficientCurrentLowerRoot
    rw [hupperPoint, hlowerPoint, hroots.1, hroots.2]
    simpa [upperExceptionalPhysicalQ, upperSource] using
      congrArg (fun t : ℝ ↦ -t / (sigma n - rho n)) hupperPrimary
  constructor
  · unfold sixNodeUpperFaceCoefficientPivotD
      sixNodeUpperFaceCoefficientCurrentLowerRoot
    rw [hlowerPoint, hroots.1]
    rfl
  constructor
  · simpa only [sixNodeUpperFaceCoefficientConcreteSample, lowerSource] using hamp
  constructor
  · unfold sixNodeUpperFaceCoefficientPhysicalA
    rw [hlowerPoint]
    simpa [upperExceptionalPhysicalA, lowerSource] using
      congrArg Neg.neg hlowerPrimary
  constructor
  · exact hphysicalQ
  · unfold sixNodeUpperFaceCoefficientRawSourceDifference
    rw [hreturnedPhysical, hphysicalQ]

/-- Concrete upper bridge. The remaining assumptions are exactly
one local recovered analytic decomposition and the independent analytic-kappa representation and step estimate. -/
theorem exists_upperSelectedSource_of_concrete_FaceCoefficient_recovered_chart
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
    (hbeta : beta = 4)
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
      SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ}
    (hcoeffA : AnalyticAt ℝ coeffA 0) (hcoeffA_neg : coeffA 0 < 0)
    (hcoeffMixed : AnalyticAt ℝ coeffMixed 0)
    (hf₂ : AnalyticAt ℝ f₂ 0)
    (hdecomp : ∀ᶠ x in nhds 0,
      sixNodeUpperFaceCoefficientRawSourceDifference
            (orderedCompletionSpectrum hlam0 completion hcard)
            base gamma beta pivot x =
        sixNodeUpperFaceCoefficientPivotD
              (orderedCompletionSpectrum hlam0 completion hcard)
              base gamma beta pivot x *
            sixNodeUpperFaceCoefficientPhysicalA
              (orderedCompletionSpectrum hlam0 completion hcard)
              base gamma beta pivot x ^ 2 * coeffA x +
        sixNodeUpperFaceCoefficientPivotD
              (orderedCompletionSpectrum hlam0 completion hcard)
              base gamma beta pivot x * x.2 ^ 2 *
            sixNodeUpperFaceCoefficientPhysicalA
              (orderedCompletionSpectrum hlam0 completion hcard)
              base gamma beta pivot x *
            sixNodeUpperFaceCoefficientPhysicalQ
              (orderedCompletionSpectrum hlam0 completion hcard)
              base gamma beta pivot x * coeffMixed x +
        x.2 ^ 2 *
            sixNodeUpperFaceCoefficientPhysicalQ
              (orderedCompletionSpectrum hlam0 completion hcard)
              base gamma beta pivot x ^ 2 * f₂ x)
    {z : ℕ → E} {z₀ : E} {kappa : E → ℝ}
    (hkappa : AnalyticAt ℝ kappa z₀)
    (hz : Tendsto z atTop (nhds z₀))
    (hkappaRepresentation : ∀ᶠ n in atTop,
      -f₂ (sixNodeUpperFaceCoefficientConcreteSample
          (orderedCompletionSpectrum hlam0 completion hcard)
          base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
            hbaseSum
            (fun n ↦ orderedCompletionRetraction
              hlam0 completion hcard (N + n))
            (fun n ↦ by
              simpa [sixNodeCanonicalWeightOrbit] using
                (data.block n).weight_sum (0 : Fin 4))
            rho sigma n) /
          sixNodeUpperExceptionalDynamicEnergySlope
            hlam0 completion hcard data n = kappa (z n))
    {Cstep : ℝ} (hCstep : 0 ≤ Cstep)
    (hstep : ∀ᶠ n in atTop,
      ‖z (n + 1) - z n‖ ≤ Cstep *
        sixNodeUpperExceptionalAdaptedQuotientParameterScale
          hlam0 completion hcard N data n) :
    ∃ source : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
        hlam0 completion hcard N rho sigma rhoReturn sigmaReturn data,
      Nonempty (SixNodeUpperExceptionalAdaptedQuotientSelectedDynamicKappaData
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
  let sample := sixNodeUpperFaceCoefficientConcreteSample
    mu base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
      w hwSum rho sigma
  have hsample : Tendsto sample atTop (nhds 0) := by
    exact data.tendsto_sixNodeUpperFaceCoefficientConcreteSample_zero
      hord hbaseGamma hbaseBeta hgb hgp hbp horder hbaseSum hdet henergy
        hwSum hwNonneg (by simpa only [mu, w] using hw)
  have hident (n : ℕ) :=
    data.sixNodeUpperFaceCoefficientConcreteSample_physicalIdentities
      hord hbeta hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        hwSum hwNonneg n
  have hd : ∀ᶠ n in atTop,
      sixNodeUpperFaceCoefficientPivotD mu base gamma beta pivot (sample n) =
        sixNodeUpperExceptionalPivotDissipation mu rho n :=
    Filter.Eventually.of_forall fun n ↦ (hident n).1
  have hv : ∀ᶠ n in atTop,
      (sample n).2 ^ 2 =
        sixNodeUpperExceptionalOmittedMass hlam0 completion hcard N n := by
    apply Filter.Eventually.of_forall
    intro n
    simpa only [sixNodeUpperExceptionalOmittedMass, w, hbeta] using
      (hident n).2.1
  have ha : ∀ᶠ n in atTop,
      sixNodeUpperFaceCoefficientPhysicalA mu base gamma beta pivot (sample n) =
        data.upperExceptionalPhysicalA n :=
    Filter.Eventually.of_forall fun n ↦ (hident n).2.2.1
  have hq : ∀ᶠ n in atTop,
      sixNodeUpperFaceCoefficientPhysicalQ mu base gamma beta pivot (sample n) =
        data.upperExceptionalPhysicalQ n :=
    Filter.Eventually.of_forall fun n ↦ (hident n).2.2.2.1
  have hraw : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalExternalPhysicalQSlice
            hlam0 completion hcard N data n 0 -
          data.upperExceptionalPhysicalQ n =
        sixNodeUpperFaceCoefficientRawSourceDifference
          mu base gamma beta pivot (sample n) := by
    apply Filter.Eventually.of_forall
    intro n
    rw [data.upperExceptionalExternalPhysicalQSlice_zero_eq_returned
      hlam0 completion hcard n]
    exact (hident n).2.2.2.2.symm
  exact data.exists_upperSelectedSource_of_sampled_recovered_and_analyticKappa
    hlam0 completion hcard hcoeffA hcoeffA_neg hcoeffMixed hf₂ hdecomp
      hsample hraw hd hv ha hq hkappa hz hkappaRepresentation hCstep hstep

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
