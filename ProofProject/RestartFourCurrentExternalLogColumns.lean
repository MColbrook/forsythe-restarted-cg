module

public import ProofProject.RestartFourExternalPhaseColumn
public import ProofProject.RestartFourPhaseExternalMultiplierJet
public import ProofProject.RestartFourCurrentLogWeightChart

@[expose] public section


/-!
# External columns in the current scalar and logarithmic charts

This file transports the probability-insertion column through the
current intrinsic chart. It is the input-side bridge needed to identify the
linear `E_h` terms and the logarithmic external multiplier in the two-restart expansion.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

local notation "RestartFourState" => (Fin 7 → ℝ)
local notation "RestartFourWeight" => (Fin 8 → ℝ)

set_option maxHeartbeats 5000000

/-- The physical scalar-chart line which inserts one external mass at a
displayed fixed-sheet point. -/
def restartFourCurrentExternalScalarStateCurve
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2) (t : ℝ) :
    RestartFourState :=
  restartFourScaledCoreExternalStateCurve
    (restartFourCriticalB d q) a g t

@[simp]
theorem restartFourCurrentExternalScalarStateCurve_zero
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2) :
    restartFourCurrentExternalScalarStateCurve d q a g 0 =
      restartFourAffineFixedSheetState (restartFourCriticalB d q) a := by
  exact restartFourScaledCoreExternalStateCurve_zero _ _ _

/-- The current intrinsic encoder sends the physical external-coordinate
line to the probability-insertion line used by the Uvarov jet. -/
theorem restartFourCurrentExternalScalarStateCurve_toWeight
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q a : ℝ} {g : Fin 2}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetQ :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0)
    (hsource : (q, restartFourPhaseCoefficientBase a) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source)
    (t : ℝ) :
    restartFourCurrentIntrinsicScalarChartToWeight hd q
        (restartFourCurrentExternalScalarStateCurve d q a g t) =
      restartFourEmbeddedWeightP d q a +
        t • degreeFourExternalInsertionDirection
          (restartFourEmbeddedWeightP d q a)
          (restartFourSelectedExternalIndex g) := by
  let c₀ := restartFourPhaseCoefficientBase a
  let y₀ := restartFourPhaseIntrinsicBase d q a
  have hphase : restartFourPhaseCoordinateMap d q c₀ = y₀ := by
    simpa [c₀, y₀, restartFourPhaseIntrinsicBase] using
      restartFourPhaseCoordinateMap_base hfactor hcore hdetQ
  have hinv : restartFourCurrentPhaseCoordinateInverse hd q y₀ = c₀ := by
    let e := restartFourPhaseCoordinateJointHomeomorph hd
    have hleft := e.left_inv hsource
    rw [restartFourPhaseCoordinateJointHomeomorph_coe hd] at hleft
    have hsnd := congrArg Prod.snd hleft
    simpa only [e, c₀, y₀, restartFourPhaseCoordinateJointMap,
      restartFourCurrentPhaseCoordinateInverse, hphase] using hsnd
  have hweight : restartFourPhaseCoefficientChartToWeight d q c₀ =
      restartFourWeightP d q a := by
    change restartFourPhaseCoefficientWeight d q a
      (generalMonicPolynomial 4 (restartFourPhaseCoefficientBase a).2) = _
    rw [restartFourPhaseCoefficientBase_polynomial]
    exact (restartFourPhaseCoefficientWeight_P_eq_weightP
      (d := d) (q := q) (a := a) hfactor hcore).2
  have hcoreWeight :
      restartFourCurrentIntrinsicCoreChartToWeight hd q y₀ =
        restartFourWeightP d q a := by
    change restartFourPhaseCoefficientChartToWeight d q
      (restartFourCurrentPhaseCoordinateInverse hd q y₀) = _
    rw [hinv, hweight]
  have hweightExplicit :
      restartFourPhaseCoefficientChartToWeight d q
          (restartFourCurrentPhaseCoordinateInverse hd q
            (a, ![0, restartFourC, (restartFourH d q).coeff 0,
              (restartFourH d q).coeff 1])) =
        restartFourWeightP d q a := by
    simpa [restartFourCurrentIntrinsicCoreChartToWeight, y₀,
      restartFourPhaseIntrinsicBase] using hcoreWeight
  funext i
  fin_cases g <;> fin_cases i <;>
    simp [restartFourCurrentIntrinsicScalarChartToWeight,
      restartFourCurrentIntrinsicChartToWeight,
      restartFourCurrentIntrinsicCoreChartToWeight,
      restartFourCurrentExternalScalarStateCurve,
      restartFourScaledCoreExternalStateCurve,
      restartFourCurrentIntrinsicScalarToRawState,
      restartFourIntrinsicPhaseState, y₀, restartFourPhaseIntrinsicBase,
      hweightExplicit, restartFourEmbeddedWeightP,
      degreeFourExternalInsertionDirection,
      restartFourSelectedExternalIndex] <;> ring

/-! ## The full returned weight curve -/

/-- The unnormalised full eight-node two-block shape along one physical
external insertion. -/
def restartFourExternalReturnedShape
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2)
    (t : ℝ) : RestartFourWeight :=
  let lam := restartFourSelectedSpectrum d q
  let w := restartFourEmbeddedWeightP d q a
  let z := degreeFourExternalInsertionDirection w
    (restartFourSelectedExternalIndex g)
  degreeFourUnnormalizedReturnShape lam (fun j ↦ w j + t * z j)

/-- The unnormalised full eight-node two-block return along one physical
external insertion, divided by the fixed-sheet value `C²`.  Its restriction
to the core is definitionally the curve used in the Uvarov phase-column
calculation. -/
def restartFourExternalUnnormalizedReturnedWeightCurve
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2)
    (t : ℝ) : RestartFourWeight :=
  fun i ↦ restartFourExternalReturnedShape d q a g t i /
    restartFourC ^ 2

/-- Normalize the full returned shape to total mass one. -/
def restartFourExternalNormalizedReturnedWeightCurve
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2)
    (t : ℝ) : RestartFourWeight :=
  let W := restartFourExternalReturnedShape d q a g t
  fun i ↦ W i / ∑ j, W j

/-- Normalizing a full eight-node shape and then normalizing its six-node
core cancels the full normalization. This elementary identity is the exact
output-side bridge between the return and the phase decoder. -/
theorem restartFourIntrinsicNormalizeCoreWeight_normalizedShape
    {W : RestartFourWeight}
    (hfull : (∑ i, W i) ≠ 0)
    (hcore : (∑ i : Fin 6, W (Fin.castAdd 2 i)) ≠ 0) :
    restartFourIntrinsicNormalizeCoreWeight
        (fun i ↦ W i / ∑ j, W j) =
      fun i ↦ W (Fin.castAdd 2 i) /
        ∑ j : Fin 6, W (Fin.castAdd 2 j) := by
  have hsplit : (∑ i, W i) =
      (∑ i : Fin 6, W (Fin.castAdd 2 i)) + W 6 + W 7 := by
    simp [Fin.sum_univ_succ]
    ring
  have htotal :
      (∑ i : Fin 6, W (Fin.castAdd 2 i)) + W 6 + W 7 ≠ 0 := by
    rw [← hsplit]
    exact hfull
  have hremaining :
      1 - W 6 / (∑ i, W i) - W 7 / (∑ i, W i) =
        (∑ i : Fin 6, W (Fin.castAdd 2 i)) / (∑ i, W i) := by
    rw [hsplit]
    field_simp [htotal]
    ring
  funext i
  unfold restartFourIntrinsicNormalizeCoreWeight
  rw [hremaining]
  field_simp [hfull, hcore]

/-- For the external return curve, the phase decoder's core normalization is
exactly the already-certified normalized returned-core curve. -/
theorem restartFourIntrinsicNormalizeCoreWeight_externalReturnedCurve
    {d : RestartFourAlgebraicData} {q a t : ℝ} {g : Fin 2}
    (hfull : (∑ i, restartFourExternalReturnedShape d q a g t i) ≠ 0)
    (hcore : (∑ i : Fin 6,
      restartFourExternalReturnedShape d q a g t (Fin.castAdd 2 i)) ≠ 0) :
    restartFourIntrinsicNormalizeCoreWeight
        (restartFourExternalNormalizedReturnedWeightCurve d q a g t) =
      restartFourExternalNormalizedReturnedCoreCurve d q a g t := by
  have hnormalize := restartFourIntrinsicNormalizeCoreWeight_normalizedShape
    (W := restartFourExternalReturnedShape d q a g t) hfull hcore
  unfold restartFourExternalNormalizedReturnedWeightCurve
  rw [hnormalize]
  funext i
  simp only [restartFourExternalNormalizedReturnedCoreCurve,
    restartFourExternalUnnormalizedReturnedCoreCurve,
    restartFourExternalReturnedShape]
  rw [← Finset.sum_div]
  have hC2 : restartFourC ^ 2 ≠ 0 := by norm_num [restartFourC]
  rw [div_div_div_cancel_right₀ hC2]

/-- The scaled full returned shape is based at the displayed fixed-sheet
weight. -/
theorem restartFourExternalUnnormalizedReturnedWeightCurve_zero_of_regular
    {d : RestartFourAlgebraicData} {q a : ℝ} {g : Fin 2}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q a)).det ≠ 0)
    (hdetRaw : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (degreeFourUnnormalizedNextWeight
        (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a))).det ≠ 0) :
    restartFourExternalUnnormalizedReturnedWeightCurve d q a g 0 =
      restartFourEmbeddedWeightP d q a := by
  have hcoreZero :=
    restartFourExternalUnnormalizedReturnedCoreCurve_zero_of_regular
      (g := g) hfactor hcore hdetP hdetQ hdetRaw
  funext i
  fin_cases i
  · simpa [restartFourExternalUnnormalizedReturnedWeightCurve,
      restartFourExternalReturnedShape,
      restartFourExternalUnnormalizedReturnedCoreCurve] using
        congrFun hcoreZero 0
  · simpa [restartFourExternalUnnormalizedReturnedWeightCurve,
      restartFourExternalReturnedShape,
      restartFourExternalUnnormalizedReturnedCoreCurve] using
        congrFun hcoreZero 1
  · simpa [restartFourExternalUnnormalizedReturnedWeightCurve,
      restartFourExternalReturnedShape,
      restartFourExternalUnnormalizedReturnedCoreCurve] using
        congrFun hcoreZero 2
  · simpa [restartFourExternalUnnormalizedReturnedWeightCurve,
      restartFourExternalReturnedShape,
      restartFourExternalUnnormalizedReturnedCoreCurve] using
        congrFun hcoreZero 3
  · simpa [restartFourExternalUnnormalizedReturnedWeightCurve,
      restartFourExternalReturnedShape,
      restartFourExternalUnnormalizedReturnedCoreCurve] using
        congrFun hcoreZero 4
  · simpa [restartFourExternalUnnormalizedReturnedWeightCurve,
      restartFourExternalReturnedShape,
      restartFourExternalUnnormalizedReturnedCoreCurve] using
        congrFun hcoreZero 5
  · simp [restartFourExternalUnnormalizedReturnedWeightCurve,
      restartFourExternalReturnedShape,
      degreeFourUnnormalizedReturnShape, restartFourEmbeddedWeightP]
  · simp [restartFourExternalUnnormalizedReturnedWeightCurve,
      restartFourExternalReturnedShape,
      degreeFourUnnormalizedReturnShape, restartFourEmbeddedWeightP]

/-- Equivalently, the unscaled full shape at the fixed sheet is `C²` times
the fixed probability weight. -/
theorem restartFourExternalReturnedShape_zero_of_regular
    {d : RestartFourAlgebraicData} {q a : ℝ} {g : Fin 2}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q a)).det ≠ 0)
    (hdetRaw : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (degreeFourUnnormalizedNextWeight
        (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a))).det ≠ 0) :
    restartFourExternalReturnedShape d q a g 0 =
      fun i ↦ restartFourEmbeddedWeightP d q a i * restartFourC ^ 2 := by
  have hscaled :=
    restartFourExternalUnnormalizedReturnedWeightCurve_zero_of_regular
      (g := g) hfactor hcore hdetP hdetQ hdetRaw
  have hC2 : restartFourC ^ 2 ≠ 0 := by norm_num [restartFourC]
  funext i
  have hi := congrFun hscaled i
  change restartFourExternalReturnedShape d q a g 0 i /
      restartFourC ^ 2 = restartFourEmbeddedWeightP d q a i at hi
  exact (div_eq_iff hC2).mp hi

/-- The fixed-sheet full returned shape has total mass `C²`. -/
theorem restartFourExternalReturnedShape_sum_zero_of_regular
    {d : RestartFourAlgebraicData} {q a : ℝ} {g : Fin 2}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q a)).det ≠ 0)
    (hdetRaw : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (degreeFourUnnormalizedNextWeight
        (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a))).det ≠ 0) :
    (∑ i, restartFourExternalReturnedShape d q a g 0 i) =
      restartFourC ^ 2 := by
  rw [restartFourExternalReturnedShape_zero_of_regular
    (g := g) hfactor hcore hdetP hdetQ hdetRaw]
  rw [← Finset.sum_mul]
  have hwSum : (∑ i : Fin 8, restartFourEmbeddedWeightP d q a i) = 1 := by
    calc
      (∑ i : Fin 8, restartFourEmbeddedWeightP d q a i) =
          ∑ i : Fin 6, restartFourWeightP d q a i := by
        simp [restartFourEmbeddedWeightP, Fin.sum_univ_succ]
      _ = 1 := restartFourWeightP_sum_eq_one hcore
  rw [hwSum, one_mul]

/-- The normalized two-block return has the identity matrix in its two
external output coordinates at a zero-external fixed-sheet point. -/
theorem hasDerivAt_restartFourExternalNormalizedReturnedWeightCurve_external
    {d : RestartFourAlgebraicData} {q a : ℝ} {g k : Fin 2}
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q))
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q a)).det ≠ 0)
    (hdetRaw : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (degreeFourUnnormalizedNextWeight
        (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a))).det ≠ 0) :
    HasDerivAt
      (fun t ↦ restartFourExternalNormalizedReturnedWeightCurve
        d q a g t (restartFourSelectedExternalIndex k))
      (if k = g then 1 else 0) 0 := by
  let lam := restartFourSelectedSpectrum d q
  let w := restartFourEmbeddedWeightP d q a
  let z := degreeFourExternalInsertionDirection w
    (restartFourSelectedExternalIndex g)
  let raw := degreeFourUnnormalizedNextWeight lam w
  let zraw := degreeFourUnnormalizedNextWeightVariation lam w z
  let P := canonicalMonicPolynomial 4 lam w
  let p := degreeFourMonicVariation lam w z
  let Q := canonicalMonicPolynomial 4 lam raw
  let qJet := degreeFourMonicVariation lam raw zraw
  let dshape : Fin 8 → ℝ := fun i ↦
    z i * (P.eval (lam i) * Q.eval (lam i)) ^ 2 +
      2 * w i * (P.eval (lam i) * Q.eval (lam i)) *
        (p.eval (lam i) * Q.eval (lam i) +
          P.eval (lam i) * qJet.eval (lam i))
  have hPcanonical : restartFourP = P :=
    restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP
      hfactor hcore hdetP
  have hQcanonical : restartFourQ q = Q :=
    restartFourQ_eq_canonicalMonicPolynomial_unnormalizedNextWeightP
      hfactor hcore hdetP hdetQ hdetRaw
  have hprod :
      P.eval (lam (restartFourSelectedExternalIndex k)) *
          Q.eval (lam (restartFourSelectedExternalIndex k)) =
        -restartFourC := by
    rw [← hPcanonical, ← hQcanonical]
    simpa only [lam, restartFourSelectedSpectrum_externalIndex] using
      restartFour_externalRoot_product_eq_neg_C hplus k
  have hshape : HasDerivAt
      (restartFourExternalReturnedShape d q a g) dshape 0 := by
    change HasDerivAt
      (fun s ↦ degreeFourUnnormalizedReturnShape
        (restartFourSelectedSpectrum d q)
        (fun i ↦ restartFourEmbeddedWeightP d q a i +
          s * degreeFourExternalInsertionDirection
            (restartFourEmbeddedWeightP d q a)
            (restartFourSelectedExternalIndex g) i)) dshape 0
    simpa only [lam, w, z, raw, zraw, P, p, Q, qJet, dshape] using
      (hasDerivAt_degreeFourUnnormalizedReturnShape_affineLine
        (lam := lam) (w := w) (z := z) hdetP hdetRaw)
  have hnumRaw : HasDerivAt
      (fun t ↦ restartFourExternalReturnedShape d q a g t
        (restartFourSelectedExternalIndex k))
      (dshape (restartFourSelectedExternalIndex k)) 0 := by
    have hk := hasFDerivAt_pi'.1 hshape.hasFDerivAt
      (restartFourSelectedExternalIndex k)
    simpa using hk.hasDerivAt
  have hnum : HasDerivAt
      (fun t ↦ restartFourExternalReturnedShape d q a g t
        (restartFourSelectedExternalIndex k))
      ((if k = g then 1 else 0) * restartFourC ^ 2) 0 := by
    apply hnumRaw.congr_deriv
    dsimp only [dshape]
    rw [hprod]
    fin_cases k <;> fin_cases g <;>
      simp [w, z, degreeFourExternalInsertionDirection,
        restartFourSelectedExternalIndex, restartFourEmbeddedWeightP] <;>
      ring
  have hcoord (i : Fin 8) : HasDerivAt
      (fun t ↦ restartFourExternalReturnedShape d q a g t i)
      (dshape i) 0 := by
    have hi := hasFDerivAt_pi'.1 hshape.hasFDerivAt i
    simpa using hi.hasDerivAt
  have hsum : HasDerivAt
      (fun t ↦ ∑ i, restartFourExternalReturnedShape d q a g t i)
      (∑ i, dshape i) 0 := by
    exact HasDerivAt.sum (u := (Finset.univ : Finset (Fin 8)))
      (fun i _ ↦ hcoord i)
  have hsumZero :
      (∑ i, restartFourExternalReturnedShape d q a g 0 i) =
        restartFourC ^ 2 :=
    restartFourExternalReturnedShape_sum_zero_of_regular
      (g := g) hfactor hcore hdetP hdetQ hdetRaw
  have hnumZero :
      restartFourExternalReturnedShape d q a g 0
          (restartFourSelectedExternalIndex k) = 0 := by
    rw [restartFourExternalReturnedShape_zero_of_regular
      (g := g) hfactor hcore hdetP hdetQ hdetRaw]
    simp
  have hdenom :
      (∑ i, restartFourExternalReturnedShape d q a g 0 i) ≠ 0 := by
    rw [hsumZero]
    norm_num [restartFourC]
  have hquot := hnum.div hsum hdenom
  change HasDerivAt
    (fun t ↦ restartFourExternalReturnedShape d q a g t
        (restartFourSelectedExternalIndex k) /
      ∑ i, restartFourExternalReturnedShape d q a g t i)
    (if k = g then 1 else 0) 0
  apply hquot.congr_deriv
  rw [hnumZero, hsumZero]
  split <;> norm_num [restartFourC]

/-- On the two-block regular locus, the selected squared-weight
return is the normalized full returned shape. -/
theorem restartFourSelectedSquaredWeightReturn_externalLine_eq_normalized
    {d : RestartFourAlgebraicData} {q a t : ℝ} {g : Fin 2}
    (hdet : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a +
        t • degreeFourExternalInsertionDirection
          (restartFourEmbeddedWeightP d q a)
          (restartFourSelectedExternalIndex g))).det ≠ 0)
    (hzero : (canonicalMonicPolynomial 4
      (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a +
        t • degreeFourExternalInsertionDirection
          (restartFourEmbeddedWeightP d q a)
          (restartFourSelectedExternalIndex g))).eval 0 ≠ 0)
    (henergy : canonicalMonicEnergy 4
      (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a +
        t • degreeFourExternalInsertionDirection
          (restartFourEmbeddedWeightP d q a)
          (restartFourSelectedExternalIndex g)) ≠ 0)
    (hdetRaw : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (degreeFourUnnormalizedNextWeight (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a +
          t • degreeFourExternalInsertionDirection
            (restartFourEmbeddedWeightP d q a)
            (restartFourSelectedExternalIndex g)))).det ≠ 0)
    (hdetFirst : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a +
          t • degreeFourExternalInsertionDirection
            (restartFourEmbeddedWeightP d q a)
            (restartFourSelectedExternalIndex g)))).det ≠ 0)
    (hzeroFirst : (canonicalMonicPolynomial 4
      (restartFourSelectedSpectrum d q)
      (generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a +
          t • degreeFourExternalInsertionDirection
            (restartFourEmbeddedWeightP d q a)
            (restartFourSelectedExternalIndex g)))).eval 0 ≠ 0) :
    restartFourSelectedSquaredWeightReturn d q
        (restartFourEmbeddedWeightP d q a +
          t • degreeFourExternalInsertionDirection
            (restartFourEmbeddedWeightP d q a)
            (restartFourSelectedExternalIndex g)) =
      restartFourExternalNormalizedReturnedWeightCurve d q a g t := by
  have h :=
    generalSquaredWeightMap_twice_eq_normalized_degreeFourReturnShape
      (lam := restartFourSelectedSpectrum d q)
      (w := restartFourEmbeddedWeightP d q a +
        t • degreeFourExternalInsertionDirection
          (restartFourEmbeddedWeightP d q a)
          (restartFourSelectedExternalIndex g))
      hdet hzero henergy hdetRaw hdetFirst hzeroFirst
  have hline :
      restartFourEmbeddedWeightP d q a +
          t • degreeFourExternalInsertionDirection
            (restartFourEmbeddedWeightP d q a)
            (restartFourSelectedExternalIndex g) =
        fun j ↦ restartFourEmbeddedWeightP d q a j +
          t * degreeFourExternalInsertionDirection
            (restartFourEmbeddedWeightP d q a)
            (restartFourSelectedExternalIndex g) j := by
    funext j
    simp [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  unfold restartFourSelectedSquaredWeightReturn
  rw [h]
  rw [hline]
  rfl

/-- Eventual output-side transport of the actual scalar-chart return to the
explicit normalized full returned shape. The six hypotheses are exactly the
regularity conditions used by the two-block normalization identity. -/
theorem eventually_restartFourCurrentCertifiedIntrinsicScalarReturn_external
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q a : ℝ} {g : Fin 2}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetCoreQ : (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourWeightQ d q a)).det ≠ 0)
    (hsource : (q, restartFourPhaseCoefficientBase a) ∈
      (restartFourPhaseCoordinateJointHomeomorph hd).source)
    (hdet : ∀ᶠ t in nhds (0 : ℝ),
      (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a +
          t • degreeFourExternalInsertionDirection
            (restartFourEmbeddedWeightP d q a)
            (restartFourSelectedExternalIndex g))).det ≠ 0)
    (hzero : ∀ᶠ t in nhds (0 : ℝ),
      (canonicalMonicPolynomial 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a +
          t • degreeFourExternalInsertionDirection
            (restartFourEmbeddedWeightP d q a)
            (restartFourSelectedExternalIndex g))).eval 0 ≠ 0)
    (henergy : ∀ᶠ t in nhds (0 : ℝ),
      canonicalMonicEnergy 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a +
          t • degreeFourExternalInsertionDirection
            (restartFourEmbeddedWeightP d q a)
            (restartFourSelectedExternalIndex g)) ≠ 0)
    (hdetRaw : ∀ᶠ t in nhds (0 : ℝ),
      (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
        (degreeFourUnnormalizedNextWeight (restartFourSelectedSpectrum d q)
          (restartFourEmbeddedWeightP d q a +
            t • degreeFourExternalInsertionDirection
              (restartFourEmbeddedWeightP d q a)
              (restartFourSelectedExternalIndex g)))).det ≠ 0)
    (hdetFirst : ∀ᶠ t in nhds (0 : ℝ),
      (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
        (generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q)
          (restartFourEmbeddedWeightP d q a +
            t • degreeFourExternalInsertionDirection
              (restartFourEmbeddedWeightP d q a)
              (restartFourSelectedExternalIndex g)))).det ≠ 0)
    (hzeroFirst : ∀ᶠ t in nhds (0 : ℝ),
      (canonicalMonicPolynomial 4 (restartFourSelectedSpectrum d q)
        (generalSquaredWeightMap 4 (restartFourSelectedSpectrum d q)
          (restartFourEmbeddedWeightP d q a +
            t • degreeFourExternalInsertionDirection
              (restartFourEmbeddedWeightP d q a)
              (restartFourSelectedExternalIndex g)))).eval 0 ≠ 0) :
    (fun t ↦ restartFourCurrentCertifiedIntrinsicScalarReturn
      d hd q (restartFourCurrentExternalScalarStateCurve d q a g t)) =ᶠ[
        nhds 0]
      fun t ↦ restartFourCurrentIntrinsicScalarWeightToChart d q
        (restartFourExternalNormalizedReturnedWeightCurve d q a g t) := by
  filter_upwards [hdet, hzero, henergy, hdetRaw, hdetFirst, hzeroFirst]
    with t ht hz he hr hf hzf
  unfold restartFourCurrentCertifiedIntrinsicScalarReturn
  unfold restartFourExactChartReturn
  rw [restartFourCurrentExternalScalarStateCurve_toWeight
    hd hfactor hcore hdetCoreQ hsource]
  rw [restartFourSelectedSquaredWeightReturn_externalLine_eq_normalized
    ht hz he hr hf hzf]

end

end ProofProject
