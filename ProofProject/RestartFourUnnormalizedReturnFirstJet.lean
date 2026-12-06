module

public import ProofProject.RestartFourScaledCoreAffineChart
public import ProofProject.GeneralMonicScaling

@[expose] public section


/-!
# The unnormalised restart-four return first jet

The two probability normalisations in a canonical squared-weight return are
common scalars.  For factor-coordinate first derivatives it is therefore
cleaner to differentiate the unnormalised two-block shape first.  This file
does that once in arbitrary finite dimension and then specializes the result
to the certified external insertion.  The only extra term is the radial
`-w` contribution from removing the inserted mass from the core.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι]

/-- The unnormalised shape after two degree-four squared-weight blocks. -/
def degreeFourUnnormalizedReturnShape
    (lam w : ι → ℝ) : ι → ℝ :=
  let P := canonicalMonicPolynomial 4 lam w
  let raw := degreeFourUnnormalizedNextWeight lam w
  let Q := canonicalMonicPolynomial 4 lam raw
  fun i ↦ w i * (P.eval (lam i) * Q.eval (lam i)) ^ 2

/-- On the regular locus, the two probability normalizations in the two-block update collapse to one final normalization of the unnormalised
return shape. -/
theorem generalSquaredWeightMap_twice_eq_normalized_degreeFourReturnShape
    {lam w : ι → ℝ}
    (hdet : (finiteMomentGram 4 lam w).det ≠ 0)
    (hzero : (canonicalMonicPolynomial 4 lam w).eval 0 ≠ 0)
    (henergy : canonicalMonicEnergy 4 lam w ≠ 0)
    (hdetRaw : (finiteMomentGram 4 lam
      (degreeFourUnnormalizedNextWeight lam w)).det ≠ 0)
    (hdetFirst : (finiteMomentGram 4 lam
      (generalSquaredWeightMap 4 lam w)).det ≠ 0)
    (hzeroFirst : (canonicalMonicPolynomial 4 lam
      (generalSquaredWeightMap 4 lam w)).eval 0 ≠ 0) :
    generalSquaredWeightMap 4 lam
        (generalSquaredWeightMap 4 lam w) =
      fun i ↦ degreeFourUnnormalizedReturnShape lam w i /
        ∑ j, degreeFourUnnormalizedReturnShape lam w j := by
  let raw := degreeFourUnnormalizedNextWeight lam w
  let E := canonicalMonicEnergy 4 lam w
  let first := generalMonicSquaredWeightMap 4 lam w
  have hfirstLiteral :
      generalSquaredWeightMap 4 lam w = first :=
    generalSquaredWeightMap_eq_generalMonicSquaredWeightMap
      4 lam w hzero
  have hfirstScale : first = fun i ↦ E⁻¹ * raw i := by
    funext i
    simp only [first, E, raw, generalMonicSquaredWeightMap,
      degreeFourUnnormalizedNextWeight]
    field_simp [henergy]
  have hdetScaled :
      (finiteMomentGram 4 lam (fun i ↦ E⁻¹ * raw i)).det ≠ 0 := by
    simpa only [← hfirstScale, ← hfirstLiteral] using hdetFirst
  calc
    generalSquaredWeightMap 4 lam
        (generalSquaredWeightMap 4 lam w) =
        generalMonicSquaredWeightMap 4 lam
          (generalSquaredWeightMap 4 lam w) :=
      generalSquaredWeightMap_eq_generalMonicSquaredWeightMap
        4 lam (generalSquaredWeightMap 4 lam w) hzeroFirst
    _ = generalMonicSquaredWeightMap 4 lam
          (fun i ↦ E⁻¹ * raw i) := by rw [hfirstLiteral, hfirstScale]
    _ = generalMonicSquaredWeightMap 4 lam raw :=
      generalMonicSquaredWeightMap_commonScale
        (inv_ne_zero henergy) hdetRaw hdetScaled
    _ = fun i ↦ degreeFourUnnormalizedReturnShape lam w i /
          ∑ j, degreeFourUnnormalizedReturnShape lam w j := by
      funext i
      have hnum (j : ι) :
          raw j *
              (canonicalMonicPolynomial 4 lam raw).eval (lam j) ^ 2 =
            degreeFourUnnormalizedReturnShape lam w j := by
        simp only [raw, degreeFourUnnormalizedNextWeight,
          degreeFourUnnormalizedReturnShape]
        ring
      simp only [generalMonicSquaredWeightMap, canonicalMonicEnergy]
      rw [hnum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      exact hnum j

/-- Product-rule derivative of the first unnormalised degree-four block. -/
theorem hasDerivAt_degreeFourUnnormalizedNextWeight_affineLine
    {lam w z : ι → ℝ}
    (hdet : (finiteMomentGram 4 lam w).det ≠ 0) :
    HasDerivAt
      (fun s ↦ degreeFourUnnormalizedNextWeight lam
        (fun i ↦ w i + s * z i))
      (degreeFourUnnormalizedNextWeightVariation lam w z) 0 := by
  apply hasDerivAt_pi.2
  intro i
  have hcoord : HasDerivAt (fun s : ℝ ↦ w i + s * z i) (z i) 0 := by
    simpa using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)).const_add (w i)
  let line : ℝ → ι → ℝ := fun s i ↦ w i + s * z i
  have hline : HasDerivAt line z 0 := by
    apply hasDerivAt_pi.2
    intro j
    simpa [line] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z j)).const_add (w j)
  have hpolyDiff : DifferentiableAt ℝ
      (fun v : ι → ℝ ↦
        (canonicalMonicPolynomial 4 lam v).eval (lam i)) w :=
    (analyticAt_canonicalMonicPolynomial_eval 4 lam hdet
      (lam i)).differentiableAt
  have hpoly : HasDerivAt
      (fun s ↦ (canonicalMonicPolynomial 4 lam (line s)).eval (lam i))
      ((degreeFourMonicVariation lam w z).eval (lam i)) 0 := by
    have hcomp := hpolyDiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline (by simp [line])
    rw [fderiv_canonicalMonicQuartic_eval_apply lam hdet (lam i)] at hcomp
    exact hcomp
  have hprod := hcoord.mul (hpoly.pow 2)
  have heq :
      (fun s ↦ degreeFourUnnormalizedNextWeight lam
        (fun j ↦ w j + s * z j) i) =
      (fun s ↦ (w i + s * z i) *
        (canonicalMonicPolynomial 4 lam (line s)).eval (lam i) ^ 2) := by
    rfl
  apply (hprod.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ congrFun heq s)).congr_deriv
  simp [degreeFourUnnormalizedNextWeightVariation, line]
  ring

/-- Product-rule derivative of the unnormalised two-block degree-four
return. -/
theorem hasDerivAt_degreeFourUnnormalizedReturnShape_affineLine
    {lam w z : ι → ℝ}
    (hdet : (finiteMomentGram 4 lam w).det ≠ 0)
    (hdetRaw : (finiteMomentGram 4 lam
      (degreeFourUnnormalizedNextWeight lam w)).det ≠ 0) :
    let P := canonicalMonicPolynomial 4 lam w
    let p := degreeFourMonicVariation lam w z
    let raw := degreeFourUnnormalizedNextWeight lam w
    let zraw := degreeFourUnnormalizedNextWeightVariation lam w z
    let Q := canonicalMonicPolynomial 4 lam raw
    let q := degreeFourMonicVariation lam raw zraw
    HasDerivAt
      (fun s ↦ degreeFourUnnormalizedReturnShape lam
        (fun i ↦ w i + s * z i))
      (fun i ↦ z i * (P.eval (lam i) * Q.eval (lam i)) ^ 2 +
        2 * w i * (P.eval (lam i) * Q.eval (lam i)) *
          (p.eval (lam i) * Q.eval (lam i) +
            P.eval (lam i) * q.eval (lam i))) 0 := by
  dsimp only
  let rawCurve : ℝ → ι → ℝ := fun s ↦
    degreeFourUnnormalizedNextWeight lam (fun i ↦ w i + s * z i)
  let raw := degreeFourUnnormalizedNextWeight lam w
  let zraw := degreeFourUnnormalizedNextWeightVariation lam w z
  have hraw : HasDerivAt rawCurve zraw 0 := by
    simpa [rawCurve, zraw] using
      hasDerivAt_degreeFourUnnormalizedNextWeight_affineLine
        (lam := lam) (w := w) (z := z) hdet
  apply hasDerivAt_pi.2
  intro i
  let P := canonicalMonicPolynomial 4 lam w
  let p := degreeFourMonicVariation lam w z
  let Q := canonicalMonicPolynomial 4 lam raw
  let q := degreeFourMonicVariation lam raw zraw
  have hcoord : HasDerivAt (fun s : ℝ ↦ w i + s * z i) (z i) 0 := by
    simpa using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)).const_add (w i)
  let line : ℝ → ι → ℝ := fun s i ↦ w i + s * z i
  have hline : HasDerivAt line z 0 := by
    apply hasDerivAt_pi.2
    intro j
    simpa [line] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z j)).const_add (w j)
  have hPdiff : DifferentiableAt ℝ
      (fun v : ι → ℝ ↦
        (canonicalMonicPolynomial 4 lam v).eval (lam i)) w :=
    (analyticAt_canonicalMonicPolynomial_eval 4 lam hdet
      (lam i)).differentiableAt
  have hP : HasDerivAt
      (fun s ↦ (canonicalMonicPolynomial 4 lam (line s)).eval (lam i))
      (p.eval (lam i)) 0 := by
    have hcomp := hPdiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline (by simp [line])
    rw [fderiv_canonicalMonicQuartic_eval_apply lam hdet (lam i)] at hcomp
    dsimp only [p]
    change HasDerivAt
      ((fun v : ι → ℝ ↦
        (canonicalMonicPolynomial 4 lam v).eval (lam i)) ∘ line) _ 0
    exact hcomp
  have hQdiff : DifferentiableAt ℝ
      (fun v : ι → ℝ ↦
        (canonicalMonicPolynomial 4 lam v).eval (lam i)) raw :=
    (analyticAt_canonicalMonicPolynomial_eval 4 lam hdetRaw
      (lam i)).differentiableAt
  have hQ : HasDerivAt
      (fun s ↦ (canonicalMonicPolynomial 4 lam (rawCurve s)).eval (lam i))
      (q.eval (lam i)) 0 := by
    have hcomp := hQdiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hraw (by simp [rawCurve, raw])
    rw [fderiv_canonicalMonicQuartic_eval_apply lam hdetRaw (lam i)] at hcomp
    dsimp only [q]
    change HasDerivAt
      ((fun v : ι → ℝ ↦
        (canonicalMonicPolynomial 4 lam v).eval (lam i)) ∘ rawCurve) _ 0
    exact hcomp
  have hshape := hcoord.mul ((hP.mul hQ).pow 2)
  have heq :
      (fun s ↦ degreeFourUnnormalizedReturnShape lam
        (fun j ↦ w j + s * z j) i) =
      (fun s ↦ (w i + s * z i) *
        ((canonicalMonicPolynomial 4 lam (line s)).eval (lam i) *
          (canonicalMonicPolynomial 4 lam (rawCurve s)).eval (lam i)) ^ 2) := by
    rfl
  apply (hshape.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ congrFun heq s)).congr_deriv
  simp [rawCurve, raw, zraw, line, P, p, Q, q]
  ring

/-! ## Radial invariance and finite normalization -/

/-- The derivative of the four lower monic coefficients vanishes in the
common radial direction. -/
theorem fderiv_generalMonicCoefficients_four_radial_eq_zero
    {lam w : ι → ℝ}
    (hdet : (finiteMomentGram 4 lam w).det ≠ 0) :
    (fderiv ℝ (fun v : ι → ℝ ↦ generalMonicCoefficients 4 lam v) w) w = 0 := by
  let c : Fin 4 → ℝ :=
    (fderiv ℝ (fun v : ι → ℝ ↦ generalMonicCoefficients 4 lam v) w) w
  have hmoment (j : Fin 4) :
      ∑ i, w i * (degreeFourMonicVariation lam w w).eval (lam i) *
          lam i ^ (j : ℕ) = 0 := by
    have hv := degreeFourMonicVariation_orthogonality
      (lam := lam) (w := w) (z := w) hdet j
    have horth := generalMonicCoefficients_orthogonal 4 lam w hdet j
    have horth' :
        ∑ i, w i * (canonicalMonicPolynomial 4 lam w).eval (lam i) *
            lam i ^ (j : ℕ) = 0 := by
      simpa only [canonicalMonicPolynomial_eval] using horth
    rw [horth'] at hv
    simpa using hv
  have hmul : (finiteMomentGram 4 lam w).mulVec c = 0 := by
    funext j
    rw [finiteMomentGram_mulVec]
    change (∑ i, w i * lowerPolynomialEval c (lam i) *
      lam i ^ (j : ℕ)) = 0
    simpa only [c, ← degreeFourMonicVariation_eval] using hmoment j
  exact Matrix.eq_zero_of_mulVec_eq_zero hdet hmul

/-- A common infinitesimal rescaling does not change the canonical monic
quartic. -/
theorem degreeFourMonicVariation_radial_eq_zero
    {lam w : ι → ℝ}
    (hdet : (finiteMomentGram 4 lam w).det ≠ 0) :
    degreeFourMonicVariation lam w w = 0 := by
  unfold degreeFourMonicVariation
  rw [fderiv_generalMonicCoefficients_four_radial_eq_zero hdet]
  simp

/-- Removing any radial multiple from a direction leaves its monic-quartic
variation unchanged. -/
theorem degreeFourMonicVariation_sub_smul_radial
    {lam w z : ι → ℝ} (c : ℝ)
    (hdet : (finiteMomentGram 4 lam w).det ≠ 0) :
    degreeFourMonicVariation lam w (z - c • w) =
      degreeFourMonicVariation lam w z := by
  let L := fderiv ℝ
    (fun v : ι → ℝ ↦ generalMonicCoefficients 4 lam v) w
  have hradial : L w = 0 :=
    fderiv_generalMonicCoefficients_four_radial_eq_zero hdet
  have hcoeff : L (z - c • w) = L z := by
    rw [map_sub, map_smul, hradial]
    simp
  unfold degreeFourMonicVariation
  rw [hcoeff]

/-- Differentiating normalization to total mass one removes exactly the
radial component determined by the derivative of the total mass. -/
theorem HasDerivAt.normalizeFiniteWeight
    {J : Type*} [Fintype J]
    {W : ℝ → J → ℝ} {w y : J → ℝ}
    (hW : HasDerivAt W y 0) (hWzero : W 0 = w)
    (hwsum : ∑ i, w i = 1) :
    HasDerivAt
      (fun t i ↦ W t i / ∑ j, W t j)
      (fun i ↦ y i - w i * ∑ j, y j) 0 := by
  have hcoord (i : J) : HasDerivAt (fun t ↦ W t i) (y i) 0 := by
    have hi := hasFDerivAt_pi'.1 hW.hasFDerivAt i
    simpa using hi.hasDerivAt
  have hsum : HasDerivAt (fun t ↦ ∑ j, W t j) (∑ j, y j) 0 := by
    have h := HasDerivAt.sum (u := (Finset.univ : Finset J))
      (fun j _ ↦ hcoord j)
    convert h using 1 <;> try rfl
    funext t
    simp
  have hsumzero : (∑ j, W 0 j) = 1 := by rw [hWzero, hwsum]
  apply hasDerivAt_pi.2
  intro i
  have hquot := (hcoord i).div hsum (by simpa [hsumzero])
  convert hquot using 1 <;> try rfl
  rw [hWzero, hwsum]
  ring

/-! ## The certified external column before probability normalization -/

/-- Restrict the unnormalised two-block return to the six-node core and
divide by its fixed-sheet value `C²`. -/
def restartFourExternalUnnormalizedReturnedCoreCurve
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2)
    (t : ℝ) : Fin 6 → ℝ :=
  let lam := restartFourSelectedSpectrum d q
  let w := restartFourEmbeddedWeightP d q a
  let z := degreeFourExternalInsertionDirection w
    (restartFourSelectedExternalIndex g)
  fun i ↦ degreeFourUnnormalizedReturnShape lam
    (fun j ↦ w j + t * z j) (Fin.castAdd 2 i) / restartFourC ^ 2

/-- The external-mass curve has the certified returned-core
direction, with only the radial `-w` term left by the unnormalised shape.
This is the exact bridge used before the core-mass normalization cancels that
radial term. -/
theorem hasDerivAt_restartFourExternalUnnormalizedReturnedCoreCurve
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    let lam := restartFourSelectedSpectrum d q
    let w := restartFourEmbeddedWeightP d q (d.alpha q)
    let z := degreeFourExternalInsertionDirection w
      (restartFourSelectedExternalIndex g)
    HasDerivAt
      (restartFourExternalUnnormalizedReturnedCoreCurve
        d q (d.alpha q) g)
      (fun i ↦ degreeFourExternalReturnedCoreDirection
          lam w z restartFourC (Fin.castAdd 2 i) -
        w (Fin.castAdd 2 i)) 0 := by
  dsimp only
  let lam := restartFourSelectedSpectrum d q
  let w := restartFourEmbeddedWeightP d q (d.alpha q)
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
  rcases (hd.2.2.2.2.2.1 q hq) with
    ⟨hminus, hplus, hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    (hminus.1.comp hcoreIndex).injective
  have hdetP : (finiteMomentGram 4 lam w).det ≠ 0 := by
    simpa only [lam, w] using
      restartFourEmbeddedWeightP_momentGram_det_ne_zero_of_certificate hd hq
  have hdetQ : (finiteMomentGram 4 lam
      (restartFourEmbeddedWeightQ d q (d.alpha q))).det ≠ 0 :=
    restartFourEmbeddedWeightQ_momentGram_det_ne_zero_of_certificate hd hq
  have hdetRaw : (finiteMomentGram 4 lam raw).det ≠ 0 := by
    simpa only [lam, w, raw] using
      restartFourUnnormalizedNextWeightP_momentGram_det_ne_zero_of_certificate
        hd hq
  have hPcanonical : restartFourP = P := by
    exact restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP
      hfactor hcore hdetP
  have hQcanonical : restartFourQ q = Q := by
    exact restartFourQ_eq_canonicalMonicPolynomial_unnormalizedNextWeightP
      hfactor hcore hdetP hdetQ hdetRaw
  have hlamCore (i : Fin 6) :
      lam (Fin.castAdd 2 i) = restartFourCoreRoot d q i := by
    fin_cases i <;> rfl
  have hprod (i : Fin 6) :
      P.eval (lam (Fin.castAdd 2 i)) *
          Q.eval (lam (Fin.castAdd 2 i)) = restartFourC := by
    rw [← hPcanonical, ← hQcanonical]
    rw [hlamCore i]
    exact restartFour_coreRoot_product_eq_C hfactor i
  have hz (i : Fin 6) :
      z (Fin.castAdd 2 i) = -w (Fin.castAdd 2 i) := by
    fin_cases g <;> fin_cases i <;>
      simp [z, degreeFourExternalInsertionDirection,
        restartFourSelectedExternalIndex]
  have hshape : HasDerivAt
      (fun s ↦ degreeFourUnnormalizedReturnShape lam
        (fun i ↦ w i + s * z i)) dshape 0 := by
    simpa only [P, p, raw, zraw, Q, qJet, dshape] using
      (hasDerivAt_degreeFourUnnormalizedReturnShape_affineLine
        (lam := lam) (w := w) (z := z) hdetP hdetRaw)
  apply hasDerivAt_pi.2
  intro i
  have hi := hasFDerivAt_pi'.1 hshape.hasFDerivAt
    (Fin.castAdd 2 i)
  have hi' : HasDerivAt
      (fun s ↦ degreeFourUnnormalizedReturnShape lam
        (fun j ↦ w j + s * z j) (Fin.castAdd 2 i))
      (dshape (Fin.castAdd 2 i)) 0 := by
    simpa using hi.hasDerivAt
  have hiDiv := hi'.div_const (restartFourC ^ 2)
  have hiDiv' : HasDerivAt
      (fun s ↦ restartFourExternalUnnormalizedReturnedCoreCurve
        d q (d.alpha q) g s i)
      (dshape (Fin.castAdd 2 i) / restartFourC ^ 2) 0 := by
    simpa [restartFourExternalUnnormalizedReturnedCoreCurve,
      lam, w, z] using hiDiv
  apply hiDiv'.congr_deriv
  change dshape (Fin.castAdd 2 i) / restartFourC ^ 2 =
    degreeFourExternalReturnedCoreDirection
        lam w z restartFourC (Fin.castAdd 2 i) -
      w (Fin.castAdd 2 i)
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  dsimp only [dshape, degreeFourExternalReturnedCoreDirection,
    P, p, Q, qJet, raw, zraw]
  rw [hz i, hprod i]
  field_simp [hC]
  ring

/-! ## Normalizing the returned core mass -/

/-- The unnormalised returned-core curve is based at the certified core
weight.  The division by `restartFourC ^ 2` removes its common fixed-sheet
scale. -/
theorem restartFourExternalUnnormalizedReturnedCoreCurve_zero
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    restartFourExternalUnnormalizedReturnedCoreCurve
        d q (d.alpha q) g 0 =
      fun i ↦ restartFourEmbeddedWeightP d q (d.alpha q)
        (Fin.castAdd 2 i) := by
  let lam := restartFourSelectedSpectrum d q
  let w := restartFourEmbeddedWeightP d q (d.alpha q)
  let raw := degreeFourUnnormalizedNextWeight lam w
  let P := canonicalMonicPolynomial 4 lam w
  let Q := canonicalMonicPolynomial 4 lam raw
  rcases (hd.2.2.2.2.2.1 q hq) with
    ⟨hminus, _hplus, hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _hdenom, _hweights, _hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hcoreIndex : StrictMono restartFourCoreIndex := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i <;> decide
  have hcore : Function.Injective (restartFourCoreRoot d q) :=
    (hminus.1.comp hcoreIndex).injective
  have hdetP : (finiteMomentGram 4 lam w).det ≠ 0 := by
    simpa only [lam, w] using
      restartFourEmbeddedWeightP_momentGram_det_ne_zero_of_certificate hd hq
  have hdetQ : (finiteMomentGram 4 lam
      (restartFourEmbeddedWeightQ d q (d.alpha q))).det ≠ 0 :=
    restartFourEmbeddedWeightQ_momentGram_det_ne_zero_of_certificate hd hq
  have hdetRaw : (finiteMomentGram 4 lam raw).det ≠ 0 := by
    simpa only [lam, w, raw] using
      restartFourUnnormalizedNextWeightP_momentGram_det_ne_zero_of_certificate
        hd hq
  have hPcanonical : restartFourP = P :=
    restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP
      hfactor hcore hdetP
  have hQcanonical : restartFourQ q = Q :=
    restartFourQ_eq_canonicalMonicPolynomial_unnormalizedNextWeightP
      hfactor hcore hdetP hdetQ hdetRaw
  funext i
  have hlamCore : lam (Fin.castAdd 2 i) = restartFourCoreRoot d q i := by
    fin_cases i <;> rfl
  have hprod :
      P.eval (lam (Fin.castAdd 2 i)) *
          Q.eval (lam (Fin.castAdd 2 i)) = restartFourC := by
    rw [← hPcanonical, ← hQcanonical, hlamCore]
    exact restartFour_coreRoot_product_eq_C hfactor i
  have hC : restartFourC ≠ 0 := by norm_num [restartFourC]
  simp only [restartFourExternalUnnormalizedReturnedCoreCurve,
    degreeFourUnnormalizedReturnShape, zero_mul, add_zero]
  change w (Fin.castAdd 2 i) *
      (P.eval (lam (Fin.castAdd 2 i)) *
        Q.eval (lam (Fin.castAdd 2 i))) ^ 2 / restartFourC ^ 2 =
    w (Fin.castAdd 2 i)
  rw [hprod]
  field_simp [hC]

/-- Normalize the six returned core weights back to total mass one. -/
def restartFourExternalNormalizedReturnedCoreCurve
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2)
    (t : ℝ) : Fin 6 → ℝ :=
  let W := restartFourExternalUnnormalizedReturnedCoreCurve d q a g t
  fun i ↦ W i / ∑ j, W j

/-- After core-mass normalization, the radial `-w` term cancels. Thus the
external insertion induces precisely the returned Uvarov direction,
modulo its unique mass-preserving radial correction. -/
theorem hasDerivAt_restartFourExternalNormalizedReturnedCoreCurve
    {d : RestartFourAlgebraicData}
    (hd : IsRestartFourAlgebraicHopfCertificate d)
    {q : ℝ} (hq : q ∈ restartFourQInterval) (g : Fin 2) :
    let lam := restartFourSelectedSpectrum d q
    let w := restartFourEmbeddedWeightP d q (d.alpha q)
    let z := degreeFourExternalInsertionDirection w
      (restartFourSelectedExternalIndex g)
    let returned := degreeFourExternalReturnedCoreDirection
      lam w z restartFourC
    HasDerivAt
      (restartFourExternalNormalizedReturnedCoreCurve
        d q (d.alpha q) g)
      (fun i ↦ returned (Fin.castAdd 2 i) -
        (∑ j : Fin 6, returned (Fin.castAdd 2 j)) *
          w (Fin.castAdd 2 i)) 0 := by
  dsimp only
  let lam := restartFourSelectedSpectrum d q
  let w := restartFourEmbeddedWeightP d q (d.alpha q)
  let z := degreeFourExternalInsertionDirection w
    (restartFourSelectedExternalIndex g)
  let returned := degreeFourExternalReturnedCoreDirection
    lam w z restartFourC
  let wcore : Fin 6 → ℝ := fun i ↦ w (Fin.castAdd 2 i)
  let y : Fin 6 → ℝ := fun i ↦ returned (Fin.castAdd 2 i) - wcore i
  have hW : HasDerivAt
      (restartFourExternalUnnormalizedReturnedCoreCurve
        d q (d.alpha q) g) y 0 := by
    simpa only [lam, w, z, returned, wcore, y] using
      hasDerivAt_restartFourExternalUnnormalizedReturnedCoreCurve hd hq g
  have hWzero :
      restartFourExternalUnnormalizedReturnedCoreCurve
          d q (d.alpha q) g 0 = wcore := by
    simpa only [w, wcore] using
      restartFourExternalUnnormalizedReturnedCoreCurve_zero hd hq g
  rcases (hd.2.2.2.2.2.1 q hq) with
    ⟨_hminus, _hplus, _hfactor, _halphaMem, _hcritical,
      _hcriticalUnique, _hdenom, _hweights, hsumP, _hsumQ,
      _hampZero, _hampOne, _hexternal, _hdiscriminant, _hcharpoly,
      _hderivLower, _hderivUpper⟩
  have hwsum : ∑ i : Fin 6, wcore i = 1 := by
    calc
      (∑ i : Fin 6, wcore i) =
          ∑ i : Fin 6, restartFourWeightP d q (d.alpha q) i := by
        apply Finset.sum_congr rfl
        intro i _
        fin_cases i <;> rfl
      _ = 1 := hsumP
  have hnormalized := HasDerivAt.normalizeFiniteWeight hW hWzero hwsum
  change HasDerivAt
    (restartFourExternalNormalizedReturnedCoreCurve
      d q (d.alpha q) g)
    (fun i ↦ returned (Fin.castAdd 2 i) -
      (∑ j : Fin 6, returned (Fin.castAdd 2 j)) * w (Fin.castAdd 2 i)) 0
  apply hnormalized.congr_deriv
  funext i
  dsimp only [y, wcore]
  have hsumSub :
      (∑ j : Fin 6,
        (returned (Fin.castAdd 2 j) - w (Fin.castAdd 2 j))) =
      (∑ j : Fin 6, returned (Fin.castAdd 2 j)) - 1 := by
    rw [Finset.sum_sub_distrib]
    simpa only [wcore] using congrArg
      (fun c : ℝ ↦ (∑ j : Fin 6, returned (Fin.castAdd 2 j)) - c)
      hwsum
  rw [hsumSub]
  ring

end

end ProofProject
