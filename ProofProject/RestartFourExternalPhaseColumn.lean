module

public import ProofProject.RestartFourPhaseFullDifferential
public import ProofProject.RestartFourUnnormalizedReturnFirstJet
public import ProofProject.RestartFourIntrinsicFixedSheetGeneral
public import ProofProject.RestartFourIntrinsicFixedSheetBaseRegular

@[expose] public section


/-!
# The external column in the current restart-four phase chart

The selected eight-node Uvarov jets have zero external entries after the
two-block radial input term is removed. This file transports those jets
through the six-node core normalization and the coefficient/factor
chart.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 5000000

/-- Inserting zero external masses does not change the four canonical lower
coefficients. -/
theorem restartFour_generalMonicCoefficients_embedCoreWeight
    (d : RestartFourAlgebraicData) (q : ℝ) (w : Fin 6 → ℝ) :
    generalMonicCoefficients 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbedCoreWeight w) =
      generalMonicCoefficients 4 (restartFourCoreRoot d q) w := by
  unfold generalMonicCoefficients
  rw [restartFour_finiteMomentGram_embedCoreWeight,
    restartFour_generalMonicMomentTail_embedCoreWeight]

/-- Consequently, a six-node coefficient jet is identical to the selected
eight-node jet of its zero-external embedding. -/
theorem restartFour_degreeFourMonicVariation_embedCoreWeight
    (d : RestartFourAlgebraicData) (q : ℝ)
    {w z : Fin 6 → ℝ}
    (hdet : (finiteMomentGram 4 (restartFourCoreRoot d q) w).det ≠ 0) :
    degreeFourMonicVariation (restartFourCoreRoot d q) w z =
      degreeFourMonicVariation (restartFourSelectedSpectrum d q)
        (restartFourEmbedCoreWeight w) (restartFourEmbedCoreWeight z) := by
  let coreCoeff : (Fin 6 → ℝ) → (Fin 4 → ℝ) :=
    fun v ↦ generalMonicCoefficients 4 (restartFourCoreRoot d q) v
  let selectedCoeff : (Fin 8 → ℝ) → (Fin 4 → ℝ) :=
    fun v ↦ generalMonicCoefficients 4 (restartFourSelectedSpectrum d q) v
  let line : ℝ → Fin 6 → ℝ := fun s ↦ w + s • z
  have hline : HasDerivAt line z 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const z).const_add w
  have hembedLine : HasDerivAt
      (fun s ↦ restartFourEmbedCoreWeight (line s))
      (restartFourEmbedCoreWeight z) 0 := by
    rw [show (fun s ↦ restartFourEmbedCoreWeight (line s)) =
        fun s ↦ restartFourEmbedCoreWeight w +
          s • restartFourEmbedCoreWeight z by
      funext s i
      fin_cases i <;> simp [restartFourEmbedCoreWeight, line]]
    simpa using ((hasDerivAt_id (x := (0 : ℝ))).smul_const
      (restartFourEmbedCoreWeight z)).const_add
        (restartFourEmbedCoreWeight w)
  have hdetSelected :
      (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
        (restartFourEmbedCoreWeight w)).det ≠ 0 := by
    rwa [restartFour_finiteMomentGram_embedCoreWeight]
  have hcore : HasDerivAt (fun s ↦ coreCoeff (line s))
      ((fderiv ℝ coreCoeff w) z) 0 := by
    exact (analyticAt_generalMonicCoefficients 4
      (restartFourCoreRoot d q) hdet).differentiableAt.hasFDerivAt
        |>.comp_hasDerivAt_of_eq 0 hline (by simp [line])
  have hselected : HasDerivAt
      (fun s ↦ selectedCoeff (restartFourEmbedCoreWeight (line s)))
      ((fderiv ℝ selectedCoeff (restartFourEmbedCoreWeight w))
        (restartFourEmbedCoreWeight z)) 0 := by
    exact (analyticAt_generalMonicCoefficients 4
      (restartFourSelectedSpectrum d q) hdetSelected).differentiableAt.hasFDerivAt
        |>.comp_hasDerivAt_of_eq 0 hembedLine (by simp [line])
  have hfun :
      (fun s ↦ selectedCoeff (restartFourEmbedCoreWeight (line s))) =
        fun s ↦ coreCoeff (line s) := by
    funext s
    exact restartFour_generalMonicCoefficients_embedCoreWeight
      d q (line s)
  rw [hfun] at hselected
  have hderiv := hselected.unique hcore
  unfold degreeFourMonicVariation
  simpa only [coreCoeff, selectedCoeff] using congrArg
    (fun c : Fin 4 → ℝ ↦ ∑ j : Fin 4, C (c j) * X ^ (j : ℕ))
    hderiv.symm

/-- The ordinary unnormalized squared-weight successor commutes with the
zero-external embedding of the six-node core. -/
theorem restartFour_degreeFourUnnormalizedNextWeight_embedCoreWeight
    (d : RestartFourAlgebraicData) (q : ℝ) (w : Fin 6 → ℝ) :
    restartFourEmbedCoreWeight
        (degreeFourUnnormalizedNextWeight (restartFourCoreRoot d q) w) =
      degreeFourUnnormalizedNextWeight (restartFourSelectedSpectrum d q)
        (restartFourEmbedCoreWeight w) := by
  have hpoly :
      canonicalMonicPolynomial 4 (restartFourCoreRoot d q) w =
        canonicalMonicPolynomial 4 (restartFourSelectedSpectrum d q)
          (restartFourEmbedCoreWeight w) := by
    rw [restartFour_canonicalMonicPolynomial_embedCoreWeight]
  funext i
  fin_cases i <;>
    simp [restartFourEmbedCoreWeight, degreeFourUnnormalizedNextWeight,
      restartFourSelectedSpectrum, restartFourCoreRoot, hpoly]

/-! ## The arbitrary fixed-sheet external jet -/

/-- Returned incoming-phase quartic jet at an arbitrary regular recovery
root on the displayed fixed sheet. -/
def restartFourReturnedCoreExternalJetAt
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2) : ℝ[X] :=
  degreeFourMonicVariation
    (restartFourSelectedSpectrum d q)
    (restartFourEmbeddedWeightP d q a)
    (degreeFourExternalReturnedCoreDirection
      (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)
      (degreeFourExternalInsertionDirection
        (restartFourEmbeddedWeightP d q a)
        (restartFourSelectedExternalIndex g)) restartFourC)

/-- Returned partner-phase quartic jet at the same arbitrary fixed-sheet
point. -/
def restartFourReturnedPartnerExternalJetAt
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2) : ℝ[X] :=
  degreeFourMonicVariation
    (restartFourSelectedSpectrum d q)
    (degreeFourUnnormalizedNextWeight
      (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a))
    (degreeFourExternalReturnedPartnerDirection
      (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)
      (degreeFourExternalInsertionDirection
        (restartFourEmbeddedWeightP d q a)
        (restartFourSelectedExternalIndex g)) restartFourC)

/-- On the regular locus the two Uvarov jets satisfy the named
factor identity at every recovery root, not just at the critical branch. -/
theorem restartFourReturnedExternalJetAt_factorIdentity
    {d : RestartFourAlgebraicData} {q a : ℝ} {g : Fin 2}
    (hfactor : restartFourFminus q =
      restartFourH d q * restartFourDelta d q)
    (hcore : Function.Injective (restartFourCoreRoot d q))
    (hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0)
    (hdetQ : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightQ d q a)).det ≠ 0)
    (hdetNext : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (degreeFourUnnormalizedNextWeight
        (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a))).det ≠ 0)
    (hPa : restartFourP.eval a ≠ 0)
    (hQa : (restartFourQ q).eval a ≠ 0)
    (hxa : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q))
    (hconstruction : IsRestartFourTangentConstruction d q a g) :
    restartFourReturnedCoreExternalJetAt d q a g * restartFourQ q +
        restartFourP * restartFourReturnedPartnerExternalJetAt d q a g =
      C (d.tangent q a g 0) +
        C (restartFourNormalCoeff d q a g) *
          restartFourLPolynomial d q a +
        restartFourDelta d q *
          (C (d.tangent q a g 1) + C (d.tangent q a g 2) * X) := by
  have hnamed := restartFourNamedFactorIdentity_of_construction
    hPa hQa hconstruction
  rw [restartFourReturnedCoreExternalJetAt,
    restartFourMonicVariation_returnedCore_externalInsertion_eq_KP
      hfactor hcore hdetP hdetQ hdetNext hPa hxa hplus g,
    restartFourReturnedPartnerExternalJetAt,
    restartFourMonicVariation_returnedPartner_externalInsertion_eq_KQ
      hfactor hcore hdetP hdetQ hdetNext hQa hxa hplus g]
  simpa [restartFourPG, restartFourQG] using hnamed

/-- The quotient/remainder decoder therefore returns exactly the named
normal and three tangent source coordinates at an arbitrary regular
fixed-sheet point. -/
theorem restartFourReturnedExternalJetAt_factorCoordinates
    {d : RestartFourAlgebraicData} {q a : ℝ} {g : Fin 2}
    (hidentity :
      restartFourReturnedCoreExternalJetAt d q a g * restartFourQ q +
          restartFourP * restartFourReturnedPartnerExternalJetAt d q a g =
        C (d.tangent q a g 0) +
          C (restartFourNormalCoeff d q a g) *
            restartFourLPolynomial d q a +
          restartFourDelta d q *
            (C (d.tangent q a g 1) + C (d.tangent q a g 2) * X)) :
    restartFourFactorJetNormal d q a
        (restartFourReturnedCoreExternalJetAt d q a g)
        (restartFourReturnedPartnerExternalJetAt d q a g) =
        restartFourNormalCoeff d q a g ∧
      restartFourFactorJetTangent d q a
        (restartFourReturnedCoreExternalJetAt d q a g)
        (restartFourReturnedPartnerExternalJetAt d q a g) =
        d.tangent q a g := by
  have hqr := restartFourFactorJet_div_mod_of_factorIdentity
    d q a (restartFourNormalCoeff d q a g) (d.tangent q a g 0)
      (d.tangent q a g 1) (d.tangent q a g 2)
      (restartFourReturnedCoreExternalJetAt d q a g)
      (restartFourReturnedPartnerExternalJetAt d q a g) hidentity
  have hnormal :
      restartFourFactorJetNormal d q a
          (restartFourReturnedCoreExternalJetAt d q a g)
          (restartFourReturnedPartnerExternalJetAt d q a g) =
        restartFourNormalCoeff d q a g := by
    rw [restartFourFactorJetNormal, hqr.1]
    simp
  have hH :
      restartFourFactorJetH d q a
          (restartFourReturnedCoreExternalJetAt d q a g)
          (restartFourReturnedPartnerExternalJetAt d q a g) =
        C (d.tangent q a g 1) + C (d.tangent q a g 2) * X := by
    rw [restartFourFactorJetH, hqr.1, hnormal]
    rw [show C (restartFourNormalCoeff d q a g) +
          (X - C a) *
            (C (d.tangent q a g 1) + C (d.tangent q a g 2) * X) -
          C (restartFourNormalCoeff d q a g) =
        (X - C a) *
          (C (d.tangent q a g 1) + C (d.tangent q a g 2) * X) by ring]
    exact Polynomial.mul_divByMonic_cancel_left _ (monic_X_sub_C a)
  refine ⟨hnormal, ?_⟩
  funext j
  fin_cases j
  · rw [restartFourFactorJetTangent, hqr.2]
    simp
  · rw [restartFourFactorJetTangent, hH]
    simp
  · rw [restartFourFactorJetTangent, hH]
    simp

/-! ## The returned normalized core curve at an arbitrary fixed-sheet root -/

/-- The unnormalized two-block core curve has the expected Uvarov direction
up to the one radial term coming from probability insertion. -/
theorem hasDerivAt_restartFourExternalUnnormalizedReturnedCoreCurve_of_regular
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
    let lam := restartFourSelectedSpectrum d q
    let w := restartFourEmbeddedWeightP d q a
    let z := degreeFourExternalInsertionDirection w
      (restartFourSelectedExternalIndex g)
    HasDerivAt
      (restartFourExternalUnnormalizedReturnedCoreCurve d q a g)
      (fun i ↦ degreeFourExternalReturnedCoreDirection
          lam w z restartFourC (Fin.castAdd 2 i) -
        w (Fin.castAdd 2 i)) 0 := by
  dsimp only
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
  have hlamCore (i : Fin 6) :
      lam (Fin.castAdd 2 i) = restartFourCoreRoot d q i := by
    fin_cases i <;> rfl
  have hprod (i : Fin 6) :
      P.eval (lam (Fin.castAdd 2 i)) *
          Q.eval (lam (Fin.castAdd 2 i)) = restartFourC := by
    rw [← hPcanonical, ← hQcanonical, hlamCore i]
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
  have hi := hasFDerivAt_pi'.1 hshape.hasFDerivAt (Fin.castAdd 2 i)
  have hi' : HasDerivAt
      (fun s ↦ degreeFourUnnormalizedReturnShape lam
        (fun j ↦ w j + s * z j) (Fin.castAdd 2 i))
      (dshape (Fin.castAdd 2 i)) 0 := by
    simpa using hi.hasDerivAt
  have hiDiv := hi'.div_const (restartFourC ^ 2)
  have hiDiv' : HasDerivAt
      (fun s ↦ restartFourExternalUnnormalizedReturnedCoreCurve
        d q a g s i)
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

/-- The same unnormalized curve is based at the six-node `P` weight. -/
theorem restartFourExternalUnnormalizedReturnedCoreCurve_zero_of_regular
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
    restartFourExternalUnnormalizedReturnedCoreCurve d q a g 0 =
      fun i ↦ restartFourEmbeddedWeightP d q a (Fin.castAdd 2 i) := by
  let lam := restartFourSelectedSpectrum d q
  let w := restartFourEmbeddedWeightP d q a
  let raw := degreeFourUnnormalizedNextWeight lam w
  let P := canonicalMonicPolynomial 4 lam w
  let Q := canonicalMonicPolynomial 4 lam raw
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

/-- Core-mass normalization removes the radial insertion term at every
regular fixed-sheet point. -/
theorem hasDerivAt_restartFourExternalNormalizedReturnedCoreCurve_of_regular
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
    let lam := restartFourSelectedSpectrum d q
    let w := restartFourEmbeddedWeightP d q a
    let z := degreeFourExternalInsertionDirection w
      (restartFourSelectedExternalIndex g)
    let returned := degreeFourExternalReturnedCoreDirection
      lam w z restartFourC
    HasDerivAt
      (restartFourExternalNormalizedReturnedCoreCurve d q a g)
      (fun i ↦ returned (Fin.castAdd 2 i) -
        (∑ j : Fin 6, returned (Fin.castAdd 2 j)) *
          w (Fin.castAdd 2 i)) 0 := by
  dsimp only
  let lam := restartFourSelectedSpectrum d q
  let w := restartFourEmbeddedWeightP d q a
  let z := degreeFourExternalInsertionDirection w
    (restartFourSelectedExternalIndex g)
  let returned := degreeFourExternalReturnedCoreDirection
    lam w z restartFourC
  let wcore : Fin 6 → ℝ := fun i ↦ w (Fin.castAdd 2 i)
  let y : Fin 6 → ℝ := fun i ↦ returned (Fin.castAdd 2 i) - wcore i
  have hW : HasDerivAt
      (restartFourExternalUnnormalizedReturnedCoreCurve d q a g) y 0 := by
    simpa only [lam, w, z, returned, wcore, y] using
      hasDerivAt_restartFourExternalUnnormalizedReturnedCoreCurve_of_regular
        hfactor hcore hdetP hdetQ hdetRaw
  have hWzero :
      restartFourExternalUnnormalizedReturnedCoreCurve d q a g 0 =
        wcore := by
    simpa only [w, wcore] using
      restartFourExternalUnnormalizedReturnedCoreCurve_zero_of_regular
        hfactor hcore hdetP hdetQ hdetRaw
  have hwsum : ∑ i : Fin 6, wcore i = 1 := by
    calc
      (∑ i : Fin 6, wcore i) =
          ∑ i : Fin 6, restartFourWeightP d q a i := by
        apply Finset.sum_congr rfl
        intro i _
        fin_cases i <;> rfl
      _ = 1 := restartFourWeightP_sum_eq_one hcore
  have hnormalized := HasDerivAt.normalizeFiniteWeight hW hWzero hwsum
  change HasDerivAt
    (restartFourExternalNormalizedReturnedCoreCurve d q a g)
    (fun i ↦ returned (Fin.castAdd 2 i) -
      (∑ j : Fin 6, returned (Fin.castAdd 2 j)) *
        w (Fin.castAdd 2 i)) 0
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

/-- The lower-coefficient jet of the normalized six-node returned core is
the selected Uvarov core jet; normalization changes only a radial
direction. -/
theorem restartFour_normalizedReturnedCoreVariation_eq_externalJetAt
    {d : RestartFourAlgebraicData} {q a : ℝ} {g : Fin 2}
    (hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0) :
    let lam := restartFourSelectedSpectrum d q
    let w := restartFourEmbeddedWeightP d q a
    let z := degreeFourExternalInsertionDirection w
      (restartFourSelectedExternalIndex g)
    let returned := degreeFourExternalReturnedCoreDirection
      lam w z restartFourC
    let c := ∑ j : Fin 6, returned (Fin.castAdd 2 j)
    let wcore : Fin 6 → ℝ := fun i ↦ w (Fin.castAdd 2 i)
    let ycore : Fin 6 → ℝ := fun i ↦
      returned (Fin.castAdd 2 i) - c * wcore i
    degreeFourMonicVariation (restartFourCoreRoot d q) wcore ycore =
      restartFourReturnedCoreExternalJetAt d q a g := by
  dsimp only
  let lam := restartFourSelectedSpectrum d q
  let w := restartFourEmbeddedWeightP d q a
  let z := degreeFourExternalInsertionDirection w
    (restartFourSelectedExternalIndex g)
  let returned := degreeFourExternalReturnedCoreDirection
    lam w z restartFourC
  let c := ∑ j : Fin 6, returned (Fin.castAdd 2 j)
  let wcore : Fin 6 → ℝ := fun i ↦ w (Fin.castAdd 2 i)
  let ycore : Fin 6 → ℝ := fun i ↦
    returned (Fin.castAdd 2 i) - c * wcore i
  have hwEmbed : restartFourEmbedCoreWeight wcore = w := by
    funext i
    fin_cases i <;> rfl
  have hyEmbed : restartFourEmbedCoreWeight ycore = returned - c • w := by
    funext i
    fin_cases i <;>
      simp [restartFourEmbedCoreWeight, ycore, wcore, returned,
        degreeFourExternalReturnedCoreDirection, w,
        restartFourEmbeddedWeightP]
  have hdetCore :
      (finiteMomentGram 4 (restartFourCoreRoot d q) wcore).det ≠ 0 := by
    rw [← restartFour_finiteMomentGram_embedCoreWeight,
      hwEmbed]
    exact hdetP
  calc
    degreeFourMonicVariation (restartFourCoreRoot d q) wcore ycore =
        degreeFourMonicVariation lam
          (restartFourEmbedCoreWeight wcore)
          (restartFourEmbedCoreWeight ycore) :=
      restartFour_degreeFourMonicVariation_embedCoreWeight
        d q hdetCore
    _ = degreeFourMonicVariation lam w (returned - c • w) := by
      rw [hwEmbed, hyEmbed]
    _ = degreeFourMonicVariation lam w returned :=
      degreeFourMonicVariation_sub_smul_radial c hdetP
    _ = restartFourReturnedCoreExternalJetAt d q a g := by
      rfl

/-- The partner measure induced by the normalized returned core likewise
has the selected Uvarov partner jet; both core normalizations again
contribute only radial directions. -/
theorem restartFour_normalizedReturnedPartnerVariation_eq_externalJetAt
    {d : RestartFourAlgebraicData} {q a : ℝ} {g : Fin 2}
    (hdetP : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbeddedWeightP d q a)).det ≠ 0)
    (hdetNext : (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (degreeFourUnnormalizedNextWeight
        (restartFourSelectedSpectrum d q)
        (restartFourEmbeddedWeightP d q a))).det ≠ 0) :
    let lam := restartFourSelectedSpectrum d q
    let w := restartFourEmbeddedWeightP d q a
    let z := degreeFourExternalInsertionDirection w
      (restartFourSelectedExternalIndex g)
    let returned := degreeFourExternalReturnedCoreDirection
      lam w z restartFourC
    let c := ∑ j : Fin 6, returned (Fin.castAdd 2 j)
    let wcore : Fin 6 → ℝ := fun i ↦ w (Fin.castAdd 2 i)
    let ycore : Fin 6 → ℝ := fun i ↦
      returned (Fin.castAdd 2 i) - c * wcore i
    let nuCore := degreeFourUnnormalizedNextWeight
      (restartFourCoreRoot d q) wcore
    let yNuCore := degreeFourUnnormalizedNextWeightVariation
      (restartFourCoreRoot d q) wcore ycore
    degreeFourMonicVariation (restartFourCoreRoot d q) nuCore yNuCore =
      restartFourReturnedPartnerExternalJetAt d q a g := by
  dsimp only
  let lam := restartFourSelectedSpectrum d q
  let w := restartFourEmbeddedWeightP d q a
  let z := degreeFourExternalInsertionDirection w
    (restartFourSelectedExternalIndex g)
  let returned := degreeFourExternalReturnedCoreDirection
    lam w z restartFourC
  let partner := degreeFourExternalReturnedPartnerDirection
    lam w z restartFourC
  let c := ∑ j : Fin 6, returned (Fin.castAdd 2 j)
  let wcore : Fin 6 → ℝ := fun i ↦ w (Fin.castAdd 2 i)
  let ycore : Fin 6 → ℝ := fun i ↦
    returned (Fin.castAdd 2 i) - c * wcore i
  let nu := degreeFourUnnormalizedNextWeight lam w
  let nuCore := degreeFourUnnormalizedNextWeight
    (restartFourCoreRoot d q) wcore
  let yNuCore := degreeFourUnnormalizedNextWeightVariation
    (restartFourCoreRoot d q) wcore ycore
  have hwEmbed : restartFourEmbedCoreWeight wcore = w := by
    funext i
    fin_cases i <;> rfl
  have hPbase :
      canonicalMonicPolynomial 4 (restartFourCoreRoot d q) wcore =
        canonicalMonicPolynomial 4 lam w := by
    rw [← restartFour_canonicalMonicPolynomial_embedCoreWeight,
      hwEmbed]
  have hPjet :
      degreeFourMonicVariation (restartFourCoreRoot d q) wcore ycore =
        degreeFourMonicVariation lam w returned := by
    simpa only [lam, w, z, returned, c, wcore, ycore,
      restartFourReturnedCoreExternalJetAt] using
      (restartFour_normalizedReturnedCoreVariation_eq_externalJetAt
        (d := d) (q := q) (a := a) (g := g) hdetP)
  have hlamCore :
      (fun i : Fin 6 ↦ lam (Fin.castAdd 2 i)) =
        restartFourCoreRoot d q := by
    funext i
    fin_cases i <;> rfl
  have hnuCorePoint (i : Fin 6) :
      nuCore i = nu (Fin.castAdd 2 i) := by
    change wcore i *
          (canonicalMonicPolynomial 4 (restartFourCoreRoot d q) wcore).eval
              (restartFourCoreRoot d q i) ^ 2 =
      w (Fin.castAdd 2 i) *
          (canonicalMonicPolynomial 4 lam w).eval
              (lam (Fin.castAdd 2 i)) ^ 2
    rw [show w (Fin.castAdd 2 i) = wcore i by rfl,
      congrFun hlamCore i, hPbase]
  have hnuEmbed : restartFourEmbedCoreWeight nuCore = nu := by
    funext i
    fin_cases i
    · exact hnuCorePoint 0
    · exact hnuCorePoint 1
    · exact hnuCorePoint 2
    · exact hnuCorePoint 3
    · exact hnuCorePoint 4
    · exact hnuCorePoint 5
    · simp [restartFourEmbedCoreWeight, nu,
        degreeFourUnnormalizedNextWeight, w,
        restartFourEmbeddedWeightP]
    · simp [restartFourEmbedCoreWeight, nu,
        degreeFourUnnormalizedNextWeight, w,
        restartFourEmbeddedWeightP]
  have hyNuCorePoint (i : Fin 6) :
      yNuCore i = partner (Fin.castAdd 2 i) -
        c * nu (Fin.castAdd 2 i) := by
    change
      ycore i *
            (canonicalMonicPolynomial 4 (restartFourCoreRoot d q) wcore).eval
                (restartFourCoreRoot d q i) ^ 2 +
          2 * wcore i *
            (canonicalMonicPolynomial 4 (restartFourCoreRoot d q) wcore).eval
                (restartFourCoreRoot d q i) *
              (degreeFourMonicVariation
                (restartFourCoreRoot d q) wcore ycore).eval
                (restartFourCoreRoot d q i) =
        returned (Fin.castAdd 2 i) *
              (canonicalMonicPolynomial 4 lam w).eval
                  (lam (Fin.castAdd 2 i)) ^ 2 +
            2 * w (Fin.castAdd 2 i) *
              (canonicalMonicPolynomial 4 lam w).eval
                  (lam (Fin.castAdd 2 i)) *
                (degreeFourMonicVariation lam w returned).eval
                  (lam (Fin.castAdd 2 i)) -
          c * (w (Fin.castAdd 2 i) *
            (canonicalMonicPolynomial 4 lam w).eval
              (lam (Fin.castAdd 2 i)) ^ 2)
    rw [show w (Fin.castAdd 2 i) = wcore i by rfl,
      congrFun hlamCore i, hPbase, hPjet]
    dsimp only [ycore]
    ring
  have hyNuEmbed :
      restartFourEmbedCoreWeight yNuCore = partner - c • nu := by
    funext i
    fin_cases i
    · exact hyNuCorePoint 0
    · exact hyNuCorePoint 1
    · exact hyNuCorePoint 2
    · exact hyNuCorePoint 3
    · exact hyNuCorePoint 4
    · exact hyNuCorePoint 5
    · simp [restartFourEmbedCoreWeight, partner,
        degreeFourExternalReturnedPartnerDirection,
        returned, degreeFourExternalReturnedCoreDirection,
        nu, degreeFourUnnormalizedNextWeight, w,
        restartFourEmbeddedWeightP]
    · simp [restartFourEmbedCoreWeight, partner,
        degreeFourExternalReturnedPartnerDirection,
        returned, degreeFourExternalReturnedCoreDirection,
        nu, degreeFourUnnormalizedNextWeight, w,
        restartFourEmbeddedWeightP]
  have hdetNuCore :
      (finiteMomentGram 4 (restartFourCoreRoot d q) nuCore).det ≠ 0 := by
    rw [← restartFour_finiteMomentGram_embedCoreWeight,
      hnuEmbed]
    exact hdetNext
  calc
    degreeFourMonicVariation (restartFourCoreRoot d q) nuCore yNuCore =
        degreeFourMonicVariation lam
          (restartFourEmbedCoreWeight nuCore)
          (restartFourEmbedCoreWeight yNuCore) :=
      restartFour_degreeFourMonicVariation_embedCoreWeight
        d q hdetNuCore
    _ = degreeFourMonicVariation lam nu (partner - c • nu) := by
      rw [hnuEmbed, hyNuEmbed]
    _ = degreeFourMonicVariation lam nu partner :=
      degreeFourMonicVariation_sub_smul_radial c hdetNext
    _ = restartFourReturnedPartnerExternalJetAt d q a g := by
      rfl

/-! ## Decoding the returned core into the coefficient chart -/

/-- The coefficient-state curve obtained from the normalized returned core. -/
def restartFourExternalReturnedCoreCoefficientCurve
    (d : RestartFourAlgebraicData) (q a : ℝ) (g : Fin 2)
    (t : ℝ) : RestartFourPhaseCoefficientState :=
  restartFourPhaseWeightToCoefficientChart d q
    (restartFourExternalNormalizedReturnedCoreCurve d q a g t)

theorem restartFourExternalNormalizedReturnedCoreCurve_zero_of_regular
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
    restartFourExternalNormalizedReturnedCoreCurve d q a g 0 =
      restartFourWeightP d q a := by
  have hzero :=
    restartFourExternalUnnormalizedReturnedCoreCurve_zero_of_regular
      (g := g) hfactor hcore hdetP hdetQ hdetRaw
  have hsum : ∑ i : Fin 6, restartFourWeightP d q a i = 1 :=
    restartFourWeightP_sum_eq_one hcore
  have hrestrict :
      (fun i : Fin 6 ↦
        restartFourEmbeddedWeightP d q a (Fin.castAdd 2 i)) =
      restartFourWeightP d q a := by
    funext i
    fin_cases i <;> rfl
  funext i
  simp only [restartFourExternalNormalizedReturnedCoreCurve]
  rw [hzero]
  rw [hrestrict, hsum, div_one]

/-- At time zero finite-moment recovery returns the displayed fixed-sheet
coefficient base. -/
theorem restartFourExternalReturnedCoreCoefficientCurve_zero_of_regular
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
    restartFourExternalReturnedCoreCoefficientCurve d q a g 0 =
      restartFourPhaseCoefficientBase a := by
  have hcurveZero :=
    restartFourExternalNormalizedReturnedCoreCurve_zero_of_regular
      (g := g) hfactor hcore hdetP hdetQ hdetRaw
  have hweight : restartFourPhaseCoefficientChartToWeight d q
      (restartFourPhaseCoefficientBase a) = restartFourWeightP d q a := by
    change restartFourPhaseCoefficientWeight d q a
      (generalMonicPolynomial 4 (restartFourPhaseCoefficientBase a).2) = _
    rw [restartFourPhaseCoefficientBase_polynomial]
    exact (restartFourPhaseCoefficientWeight_P_eq_weightP
      (d := d) (q := q) (a := a) hfactor hcore).2
  have hdetCore :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightP d q a)).det ≠ 0 := by
    rw [← restartFour_finiteMomentGram_embedCoreWeight]
    simpa [restartFourEmbedCoreWeight, restartFourEmbeddedWeightP] using hdetP
  have hleft := restartFourPhaseWeightToCoefficientChart_toWeight
    (c := restartFourPhaseCoefficientBase a) hcore
    (fun i ↦ by
      simpa only [restartFourPhaseCoefficientBase_polynomial] using
        restartFourP_eval_core_ne hfactor i)
    (by
      rw [restartFourPhaseCoefficientBase_polynomial]
      change (∑ i : Fin 6,
        restartFourPhaseCoefficientRawWeight d q a restartFourP i) ≠ 0
      exact restartFourPhaseCoefficientRawWeight_P_sum_ne
        (a := a) hfactor hcore)
    (by simpa only [hweight] using hdetCore)
  unfold restartFourExternalReturnedCoreCoefficientCurve
  rw [hcurveZero, ← hweight]
  exact hleft

/-- The decoded returned-core curve has the returned Uvarov quartic
as its lower-coefficient derivative. -/
theorem hasDerivAt_restartFourExternalReturnedCoreCoefficientCurve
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
    ∃ v : RestartFourPhaseCoefficientState,
      HasDerivAt
          (restartFourExternalReturnedCoreCoefficientCurve d q a g) v 0 ∧
        restartFourLowerVariationPolynomial v.2 =
          restartFourReturnedCoreExternalJetAt d q a g := by
  let lam := restartFourSelectedSpectrum d q
  let w := restartFourEmbeddedWeightP d q a
  let z := degreeFourExternalInsertionDirection w
    (restartFourSelectedExternalIndex g)
  let returned := degreeFourExternalReturnedCoreDirection
    lam w z restartFourC
  let c := ∑ j : Fin 6, returned (Fin.castAdd 2 j)
  let wcore : Fin 6 → ℝ := fun i ↦ w (Fin.castAdd 2 i)
  let ycore : Fin 6 → ℝ := fun i ↦
    returned (Fin.castAdd 2 i) - c * wcore i
  let W := restartFourExternalNormalizedReturnedCoreCurve d q a g
  let decoder := restartFourPhaseWeightToCoefficientChart d q
  let curve := restartFourExternalReturnedCoreCoefficientCurve d q a g
  let v := (fderiv ℝ decoder wcore) ycore
  have hwcore : wcore = restartFourWeightP d q a := by
    funext i
    fin_cases i <;> rfl
  have hW : HasDerivAt W ycore 0 := by
    simpa only [lam, w, z, returned, c, wcore, ycore, W] using
      hasDerivAt_restartFourExternalNormalizedReturnedCoreCurve_of_regular
        (g := g) hfactor hcore hdetP hdetQ hdetRaw
  have hWzero : W 0 = wcore := by
    have hz :=
      restartFourExternalNormalizedReturnedCoreCurve_zero_of_regular
        (g := g) hfactor hcore hdetP hdetQ hdetRaw
    simpa only [W, hwcore] using hz
  have hdetCore :
      (finiteMomentGram 4 (restartFourCoreRoot d q) wcore).det ≠ 0 := by
    rw [← restartFour_finiteMomentGram_embedCoreWeight]
    have hw : restartFourEmbedCoreWeight wcore = w := by
      funext i
      fin_cases i <;> rfl
    rw [hw]
    exact hdetP
  have hPeval (i : Fin 6) :
      restartFourP.eval (restartFourCoreRoot d q i) ≠ 0 :=
    restartFourP_eval_core_ne hfactor i
  have hdetCoefficient :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientWeight d q a restartFourP)).det ≠ 0 := by
    rw [(restartFourPhaseCoefficientWeight_P_eq_weightP
      (d := d) (q := q) (a := a) hfactor hcore).2]
    simpa only [← hwcore] using hdetCore
  have hscaleEq := restartFourPhaseCoefficientWeight_recoveredScale
    hcore restartFourP_isMonicOfDegree hPeval hdetCoefficient
  have hscale :
      degreeFourRecoveredScale (restartFourCoreRoot d q) wcore ≠ 0 := by
    rw [hwcore, ← (restartFourPhaseCoefficientWeight_P_eq_weightP
      (d := d) (q := q) (a := a) hfactor hcore).2,
      hscaleEq,
      (restartFourPhaseCoefficientWeight_P_eq_weightP
        (d := d) (q := q) (a := a) hfactor hcore).1]
    norm_num [restartFourC]
  have hdecoder : AnalyticAt ℝ decoder wcore := by
    simpa only [decoder] using
      restartFourPhaseWeightToCoefficientChart_analyticAt hdetCore hscale
  have hcurve : HasDerivAt curve
      v 0 := by
    have ht := hdecoder.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hW hWzero.symm
    change HasDerivAt (decoder ∘ W) v 0
    simpa only [v] using ht
  refine ⟨v, ?_, ?_⟩
  · simpa only [curve] using hcurve
  have hsecond : HasDerivAt (fun s ↦ (curve s).2) v.2 0 := by
    have ht := (hasFDerivAt_snd (p := curve 0)).comp_hasDerivAt 0 hcurve
    change HasDerivAt (fun s ↦ (curve s).2) v.2 0 at ht
    exact ht
  let coeff : (Fin 6 → ℝ) → (Fin 4 → ℝ) :=
    fun x ↦ generalMonicCoefficients 4 (restartFourCoreRoot d q) x
  have hcoeff : HasDerivAt (fun s ↦ coeff (W s))
      ((fderiv ℝ coeff wcore) ycore) 0 := by
    exact (analyticAt_generalMonicCoefficients 4
      (restartFourCoreRoot d q) hdetCore).differentiableAt.hasFDerivAt
        |>.comp_hasDerivAt_of_eq 0 hW hWzero.symm
  have hsecondFun : (fun s ↦ (curve s).2) = fun s ↦ coeff (W s) := by
    rfl
  rw [hsecondFun] at hsecond
  have hvSecond : v.2 = (fderiv ℝ coeff wcore) ycore :=
    hsecond.unique hcoeff
  calc
    restartFourLowerVariationPolynomial v.2 =
        degreeFourMonicVariation (restartFourCoreRoot d q) wcore ycore := by
      unfold restartFourLowerVariationPolynomial degreeFourMonicVariation
      rw [hvSecond]
    _ = restartFourReturnedCoreExternalJetAt d q a g := by
      simpa only [lam, w, z, returned, c, wcore, ycore] using
        restartFour_normalizedReturnedCoreVariation_eq_externalJetAt
          (d := d) (q := q) (a := a) (g := g) hdetP

/-! ## The accompanying partner coefficient curve -/

/-- For a regular coefficient state, the phase-partner lower coefficients
are the canonical coefficients of the ordinary unnormalized next weight of
the coefficient-chart measure.  The two weights differ by exactly the
coefficient normalizer. -/
theorem restartFourPhasePartnerLowerCoefficients_eq_nextWeight
    {d : RestartFourAlgebraicData} {q : ℝ}
    {c : RestartFourPhaseCoefficientState}
    (hA : generalMonicPolynomial 4 c.2 =
      canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientChartToWeight d q c))
    (hnormalizer : restartFourPhaseCoefficientNormalizer d q c.1
      (generalMonicPolynomial 4 c.2) ≠ 0)
    (hdetRaw : (finiteMomentGram 4 (restartFourCoreRoot d q)
      (restartFourPhasePartnerRawWeight d q c.1
        (generalMonicPolynomial 4 c.2))).det ≠ 0)
    (hdetNext : (finiteMomentGram 4 (restartFourCoreRoot d q)
      (degreeFourUnnormalizedNextWeight (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientChartToWeight d q c))).det ≠ 0) :
    restartFourPhasePartnerLowerCoefficients d q c =
      generalMonicCoefficients 4 (restartFourCoreRoot d q)
        (degreeFourUnnormalizedNextWeight (restartFourCoreRoot d q)
          (restartFourPhaseCoefficientChartToWeight d q c)) := by
  let A := generalMonicPolynomial 4 c.2
  let raw := restartFourPhasePartnerRawWeight d q c.1 A
  let N := restartFourPhaseCoefficientNormalizer d q c.1 A
  let next := degreeFourUnnormalizedNextWeight (restartFourCoreRoot d q)
    (restartFourPhaseCoefficientChartToWeight d q c)
  have hA' : A = canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
      (restartFourPhaseCoefficientWeight d q c.1 A) := by
    simpa only [A, restartFourPhaseCoefficientChartToWeight] using hA
  have hnext : next = fun i ↦ N * raw i := by
    funext i
    simp only [next, N, raw, degreeFourUnnormalizedNextWeight,
      restartFourPhaseCoefficientChartToWeight,
      restartFourPhaseCoefficientWeight,
      restartFourPhasePartnerRawWeight]
    rw [← hA']
    ring
  have hdetScaled :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (fun i ↦ N * raw i)).det ≠ 0 := by
    rw [← hnext]
    exact hdetNext
  change generalMonicCoefficients 4 (restartFourCoreRoot d q) raw =
    generalMonicCoefficients 4 (restartFourCoreRoot d q) next
  rw [hnext]
  exact (generalMonicCoefficients_commonScale
    hnormalizer hdetRaw hdetScaled).symm

/-- Along the normalized returned-core curve, decoding and re-encoding is
locally the identity.  This is the regular-locus fact needed to identify the
actual partner coefficient derivative. -/
theorem eventually_restartFourExternalReturnedCoreCoefficientCurve_toWeight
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
    (fun s ↦ restartFourPhaseCoefficientChartToWeight d q
      (restartFourExternalReturnedCoreCoefficientCurve d q a g s)) =ᶠ[
        nhds 0]
      restartFourExternalNormalizedReturnedCoreCurve d q a g := by
  let lam := restartFourSelectedSpectrum d q
  let w := restartFourEmbeddedWeightP d q a
  let z := degreeFourExternalInsertionDirection w
    (restartFourSelectedExternalIndex g)
  let returned := degreeFourExternalReturnedCoreDirection
    lam w z restartFourC
  let c := ∑ j : Fin 6, returned (Fin.castAdd 2 j)
  let wcore : Fin 6 → ℝ := fun i ↦ w (Fin.castAdd 2 i)
  let ycore : Fin 6 → ℝ := fun i ↦
    returned (Fin.castAdd 2 i) - c * wcore i
  let W := restartFourExternalNormalizedReturnedCoreCurve d q a g
  let rawCurve := restartFourExternalUnnormalizedReturnedCoreCurve d q a g
  have hwcore : wcore = restartFourWeightP d q a := by
    funext i
    fin_cases i <;> rfl
  have hW : HasDerivAt W ycore 0 := by
    simpa only [lam, w, z, returned, c, wcore, ycore, W] using
      hasDerivAt_restartFourExternalNormalizedReturnedCoreCurve_of_regular
        (g := g) hfactor hcore hdetP hdetQ hdetRaw
  have hWzero : W 0 = wcore := by
    simpa only [W, hwcore] using
      restartFourExternalNormalizedReturnedCoreCurve_zero_of_regular
        (g := g) hfactor hcore hdetP hdetQ hdetRaw
  have hdetCore :
      (finiteMomentGram 4 (restartFourCoreRoot d q) wcore).det ≠ 0 := by
    rw [← restartFour_finiteMomentGram_embedCoreWeight]
    have hw : restartFourEmbedCoreWeight wcore = w := by
      funext i
      fin_cases i <;> rfl
    rw [hw]
    exact hdetP
  have hdetEventually : ∀ᶠ s in nhds (0 : ℝ),
      (finiteMomentGram 4 (restartFourCoreRoot d q) (W s)).det ≠ 0 := by
    have hc : ContinuousAt
        (fun s ↦ (finiteMomentGram 4 (restartFourCoreRoot d q) (W s)).det)
        0 :=
      (contDiff_finiteMomentGram_det 4 (restartFourCoreRoot d q)).continuous
        |>.continuousAt.comp hW.continuousAt
    have hzero :
        (finiteMomentGram 4 (restartFourCoreRoot d q) (W 0)).det ≠ 0 := by
      rw [hWzero]
      exact hdetCore
    exact hc.eventually_ne hzero
  have hscaleAnalytic : AnalyticAt ℝ
      (fun v : Fin 6 → ℝ ↦
        degreeFourRecoveredScale (restartFourCoreRoot d q) v) wcore := by
    unfold degreeFourRecoveredScale degreeFourRecoveredPolynomial
    apply Finset.univ.analyticAt_fun_sum
    intro i _
    have hproj : AnalyticAt ℝ (fun v : Fin 6 → ℝ ↦ v i) wcore :=
      (ContinuousLinearMap.proj (R := ℝ) i).analyticAt wcore
    exact (hproj.mul
      (analyticAt_canonicalMonicPolynomial_eval 4
        (restartFourCoreRoot d q) hdetCore
        (restartFourCoreRoot d q i))).mul analyticAt_const
  have hPeval (i : Fin 6) :
      restartFourP.eval (restartFourCoreRoot d q i) ≠ 0 :=
    restartFourP_eval_core_ne hfactor i
  have hdetCoefficient :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientWeight d q a restartFourP)).det ≠ 0 := by
    rw [(restartFourPhaseCoefficientWeight_P_eq_weightP
      (d := d) (q := q) (a := a) hfactor hcore).2]
    simpa only [← hwcore] using hdetCore
  have hscaleEq := restartFourPhaseCoefficientWeight_recoveredScale
    hcore restartFourP_isMonicOfDegree hPeval hdetCoefficient
  have hscaleBase :
      degreeFourRecoveredScale (restartFourCoreRoot d q) wcore ≠ 0 := by
    rw [hwcore, ← (restartFourPhaseCoefficientWeight_P_eq_weightP
      (d := d) (q := q) (a := a) hfactor hcore).2,
      hscaleEq,
      (restartFourPhaseCoefficientWeight_P_eq_weightP
        (d := d) (q := q) (a := a) hfactor hcore).1]
    norm_num [restartFourC]
  have hscaleEventually : ∀ᶠ s in nhds (0 : ℝ),
      degreeFourRecoveredScale (restartFourCoreRoot d q) (W s) ≠ 0 := by
    have hc : ContinuousAt
        (fun s ↦ degreeFourRecoveredScale
          (restartFourCoreRoot d q) (W s)) 0 := by
      exact hscaleAnalytic.continuousAt.comp_of_eq
        hW.continuousAt hWzero
    have hzero : degreeFourRecoveredScale
        (restartFourCoreRoot d q) (W 0) ≠ 0 := by
      rw [hWzero]
      exact hscaleBase
    exact hc.eventually_ne hzero
  have hPcanonical :
      degreeFourRecoveredPolynomial (restartFourCoreRoot d q) wcore =
        restartFourP := by
    have hp := restartFourP_eq_canonicalMonicPolynomial_embeddedWeightP
      hfactor hcore hdetP
    unfold degreeFourRecoveredPolynomial
    rw [← restartFour_canonicalMonicPolynomial_embedCoreWeight]
    have hw : restartFourEmbedCoreWeight wcore = w := by
      funext i
      fin_cases i <;> rfl
    rw [hw, ← hp]
  have hAevalEventually : ∀ᶠ s in nhds (0 : ℝ), ∀ i : Fin 6,
      (degreeFourRecoveredPolynomial (restartFourCoreRoot d q) (W s)).eval
        (restartFourCoreRoot d q i) ≠ 0 := by
    apply Filter.eventually_all.mpr
    intro i
    have ha : AnalyticAt ℝ
        (fun v : Fin 6 → ℝ ↦
          (degreeFourRecoveredPolynomial (restartFourCoreRoot d q) v).eval
            (restartFourCoreRoot d q i)) wcore := by
      exact analyticAt_canonicalMonicPolynomial_eval 4
        (restartFourCoreRoot d q) hdetCore (restartFourCoreRoot d q i)
    have hc := ha.continuousAt.comp_of_eq hW.continuousAt hWzero
    have hzero :
        (degreeFourRecoveredPolynomial (restartFourCoreRoot d q) (W 0)).eval
          (restartFourCoreRoot d q i) ≠ 0 := by
      rw [hWzero, hPcanonical]
      exact hPeval i
    exact hc.eventually_ne hzero
  have hraw : HasDerivAt rawCurve
      (fun i ↦ returned (Fin.castAdd 2 i) - w (Fin.castAdd 2 i)) 0 := by
    simpa only [lam, w, z, returned, rawCurve] using
      hasDerivAt_restartFourExternalUnnormalizedReturnedCoreCurve_of_regular
        (g := g) hfactor hcore hdetP hdetQ hdetRaw
  have hrawZero : rawCurve 0 = wcore := by
    simpa only [rawCurve, w, wcore] using
      restartFourExternalUnnormalizedReturnedCoreCurve_zero_of_regular
        (g := g) hfactor hcore hdetP hdetQ hdetRaw
  have hrawSumContinuous : ContinuousAt (fun s ↦ ∑ i, rawCurve s i) 0 := by
    have hcoord (i : Fin 6) : HasDerivAt
        (fun s ↦ rawCurve s i)
        (returned (Fin.castAdd 2 i) - w (Fin.castAdd 2 i)) 0 := by
      have hi := hasFDerivAt_pi'.1 hraw.hasFDerivAt i
      simpa using hi.hasDerivAt
    exact (HasDerivAt.sum (u := (Finset.univ : Finset (Fin 6)))
      (fun i _ ↦ hcoord i)).continuousAt
  have hrawSumZero : (∑ i, rawCurve 0 i) = 1 := by
    rw [hrawZero, hwcore]
    exact restartFourWeightP_sum_eq_one hcore
  have hrawSumEventually : ∀ᶠ s in nhds (0 : ℝ),
      (∑ i, rawCurve s i) ≠ 0 := by
    exact hrawSumContinuous.eventually_ne (by simpa [hrawSumZero])
  have hsumEventually : ∀ᶠ s in nhds (0 : ℝ), ∑ i, W s i = 1 := by
    filter_upwards [hrawSumEventually] with s hs
    change (∑ i : Fin 6,
      rawCurve s i / ∑ j : Fin 6, rawCurve s j) = 1
    calc
      (∑ i : Fin 6,
          rawCurve s i / ∑ j : Fin 6, rawCurve s j) =
          (∑ i : Fin 6, rawCurve s i) /
            ∑ j : Fin 6, rawCurve s j := by rw [Finset.sum_div]
      _ = 1 := div_self hs
  filter_upwards [hdetEventually, hscaleEventually, hAevalEventually,
    hsumEventually] with s hsdet hsscale hsA hsum
  exact restartFourPhaseCoefficientChartToWeight_toChart
    hcore hsdet hsscale hsA hsum

/-- Locally along the returned-core curve, the actual phase-partner
coefficient vector is exactly the coefficient vector of the ordinary
unnormalized squared-weight successor. -/
theorem eventually_restartFourExternalPartnerLowerCoefficients_eq_nextWeight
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
    (fun s ↦ restartFourPhasePartnerLowerCoefficients d q
      (restartFourExternalReturnedCoreCoefficientCurve d q a g s)) =ᶠ[
        nhds 0]
      fun s ↦ generalMonicCoefficients 4 (restartFourCoreRoot d q)
        (degreeFourUnnormalizedNextWeight (restartFourCoreRoot d q)
          (restartFourExternalNormalizedReturnedCoreCurve d q a g s)) := by
  let lam := restartFourSelectedSpectrum d q
  let w := restartFourEmbeddedWeightP d q a
  let z := degreeFourExternalInsertionDirection w
    (restartFourSelectedExternalIndex g)
  let returned := degreeFourExternalReturnedCoreDirection
    lam w z restartFourC
  let csum := ∑ j : Fin 6, returned (Fin.castAdd 2 j)
  let wcore : Fin 6 → ℝ := fun i ↦ w (Fin.castAdd 2 i)
  let ycore : Fin 6 → ℝ := fun i ↦
    returned (Fin.castAdd 2 i) - csum * wcore i
  let W := restartFourExternalNormalizedReturnedCoreCurve d q a g
  let rawCurve := restartFourExternalUnnormalizedReturnedCoreCurve d q a g
  let curve := restartFourExternalReturnedCoreCoefficientCurve d q a g
  let c₀ := restartFourPhaseCoefficientBase a
  let partnerRaw : RestartFourPhaseCoefficientState → Fin 6 → ℝ :=
    fun c ↦ restartFourPhasePartnerRawWeight d q c.1
      (generalMonicPolynomial 4 c.2)
  let nextMap : (Fin 6 → ℝ) → Fin 6 → ℝ :=
    degreeFourUnnormalizedNextWeight (restartFourCoreRoot d q)
  have hwEmbed : restartFourEmbedCoreWeight wcore = w := by
    funext i
    fin_cases i <;> rfl
  have hwcore : wcore = restartFourWeightP d q a := by
    funext i
    fin_cases i <;> rfl
  have hW : HasDerivAt W ycore 0 := by
    simpa only [lam, w, z, returned, csum, wcore, ycore, W] using
      hasDerivAt_restartFourExternalNormalizedReturnedCoreCurve_of_regular
        (g := g) hfactor hcore hdetP hdetQ hdetRaw
  have hWzero : W 0 = wcore := by
    have hz :=
      restartFourExternalNormalizedReturnedCoreCurve_zero_of_regular
        (g := g) hfactor hcore hdetP hdetQ hdetRaw
    simpa only [W, hwcore] using hz
  obtain ⟨v, hcurve, _hpJet⟩ :=
    hasDerivAt_restartFourExternalReturnedCoreCoefficientCurve
      (g := g) hfactor hcore hdetP hdetQ hdetRaw
  have hcurveZero : curve 0 = c₀ := by
    simpa only [curve, c₀] using
      restartFourExternalReturnedCoreCoefficientCurve_zero_of_regular
        (g := g) hfactor hcore hdetP hdetQ hdetRaw
  have hdetCore :
      (finiteMomentGram 4 (restartFourCoreRoot d q) wcore).det ≠ 0 := by
    rw [← restartFour_finiteMomentGram_embedCoreWeight, hwEmbed]
    exact hdetP
  have hdetNextCore :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (nextMap wcore)).det ≠ 0 := by
    rw [← restartFour_finiteMomentGram_embedCoreWeight]
    change (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbedCoreWeight
        (degreeFourUnnormalizedNextWeight (restartFourCoreRoot d q)
          wcore))).det ≠ 0
    rw [restartFour_degreeFourUnnormalizedNextWeight_embedCoreWeight,
      hwEmbed]
    exact hdetRaw
  have hdetQCore :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0 := by
    rw [← restartFour_finiteMomentGram_embedCoreWeight]
    have hqEmbed : restartFourEmbedCoreWeight (restartFourWeightQ d q a) =
        restartFourEmbeddedWeightQ d q a := by
      funext i
      fin_cases i <;> rfl
    rw [hqEmbed]
    exact hdetQ
  have hpartnerRawAnalytic : AnalyticAt ℝ partnerRaw c₀ := by
    simpa only [partnerRaw, c₀] using
      restartFourPhasePartnerRawWeight_analyticAt_base
        (d := d) (q := q) (a := a) hfactor hcore
  have hpartnerRawBase : partnerRaw c₀ = restartFourWeightQ d q a := by
    change restartFourPhasePartnerRawWeight d q a
      (generalMonicPolynomial 4 (restartFourPhaseCoefficientBase a).2) =
        restartFourWeightQ d q a
    rw [restartFourPhaseCoefficientBase_polynomial]
    exact restartFourPhasePartnerRawWeight_P_eq_weightQ hfactor hcore
  have hpartnerRawCurveContinuous :
      ContinuousAt (fun s ↦ partnerRaw (curve s)) 0 :=
    hpartnerRawAnalytic.continuousAt.comp_of_eq
      hcurve.continuousAt hcurveZero
  have hpartnerDetContinuous : ContinuousAt
      (fun s ↦ (finiteMomentGram 4 (restartFourCoreRoot d q)
        (partnerRaw (curve s))).det) 0 := by
    have hout : ContinuousAt
        (fun x : Fin 6 → ℝ ↦
          (finiteMomentGram 4 (restartFourCoreRoot d q) x).det)
        (partnerRaw (curve 0)) :=
      (contDiff_finiteMomentGram_det 4
        (restartFourCoreRoot d q)).continuous.continuousAt
    change ContinuousAt
      ((fun x : Fin 6 → ℝ ↦
          (finiteMomentGram 4 (restartFourCoreRoot d q) x).det) ∘
        (fun s ↦ partnerRaw (curve s))) 0
    exact ContinuousAt.comp
      (f := fun s : ℝ ↦ partnerRaw (curve s))
      (x := (0 : ℝ))
      (g := fun x : Fin 6 → ℝ ↦
        (finiteMomentGram 4 (restartFourCoreRoot d q) x).det)
      hout hpartnerRawCurveContinuous
  have hpartnerDetZero :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (partnerRaw (curve 0))).det ≠ 0 := by
    rw [hcurveZero, hpartnerRawBase]
    exact hdetQCore
  have hpartnerDetEventually : ∀ᶠ s in nhds (0 : ℝ),
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (partnerRaw (curve s))).det ≠ 0 :=
    hpartnerDetContinuous.eventually_ne hpartnerDetZero
  have hnextAnalytic : AnalyticAt ℝ nextMap wcore := by
    apply AnalyticAt.pi
    intro i
    have hproj : AnalyticAt ℝ (fun x : Fin 6 → ℝ ↦ x i) wcore :=
      (ContinuousLinearMap.proj (R := ℝ) i).analyticAt wcore
    exact hproj.mul ((analyticAt_canonicalMonicPolynomial_eval 4
      (restartFourCoreRoot d q) hdetCore
      (restartFourCoreRoot d q i)).pow 2)
  have hnextCurveContinuous : ContinuousAt (fun s ↦ nextMap (W s)) 0 :=
    hnextAnalytic.continuousAt.comp_of_eq hW.continuousAt hWzero
  have hnextDetContinuous : ContinuousAt
      (fun s ↦ (finiteMomentGram 4 (restartFourCoreRoot d q)
        (nextMap (W s))).det) 0 := by
    have hout : ContinuousAt
        (fun x : Fin 6 → ℝ ↦
          (finiteMomentGram 4 (restartFourCoreRoot d q) x).det)
        (nextMap (W 0)) :=
      (contDiff_finiteMomentGram_det 4
        (restartFourCoreRoot d q)).continuous.continuousAt
    change ContinuousAt
      ((fun x : Fin 6 → ℝ ↦
          (finiteMomentGram 4 (restartFourCoreRoot d q) x).det) ∘
        (fun s ↦ nextMap (W s))) 0
    exact ContinuousAt.comp
      (f := fun s : ℝ ↦ nextMap (W s))
      (x := (0 : ℝ))
      (g := fun x : Fin 6 → ℝ ↦
        (finiteMomentGram 4 (restartFourCoreRoot d q) x).det)
      hout hnextCurveContinuous
  have hnextDetZero :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (nextMap (W 0))).det ≠ 0 := by
    rw [hWzero]
    exact hdetNextCore
  have hnextDetEventually : ∀ᶠ s in nhds (0 : ℝ),
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (nextMap (W s))).det ≠ 0 :=
    hnextDetContinuous.eventually_ne hnextDetZero
  have hraw : HasDerivAt rawCurve
      (fun i ↦ returned (Fin.castAdd 2 i) - w (Fin.castAdd 2 i)) 0 := by
    simpa only [lam, w, z, returned, rawCurve] using
      hasDerivAt_restartFourExternalUnnormalizedReturnedCoreCurve_of_regular
        (g := g) hfactor hcore hdetP hdetQ hdetRaw
  have hrawZero : rawCurve 0 = wcore := by
    simpa only [rawCurve, w, wcore] using
      restartFourExternalUnnormalizedReturnedCoreCurve_zero_of_regular
        (g := g) hfactor hcore hdetP hdetQ hdetRaw
  have hrawSumContinuous : ContinuousAt (fun s ↦ ∑ i, rawCurve s i) 0 := by
    have hcoord (i : Fin 6) : HasDerivAt
        (fun s ↦ rawCurve s i)
        (returned (Fin.castAdd 2 i) - w (Fin.castAdd 2 i)) 0 := by
      have hi := hasFDerivAt_pi'.1 hraw.hasFDerivAt i
      simpa using hi.hasDerivAt
    exact (HasDerivAt.sum (u := (Finset.univ : Finset (Fin 6)))
      (fun i _ ↦ hcoord i)).continuousAt
  have hrawSumZero : (∑ i, rawCurve 0 i) = 1 := by
    rw [hrawZero, hwcore]
    exact restartFourWeightP_sum_eq_one hcore
  have hrawSumEventually : ∀ᶠ s in nhds (0 : ℝ),
      (∑ i, rawCurve s i) ≠ 0 :=
    hrawSumContinuous.eventually_ne (by simpa [hrawSumZero])
  have hsumEventually : ∀ᶠ s in nhds (0 : ℝ), ∑ i, W s i = 1 := by
    filter_upwards [hrawSumEventually] with s hs
    change (∑ i : Fin 6,
      rawCurve s i / ∑ j : Fin 6, rawCurve s j) = 1
    calc
      (∑ i : Fin 6, rawCurve s i / ∑ j : Fin 6, rawCurve s j) =
          (∑ i : Fin 6, rawCurve s i) /
            ∑ j : Fin 6, rawCurve s j := by rw [Finset.sum_div]
      _ = 1 := div_self hs
  have hchart :=
    eventually_restartFourExternalReturnedCoreCoefficientCurve_toWeight
      (g := g) hfactor hcore hdetP hdetQ hdetRaw
  filter_upwards [hchart, hsumEventually, hpartnerDetEventually,
    hnextDetEventually] with s hchartS hsum hpartnerDet hnextDet
  have hchartSW : restartFourPhaseCoefficientChartToWeight d q (curve s) =
      W s := by
    simpa only [curve, W] using hchartS
  have hA : generalMonicPolynomial 4 (curve s).2 =
      canonicalMonicPolynomial 4 (restartFourCoreRoot d q)
        (restartFourPhaseCoefficientChartToWeight d q (curve s)) := by
    have hAWeight : generalMonicPolynomial 4 (curve s).2 =
        canonicalMonicPolynomial 4 (restartFourCoreRoot d q) (W s) := by
      rfl
    rwa [hchartSW]
  have hnormalizer : restartFourPhaseCoefficientNormalizer d q
      (curve s).1 (generalMonicPolynomial 4 (curve s).2) ≠ 0 := by
    intro hzero
    have hzeroSum :
        (∑ i : Fin 6,
          restartFourPhaseCoefficientChartToWeight d q (curve s) i) = 0 := by
      simp [restartFourPhaseCoefficientChartToWeight,
        restartFourPhaseCoefficientWeight, hzero]
    rw [hchartSW, hsum] at hzeroSum
    norm_num at hzeroSum
  have hpartnerDet' :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourPhasePartnerRawWeight d q (curve s).1
          (generalMonicPolynomial 4 (curve s).2))).det ≠ 0 := by
    simpa only [partnerRaw] using hpartnerDet
  have hnextDet' :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (degreeFourUnnormalizedNextWeight (restartFourCoreRoot d q)
          (restartFourPhaseCoefficientChartToWeight d q (curve s)))).det ≠ 0 := by
    rw [hchartSW]
    simpa only [nextMap] using hnextDet
  have heq := restartFourPhasePartnerLowerCoefficients_eq_nextWeight
    hA hnormalizer hpartnerDet' hnextDet'
  rw [hchartSW] at heq
  simpa only [curve, W] using heq

/-- The returned-core coefficient tangent and the derivative of its actual
phase partner are precisely the two selected Uvarov polynomial
jets. -/
theorem restartFourExternalReturnedCoefficientJets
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
    ∃ v : RestartFourPhaseCoefficientState,
      HasDerivAt
          (restartFourExternalReturnedCoreCoefficientCurve d q a g) v 0 ∧
        restartFourLowerVariationPolynomial v.2 =
          restartFourReturnedCoreExternalJetAt d q a g ∧
        restartFourLowerVariationPolynomial
            ((fderiv ℝ (restartFourPhasePartnerLowerCoefficients d q)
              (restartFourPhaseCoefficientBase a)) v) =
          restartFourReturnedPartnerExternalJetAt d q a g := by
  let lam := restartFourSelectedSpectrum d q
  let w := restartFourEmbeddedWeightP d q a
  let z := degreeFourExternalInsertionDirection w
    (restartFourSelectedExternalIndex g)
  let returned := degreeFourExternalReturnedCoreDirection
    lam w z restartFourC
  let csum := ∑ j : Fin 6, returned (Fin.castAdd 2 j)
  let wcore : Fin 6 → ℝ := fun i ↦ w (Fin.castAdd 2 i)
  let ycore : Fin 6 → ℝ := fun i ↦
    returned (Fin.castAdd 2 i) - csum * wcore i
  let W := restartFourExternalNormalizedReturnedCoreCurve d q a g
  let curve := restartFourExternalReturnedCoreCoefficientCurve d q a g
  let c₀ := restartFourPhaseCoefficientBase a
  let bcoeff := restartFourPhasePartnerLowerCoefficients d q
  let nextMap : (Fin 6 → ℝ) → Fin 6 → ℝ :=
    degreeFourUnnormalizedNextWeight (restartFourCoreRoot d q)
  let nuCore := nextMap wcore
  let yNuCore := degreeFourUnnormalizedNextWeightVariation
    (restartFourCoreRoot d q) wcore ycore
  let coeffNext : (Fin 6 → ℝ) → (Fin 4 → ℝ) :=
    generalMonicCoefficients 4 (restartFourCoreRoot d q)
  obtain ⟨v, hcurve, hpJet⟩ :=
    hasDerivAt_restartFourExternalReturnedCoreCoefficientCurve
      (g := g) hfactor hcore hdetP hdetQ hdetRaw
  have hwEmbed : restartFourEmbedCoreWeight wcore = w := by
    funext i
    fin_cases i <;> rfl
  have hwcore : wcore = restartFourWeightP d q a := by
    funext i
    fin_cases i <;> rfl
  have hW : HasDerivAt W ycore 0 := by
    simpa only [lam, w, z, returned, csum, wcore, ycore, W] using
      hasDerivAt_restartFourExternalNormalizedReturnedCoreCurve_of_regular
        (g := g) hfactor hcore hdetP hdetQ hdetRaw
  have hWzero : W 0 = wcore := by
    have hz :=
      restartFourExternalNormalizedReturnedCoreCurve_zero_of_regular
        (g := g) hfactor hcore hdetP hdetQ hdetRaw
    simpa only [W, hwcore] using hz
  have hcurveZero : curve 0 = c₀ := by
    simpa only [curve, c₀] using
      restartFourExternalReturnedCoreCoefficientCurve_zero_of_regular
        (g := g) hfactor hcore hdetP hdetQ hdetRaw
  have hdetCore :
      (finiteMomentGram 4 (restartFourCoreRoot d q) wcore).det ≠ 0 := by
    rw [← restartFour_finiteMomentGram_embedCoreWeight, hwEmbed]
    exact hdetP
  have hdetNextCore :
      (finiteMomentGram 4 (restartFourCoreRoot d q) nuCore).det ≠ 0 := by
    rw [← restartFour_finiteMomentGram_embedCoreWeight]
    change (finiteMomentGram 4 (restartFourSelectedSpectrum d q)
      (restartFourEmbedCoreWeight
        (degreeFourUnnormalizedNextWeight (restartFourCoreRoot d q)
          wcore))).det ≠ 0
    rw [restartFour_degreeFourUnnormalizedNextWeight_embedCoreWeight,
      hwEmbed]
    exact hdetRaw
  have hdetQCore :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0 := by
    rw [← restartFour_finiteMomentGram_embedCoreWeight]
    have hqEmbed : restartFourEmbedCoreWeight (restartFourWeightQ d q a) =
        restartFourEmbeddedWeightQ d q a := by
      funext i
      fin_cases i <;> rfl
    rw [hqEmbed]
    exact hdetQ
  let db := (fderiv ℝ bcoeff c₀) v
  have hbAnalytic : AnalyticAt ℝ bcoeff c₀ := by
    simpa only [bcoeff, c₀] using
      restartFourPhasePartnerLowerCoefficients_analyticAt_base
        (d := d) (q := q) (a := a) hfactor hcore hdetQCore
  have hbCurve : HasDerivAt (fun s ↦ bcoeff (curve s)) db 0 := by
    have ht := hbAnalytic.differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hcurve hcurveZero.symm
    change HasDerivAt (bcoeff ∘ curve) db 0
    simpa only [db] using ht
  have hnextAnalytic : AnalyticAt ℝ nextMap wcore := by
    apply AnalyticAt.pi
    intro i
    have hproj : AnalyticAt ℝ (fun x : Fin 6 → ℝ ↦ x i) wcore :=
      (ContinuousLinearMap.proj (R := ℝ) i).analyticAt wcore
    exact hproj.mul ((analyticAt_canonicalMonicPolynomial_eval 4
      (restartFourCoreRoot d q) hdetCore
      (restartFourCoreRoot d q i)).pow 2)
  let dnext := (fderiv ℝ nextMap wcore) ycore
  have hnextW : HasDerivAt (fun s ↦ nextMap (W s)) dnext 0 := by
    have ht := hnextAnalytic.differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hW hWzero.symm
    change HasDerivAt (nextMap ∘ W) dnext 0
    simpa only [dnext] using ht
  let line : ℝ → Fin 6 → ℝ := fun s i ↦ wcore i + s * ycore i
  have hline : HasDerivAt line ycore 0 := by
    apply hasDerivAt_pi.2
    intro i
    simpa [line] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (ycore i)).const_add (wcore i)
  have hnextLineAbstract : HasDerivAt (fun s ↦ nextMap (line s)) dnext 0 := by
    have ht := hnextAnalytic.differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hline (by simp [line])
    change HasDerivAt (nextMap ∘ line) dnext 0
    simpa only [dnext] using ht
  have hnextLineExplicit : HasDerivAt (fun s ↦ nextMap (line s))
      yNuCore 0 := by
    simpa only [nextMap, line, yNuCore] using
      (hasDerivAt_degreeFourUnnormalizedNextWeight_affineLine
        (lam := restartFourCoreRoot d q) (w := wcore) (z := ycore)
        hdetCore)
  have hdnext : dnext = yNuCore :=
    hnextLineAbstract.unique hnextLineExplicit
  have hnextW' : HasDerivAt (fun s ↦ nextMap (W s)) yNuCore 0 :=
    hnextW.congr_deriv hdnext
  let qcoeff := (fderiv ℝ coeffNext nuCore) yNuCore
  have hcoeffAnalytic : AnalyticAt ℝ coeffNext nuCore := by
    simpa only [coeffNext] using
      analyticAt_generalMonicCoefficients 4
        (restartFourCoreRoot d q) hdetNextCore
  have hcoeffCurve : HasDerivAt
      (fun s ↦ coeffNext (nextMap (W s))) qcoeff 0 := by
    have ht := hcoeffAnalytic.differentiableAt.hasFDerivAt
      |>.comp_hasDerivAt_of_eq 0 hnextW' (by rw [hWzero])
    change HasDerivAt (coeffNext ∘ fun s ↦ nextMap (W s)) qcoeff 0
    simpa only [qcoeff] using ht
  have hevent :=
    eventually_restartFourExternalPartnerLowerCoefficients_eq_nextWeight
      (g := g) hfactor hcore hdetP hdetQ hdetRaw
  have hdb : db = qcoeff := by
    have hevent' : (fun s ↦ bcoeff (curve s)) =ᶠ[nhds 0]
        fun s ↦ coeffNext (nextMap (W s)) := by
      simpa only [bcoeff, curve, coeffNext, nextMap, W] using hevent
    exact (hbCurve.congr_of_eventuallyEq hevent'.symm).unique hcoeffCurve
  refine ⟨v, hcurve, hpJet, ?_⟩
  change restartFourLowerVariationPolynomial db =
    restartFourReturnedPartnerExternalJetAt d q a g
  calc
    restartFourLowerVariationPolynomial db =
        degreeFourMonicVariation (restartFourCoreRoot d q)
          nuCore yNuCore := by
      unfold restartFourLowerVariationPolynomial degreeFourMonicVariation
      rw [hdb]
    _ = restartFourReturnedPartnerExternalJetAt d q a g := by
      simpa only [lam, w, z, returned, csum, wcore, ycore, nextMap,
        nuCore, yNuCore] using
        (restartFour_normalizedReturnedPartnerVariation_eq_externalJetAt
          (d := d) (q := q) (a := a) (g := g) hdetP hdetRaw)

/-- The complete non-root phase-coordinate column of the external
insertion is the named normal/tangent source vector. -/
theorem restartFourExternalReturnedPhaseCoordinateJet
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
        (restartFourEmbeddedWeightP d q a))).det ≠ 0)
    (hPa : restartFourP.eval a ≠ 0)
    (hQa : (restartFourQ q).eval a ≠ 0)
    (hxa : ∀ i : Fin 6, restartFourCoreRoot d q i ≠ a)
    (hplus : IsOrderedEightRootFactorization
      (restartFourFplus q) (d.plusRoots q))
    (hconstruction : IsRestartFourTangentConstruction d q a g) :
    ∃ v : RestartFourPhaseCoefficientState,
      HasDerivAt
          (restartFourExternalReturnedCoreCoefficientCurve d q a g) v 0 ∧
        ((fderiv ℝ (restartFourPhaseCoordinateMap d q)
          (restartFourPhaseCoefficientBase a)) v).2 =
          ![restartFourNormalCoeff d q a g,
            d.tangent q a g 0, d.tangent q a g 1,
            d.tangent q a g 2] := by
  obtain ⟨v, hcurve, hpJet, hqJet⟩ :=
    restartFourExternalReturnedCoefficientJets
      (g := g) hfactor hcore hdetP hdetQ hdetRaw
  have hdetQCore :
      (finiteMomentGram 4 (restartFourCoreRoot d q)
        (restartFourWeightQ d q a)).det ≠ 0 := by
    rw [← restartFour_finiteMomentGram_embedCoreWeight]
    have hqEmbed : restartFourEmbedCoreWeight (restartFourWeightQ d q a) =
        restartFourEmbeddedWeightQ d q a := by
      funext i
      fin_cases i <;> rfl
    rw [hqEmbed]
    exact hdetQ
  have hcoords := restartFourPhaseCoordinateMap_fderiv_factorCoordinates
    hfactor hcore hdetQCore v
  dsimp only at hcoords
  rw [hpJet, hqJet] at hcoords
  have hidentity := restartFourReturnedExternalJetAt_factorIdentity
    (g := g) hfactor hcore hdetP hdetQ hdetRaw hPa hQa hxa hplus
      hconstruction
  have hnamed := restartFourReturnedExternalJetAt_factorCoordinates hidentity
  refine ⟨v, hcurve, ?_⟩
  rw [hcoords, hnamed.1, hnamed.2]

end

end ProofProject
