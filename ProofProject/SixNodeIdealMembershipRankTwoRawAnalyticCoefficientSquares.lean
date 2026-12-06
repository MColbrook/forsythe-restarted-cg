module

public import ProofProject.AnalyticPairSubmersionSquareDivision
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnRankBridge
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnIdealMembershipPointwiseGermAdapter
public import ProofProject.SixNodeTwoFaceCubicGcdFourLineCoefficientSquare
public import ProofProject.SixNodeIdealMembershipCurrentEnergyCorrectedJet
public import ProofProject.SixNodeTwoFacePSignedStateChart

@[expose] public section


/-!
# Raw analytic coefficient squares on the rank-two strata

When the factorisation normal has rank two, the two coefficients of the
actual affine normal are analytic local coordinates transverse to the fixed
sheet. The collision-safe corner jets therefore put both coefficient
increments in the ordinary square of that two-generated analytic ideal.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators

set_option maxHeartbeats 9000000

private theorem
    fderiv_sixNodeSignedEndpointLowerRawFactorNormalCoefficient_apply_retained
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (j : Fin 2)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) :
    fderiv ℝ
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficient
          lam base gamma beta pivot j) 0
        (((v, 0), 0) :
          SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta) =
      sixNodeBoundaryRetainedNormalCoefficientMap
        lam base gamma beta v j := by
  let Ret := sixNodeSignedEndpointRetainedTangent gamma beta
  let Raw := SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta
  let Chart := SixNodeSignedEndpointWeightChartSpace gamma beta
  let packL : Raw →L[ℝ] Chart :=
    (ContinuousLinearEquiv.prodAssoc ℝ Ret ℝ ℝ).toContinuousLinearMap
  let W : Chart → Fin 6 → ℝ :=
    sixNodeSignedEndpointWeight base gamma beta pivot
  let outer : (Fin 6 → ℝ) → ℝ := fun w ↦
    (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ)
  have hpack0 : packL 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    rfl
  have hW : HasFDerivAt (W ∘ packL)
      ((sixNodeTwoFaceWeightFDeriv gamma beta).comp packL) 0 := by
    have hweightAt : HasFDerivAt W
        (sixNodeTwoFaceWeightFDeriv gamma beta) (packL 0) := by
      rw [hpack0]
      exact hasFDerivAt_sixNodeSignedEndpointWeight_origin
        base gamma beta pivot
    have h := hweightAt.comp 0 packL.hasFDerivAt
    simpa only [W, hpack0] using h
  have hW0 : (W ∘ packL) 0 = base := by
    simp only [Function.comp_apply, hpack0, W]
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have houter : HasFDerivAt outer (fderiv ℝ outer base) base :=
    (analyticAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j).differentiableAt.hasFDerivAt
  have hcomp : HasFDerivAt (outer ∘ (W ∘ packL))
      ((fderiv ℝ outer base).comp
        ((sixNodeTwoFaceWeightFDeriv gamma beta).comp packL)) 0 := by
    have houterAt : HasFDerivAt outer (fderiv ℝ outer base)
        ((W ∘ packL) 0) := by
      rw [hW0]
      exact houter
    exact houterAt.comp 0 hW
  have heq : outer ∘ (W ∘ packL) =
      sixNodeSignedEndpointLowerRawFactorNormalCoefficient
        lam base gamma beta pivot j := by
    funext p
    rfl
  rw [← heq, hcomp.fderiv]
  rfl

private theorem
    surjective_lowerRawFactorNormalCoefficientDerivative_of_retained
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (hsurj : Function.Surjective
      (sixNodeBoundaryRetainedNormalCoefficientMap
        lam base gamma beta)) :
    Function.Surjective
      ((fderiv ℝ
          (sixNodeSignedEndpointLowerRawFactorNormalCoefficient
            lam base gamma beta pivot 1) 0).prod
        (fderiv ℝ
          (sixNodeSignedEndpointLowerRawFactorNormalCoefficient
            lam base gamma beta pivot 0) 0)) := by
  rintro ⟨s, z⟩
  obtain ⟨v, hv⟩ := hsurj ![z, s]
  refine ⟨(((v, 0), 0) :
      SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta), ?_⟩
  apply Prod.ext
  · change fderiv ℝ
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficient
          lam base gamma beta pivot 1) 0 (((v, 0), 0)) = s
    rw [fderiv_sixNodeSignedEndpointLowerRawFactorNormalCoefficient_apply_retained
      (pivot := pivot) hlam hdet henergy hdetNext 1 v]
    simpa using congrFun hv 1
  · change fderiv ℝ
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficient
          lam base gamma beta pivot 0) 0 (((v, 0), 0)) = z
    rw [fderiv_sixNodeSignedEndpointLowerRawFactorNormalCoefficient_apply_retained
      (pivot := pivot) hlam hdet henergy hdetNext 0 v]
    simpa using congrFun hv 0

theorem eventually_lowerRaw_scalar_zeroJet_of_factorNormal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (G : SixNodeSignedEndpointWeightChartSpace gamma beta →
      (Fin 2 → ℝ))
    (hcorner : ∀ᶠ q in nhds
        (sixNodeSignedEndpointWeightChartOrigin gamma beta),
      sixNodeExplicitFactorNormal lam
          (sixNodeSignedEndpointWeight base gamma beta pivot q) = 0 →
        G q = 0 ∧ HasFDerivAt G
          (0 : SixNodeSignedEndpointWeightChartSpace gamma beta →L[ℝ]
            (Fin 2 → ℝ)) q)
    (j : Fin 2) :
    let pack := sixNodeSignedEndpointLowerRawColonPack
      (gamma := gamma) (beta := beta)
    let normal0 := sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      lam base gamma beta pivot 0
    let normal1 := sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      lam base gamma beta pivot 1
    ∀ᶠ p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta in nhds 0,
      normal0 p = 0 → normal1 p = 0 →
        G (pack p) j = 0 ∧ HasFDerivAt
          (fun x ↦ G (pack x) j)
          (0 : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta →L[ℝ]
            ℝ) p := by
  dsimp only
  let Ret := sixNodeSignedEndpointRetainedTangent gamma beta
  let Raw := SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta
  let Chart := SixNodeSignedEndpointWeightChartSpace gamma beta
  let packL : Raw →L[ℝ] Chart :=
    (ContinuousLinearEquiv.prodAssoc ℝ Ret ℝ ℝ).toContinuousLinearMap
  let pack : Raw → Chart := sixNodeSignedEndpointLowerRawColonPack
  have hpackEq : pack = packL := by
    funext p
    rfl
  have hpack0 : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    rfl
  have hpackT : Tendsto pack (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    have hpackL0 : packL 0 =
        sixNodeSignedEndpointWeightChartOrigin gamma beta := by
      rw [← hpackEq]
      exact hpack0
    have ht : Tendsto (packL : Raw → Chart) (nhds (0 : Raw))
        (nhds (packL 0)) := packL.continuous.continuousAt.tendsto
    rw [hpackL0] at ht
    rw [hpackEq]
    exact ht
  have hregular := hpackT.eventually
    (eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hdet henergy hdetNext henergyNext)
  have hcornerRaw := hpackT.eventually hcorner
  filter_upwards [hregular, hcornerRaw] with p hp hcp
  intro hu0 hu1
  let w := sixNodeSignedEndpointWeight base gamma beta pivot (pack p)
  let U := sixNodeExplicitFactorNormal lam w
  have hdegree : U.natDegree ≤ 1 :=
    sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have hcoeff0 : U.coeff 0 = 0 := by
    change U.coeff ((0 : Fin 2) : ℕ) = 0 at hu0
    simpa using hu0
  have hcoeff1 : U.coeff 1 = 0 := by
    change U.coeff ((1 : Fin 2) : ℕ) = 0 at hu1
    simpa using hu1
  have hUzero : U = 0 := by
    apply Polynomial.funext
    intro t
    rw [affinePolynomial_eval_eq_coefficients hdegree]
    simp [hcoeff0, hcoeff1]
  obtain ⟨hGzero, hGderiv⟩ := hcp hUzero
  have hpackDeriv : HasFDerivAt pack packL p := by
    rw [hpackEq]
    exact packL.hasFDerivAt
  have hvecComp := hGderiv.comp p hpackDeriv
  have hvec : HasFDerivAt (G ∘ pack)
      (0 : Raw →L[ℝ] (Fin 2 → ℝ)) p := by
    simpa only [ContinuousLinearMap.zero_comp] using hvecComp
  have hscalar : HasFDerivAt (fun x : Raw ↦ G (pack x) j)
      (0 : Raw →L[ℝ] ℝ) p := by
    have hdiff : DifferentiableAt ℝ (fun x : Raw ↦ G (pack x) j) p :=
      (differentiableAt_pi.mp hvec.differentiableAt) j
    have hzero : fderiv ℝ (fun x : Raw ↦ G (pack x) j) p =
        (0 : Raw →L[ℝ] ℝ) := by
      change fderiv ℝ (fun x : Raw ↦ (G ∘ pack) x j) p = 0
      rw [fderiv_apply hvec.differentiableAt j, hvec.fderiv,
        ContinuousLinearMap.comp_zero]
    rw [← hzero]
    exact hdiff.hasFDerivAt
  constructor
  · rw [hGzero]
    rfl
  · exact hscalar

/-- On every rank-two factorisation-normal stratum, all four actual
scalar coefficient increments lie in the ordinary square of the
actual affine-normal coefficient ideal. -/
theorem sixNodeSignedEndpointLowerRawIdealMembershipAnalyticCoefficientSquares_of_factorizationNormalRankTwo
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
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
    (horder : lam gamma < lam beta)
    (hNrank : Module.finrank ℝ
      (LinearMap.range
        (sixNodeCubicFactorizationNormalMap
          (sixNodeCanonicalCubic lam base)
          (sixNodeCanonicalCubic lam
            (threeStepWeightMap lam base)))) = 2) :
    (∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawFactorNormalCoefficientIncrementGerm
            (gamma := gamma) (beta := beta) (pivot := pivot)
              hlam hdet henergy hdetNext henergyNext hfixed j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2) ∧
      (∀ j : Fin 2,
        sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm
              (gamma := gamma) (beta := beta) (pivot := pivot)
                hlam hdet henergy hdetNext henergyNext hfixed j +
          sixNodeSignedEndpointLowerRawIdealMembershipQuadraticCorrectionGerm
            (pivot := pivot) hlam hdet henergy hdetNext j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2) := by
  let Raw := SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta
  let Chart := SixNodeSignedEndpointWeightChartSpace gamma beta
  let pack : Raw → Chart := sixNodeSignedEndpointLowerRawColonPack
  let normalZ : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      lam base gamma beta pivot 0
  let normalS : Raw → ℝ :=
    sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      lam base gamma beta pivot 1
  have hnormalZ : AnalyticAt ℝ normalZ 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      (pivot := pivot) hlam hdet henergy hdetNext 0
  have hnormalS : AnalyticAt ℝ normalS 0 :=
    analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      (pivot := pivot) hlam hdet henergy hdetNext 1
  have hKbase : sixNodeExplicitRecoveredQuadratic lam base =
      (Polynomial.X - Polynomial.C (lam gamma)) *
        (Polynomial.X - Polynomial.C (lam beta)) :=
    sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hUbase : sixNodeExplicitFactorNormal lam base = 0 :=
    sixNodeExplicitFactorNormal_eq_zero_of_fixedSheet_and_rootPair
      hfixed hKbase
  have hweight0 : sixNodeSignedEndpointWeight base gamma beta pivot
      (pack 0) = base := by
    change sixNodeSignedEndpointWeight base gamma beta pivot
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) = base
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hnormalZ0 : normalZ 0 = 0 := by
    change (sixNodeExplicitFactorNormal lam
      (sixNodeSignedEndpointWeight base gamma beta pivot (pack 0))).coeff 0 = 0
    rw [hweight0, hUbase]
    rfl
  have hnormalS0 : normalS 0 = 0 := by
    change (sixNodeExplicitFactorNormal lam
      (sixNodeSignedEndpointWeight base gamma beta pivot (pack 0))).coeff 1 = 0
    rw [hweight0, hUbase]
    rfl
  have hretainedSurj : Function.Surjective
      (sixNodeBoundaryRetainedNormalCoefficientMap
        lam base gamma beta) :=
    sixNodeBoundaryRetainedNormalCoefficientMap_surjective_of_factorizationNormalRankTwo
      hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext hsum hfixed hNrank
  have hnormalSurj : Function.Surjective
      ((fderiv ℝ normalS 0).prod (fderiv ℝ normalZ 0)) := by
    simpa only [normalS, normalZ] using
      (surjective_lowerRawFactorNormalCoefficientDerivative_of_retained
        (pivot := pivot) hlam hdet henergy hdetNext hretainedSurj)
  let factorVector : Chart → (Fin 2 → ℝ) := fun q j ↦
    (sixNodeExplicitFactorNormal lam
        (threeStepWeightReturn lam
          (sixNodeSignedEndpointWeight base gamma beta pivot q))).coeff
          (j : ℕ) -
      (sixNodeExplicitFactorNormal lam
        (sixNodeSignedEndpointWeight base gamma beta pivot q)).coeff (j : ℕ)
  have hfactorCorner :=
    eventually_sixNodeSignedEndpointFactorNormalCoefficientIncrement_cornerJets
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hlam hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum
          hdet henergy hdetNext henergyNext
  have hfactorZero (j : Fin 2) : ∀ᶠ p : Raw in nhds 0,
      normalS p = 0 → normalZ p = 0 →
        (sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
              lam base gamma beta pivot j p -
          sixNodeSignedEndpointLowerRawFactorNormalCoefficient
            lam base gamma beta pivot j p) = 0 ∧
        HasFDerivAt
          (fun x : Raw ↦
            sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
                  lam base gamma beta pivot j x -
              sixNodeSignedEndpointLowerRawFactorNormalCoefficient
                lam base gamma beta pivot j x)
          (0 : Raw →L[ℝ] ℝ) p := by
    have hraw := eventually_lowerRaw_scalar_zeroJet_of_factorNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext
        factorVector hfactorCorner j
    filter_upwards [hraw] with p hp
    intro hs hz
    have hj := hp hz hs
    simpa only [normalS, normalZ, factorVector, pack,
      sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient,
      sixNodeSignedEndpointLowerRawFactorNormalCoefficient,
      sixNodeSignedEndpointLowerRawColonPack] using hj
  let correctedVector : Chart → (Fin 2 → ℝ) := fun q ↦
    sixNodeIdealMembershipWeightCorrectedQuadraticCoefficientIncrement lam
      (sixNodeSignedEndpointWeight base gamma beta pivot q)
  have hcorrectedCorner :=
    eventually_sixNodeSignedEndpointIdealMembershipCorrectedQuadraticCoefficientIncrement_cornerJets
      (gamma := gamma) (beta := beta) (pivot := pivot)
        hlam hgb hbaseGamma hbaseBeta horder hsum hdet henergy
          hdetNext henergyNext
  have hcorrectedZero (j : Fin 2) : ∀ᶠ p : Raw in nhds 0,
      normalS p = 0 → normalZ p = 0 →
        sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
          lam base gamma beta pivot p j = 0 ∧
        HasFDerivAt
          (fun x : Raw ↦
            sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
              lam base gamma beta pivot x j)
          (0 : Raw →L[ℝ] ℝ) p := by
    have hraw := eventually_lowerRaw_scalar_zeroJet_of_factorNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext
        correctedVector hcorrectedCorner j
    filter_upwards [hraw] with p hp
    intro hs hz
    have hj := hp hz hs
    simpa only [normalS, normalZ, correctedVector, pack,
      sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement,
      sixNodeIdealMembershipWeightCorrectedQuadraticCoefficientIncrement,
      sixNodeIdealMembershipWeightFactorRemainderCoefficients,
      sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient,
      sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient,
      sixNodeSignedEndpointReturnedQuadraticCoefficients,
      sixNodeSignedEndpointCurrentQuadraticCoefficients,
      sixNodeExplicitRecoveredQuadraticCoefficients,
      sixNodeSignedEndpointLowerRawCurrentEnergy,
      sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients,
      sixNodeSignedEndpointLowerRawColonPack, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] using hj
  have factorMembership (j : Fin 2) : AnalyticPairSquareMembershipAt
      (fun p : Raw ↦
        sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
              lam base gamma beta pivot j p -
          sixNodeSignedEndpointLowerRawFactorNormalCoefficient
            lam base gamma beta pivot j p)
      normalZ normalS 0 := by
    apply analyticPairSquareMembershipAt_of_pair_submersion
      hnormalS hnormalZ hnormalS0 hnormalZ0 hnormalSurj
    · exact
        (analyticAt_sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
          (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed j).sub
          (analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
            (pivot := pivot) hlam hdet henergy hdetNext j)
    · exact hfactorZero j
  have correctedMembership (j : Fin 2) : AnalyticPairSquareMembershipAt
      (fun p : Raw ↦
        sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
          lam base gamma beta pivot p j)
      normalZ normalS 0 := by
    apply analyticPairSquareMembershipAt_of_pair_submersion
      hnormalS hnormalZ hnormalS0 hnormalZ0 hnormalSurj
    · exact analyticAt_pi_iff.mp
        (analyticAt_sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
          (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
            hdetNext henergyNext hfixed horder) j
    · exact hcorrectedZero j
  constructor
  · intro j
    rcases factorMembership j with ⟨hf, hz, hs, hmem⟩
    have hmem' : analyticGermOfFun 0
          (fun p : Raw ↦
            sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
                  lam base gamma beta pivot j p -
              sixNodeSignedEndpointLowerRawFactorNormalCoefficient
                lam base gamma beta pivot j p) hf ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2 := by
      simpa only [sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal,
        sixNodeSignedEndpointLowerRawFactorNormalCoefficientGerm,
        normalZ, normalS] using hmem
    have hgerm :=
      analyticGermOf_lowerRawFactorNormalCoefficientIncrement_eq
        (gamma := gamma) (beta := beta) (pivot := pivot)
          hlam hdet henergy hdetNext henergyNext hfixed j
    simpa only using (show _ from hgerm ▸ hmem')
  · intro j
    rcases correctedMembership j with ⟨hf, hz, hs, hmem⟩
    have hmem' : analyticGermOfFun 0
          (fun p : Raw ↦
            sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
              lam base gamma beta pivot p j) hf ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hlam hdet henergy hdetNext) ^ 2 := by
      simpa only [sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal,
        sixNodeSignedEndpointLowerRawFactorNormalCoefficientGerm,
        normalZ, normalS] using hmem
    have hgerm :=
      analyticGermOf_lowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement_eq
        (gamma := gamma) (beta := beta) (pivot := pivot)
          hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
            henergyNext hfixed horder j
    simpa only using (show _ from hgerm ▸ hmem')

end

end ProofProject
