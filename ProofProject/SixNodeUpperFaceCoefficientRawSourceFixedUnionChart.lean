module

public import ProofProject.SixNodeUpperFaceCoefficientRawSourceFaceJets

@[expose] public section


/-!
# Automatic fixed-union square for the upper source

The concrete one-deleted and doubly-deleted face calculations now provide
the three chart jets which remained explicit in the selected-source bridge.
This module transports those ambient jets through an arbitrary physical `(q,p,a,y)` chart and closes the fixed-union square.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 10000000
set_option maxRecDepth 10000

/-- The all-face jets automatically discharge the three explicit
branches of the selected-source chart theorem. -/
theorem
    analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientFixedUnion_of_lowerClearedIdealMembership_chart
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P]
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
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
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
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
    {phi : ((((P × ℝ) × ℝ) × ℝ) × ℝ) →
      SixNodeUpperFaceCoefficientConcreteChart gamma beta}
    {psi : SixNodeUpperFaceCoefficientConcreteChart gamma beta →
      ((((P × ℝ) × ℝ) × ℝ) × ℝ)}
    (hphi : AnalyticAt ℝ phi 0) (hphi_zero : phi 0 = 0)
    (hpsi : AnalyticAt ℝ psi 0) (hpsi_base : psi 0 = 0)
    (hright : ∀ᶠ x in nhds 0, phi (psi x) = x)
    (hpcoord : ∀ᶠ x in nhds 0, (phi x).1.2 = x.1.1.2)
    (hycoord : ∀ᶠ x in nhds 0, (phi x).2 = x.2)
    (hacoord : ∀ᶠ x in nhds 0,
      sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot (phi x) =
        x.1.2)
    (hqcoord : ∀ᶠ x in nhds 0,
      sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot (phi x) =
        x.1.1.1.2) :
    AnalyticPairSquareMembershipAt
      (sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot)
      (sixNodeUpperFaceCoefficientFixedLowerGenerator lam base gamma beta pivot)
      (sixNodeUpperFaceCoefficientFixedUpperGenerator lam base gamma beta pivot) 0 := by
  let X := ((((P × ℝ) × ℝ) × ℝ) × ℝ)
  let Raw := SixNodeUpperFaceCoefficientConcreteChart gamma beta
  let source : Raw → ℝ :=
    sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot
  have hraw :=
    analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientRawSourceDifference_of_lowerClearedIdealMembership
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta horder hU hKcleared
  have hsource : AnalyticAt ℝ source 0 := by
    simpa only [source] using hraw.1
  have hphiT : Tendsto phi (nhds (0 : X)) (nhds (0 : Raw)) := by
    simpa only [hphi_zero] using hphi.continuousAt.tendsto
  have hphiDiff : ∀ᶠ x in nhds (0 : X), DifferentiableAt ℝ phi x :=
    hphi.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hsourceDiff : ∀ᶠ x in nhds (0 : Raw),
      DifferentiableAt ℝ source x :=
    hsource.eventually_analyticAt.mono fun _ hx ↦ hx.differentiableAt
  have hPQ :=
    eventually_sixNodeUpperFaceCoefficientRawSourceDifference_zeroJets_on_pPhysicalQ
      (pivot := pivot) hlam hsum hdet henergy hdetNext henergyNext hfixed
        hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained horder hsource
  have hPY :=
    eventually_sixNodeUpperFaceCoefficientRawSourceDifference_zeroJets_on_pY
      (pivot := pivot) hlam hsum hdet henergy hdetNext henergyNext hgb hgp
        hbp hbaseGamma hbaseBeta horder hsource
  have hAY :=
    eventually_sixNodeUpperFaceCoefficientRawSourceDifference_zeroJets_on_physicalAY
      (pivot := pivot) hlam hsum hdet henergy hdetNext henergyNext hfixed
        hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained horder hsource
  let insertPQ : (P × ℝ) × ℝ → X := fun ya ↦
    ((((ya.1.1, 0), 0), ya.2), ya.1.2)
  let insertPY : (P × ℝ) × ℝ → X := fun qa ↦
    (((qa.1, 0), qa.2), 0)
  let insertAY : (P × ℝ) × ℝ → X := fun qp ↦
    (((qp.1, qp.2), 0), 0)
  have insertT (insert : (P × ℝ) × ℝ → X)
      (hinsert : ContinuousAt insert 0) (hzero : insert 0 = 0) :
      Tendsto insert (nhds 0) (nhds (0 : X)) := by
    simpa only [hzero] using hinsert.tendsto
  have hinsertPQ : Tendsto insertPQ (nhds 0) (nhds (0 : X)) := by
    apply insertT
    · dsimp only [insertPQ]
      fun_prop
    · rfl
  have hinsertPY : Tendsto insertPY (nhds 0) (nhds (0 : X)) := by
    apply insertT
    · dsimp only [insertPY]
      fun_prop
    · rfl
  have hinsertAY : Tendsto insertAY (nhds 0) (nhds (0 : X)) := by
    apply insertT
    · dsimp only [insertAY]
      fun_prop
    · rfl
  have pullJet
      (insert : (P × ℝ) × ℝ → X)
      (hinsert : Tendsto insert (nhds 0) (nhds (0 : X)))
      (hjet : ∀ᶠ u in nhds 0,
        source (phi (insert u)) = 0 ∧
          fderiv ℝ source (phi (insert u)) = 0) :
      ∀ᶠ u in nhds 0,
        source (phi (insert u)) = 0 ∧
          fderiv ℝ (source ∘ phi) (insert u) = 0 := by
    have hphiDiffPull := hinsert.eventually hphiDiff
    have hsourceDiffPull := (hphiT.comp hinsert).eventually hsourceDiff
    filter_upwards [hjet, hphiDiffPull, hsourceDiffPull] with
      u hu hpd hsd
    refine ⟨hu.1, ?_⟩
    rw [fderiv_comp (insert u) hsd hpd, hu.2]
    exact ContinuousLinearMap.zero_comp _
  have hPQPull : ∀ᶠ u : (P × ℝ) × ℝ in nhds 0,
      source (phi (insertPQ u)) = 0 ∧
        fderiv ℝ (source ∘ phi) (insertPQ u) = 0 := by
    apply pullJet insertPQ hinsertPQ
    have hrawPull := (hphiT.comp hinsertPQ).eventually hPQ
    have hp := hinsertPQ.eventually hpcoord
    have hq := hinsertPQ.eventually hqcoord
    filter_upwards [hrawPull, hp, hq] with u hu hpu hqu
    apply hu
    · simpa only [Function.comp_apply, insertPQ] using hpu
    · simpa only [Function.comp_apply, insertPQ] using hqu
  have hPYPull : ∀ᶠ u : (P × ℝ) × ℝ in nhds 0,
      source (phi (insertPY u)) = 0 ∧
        fderiv ℝ (source ∘ phi) (insertPY u) = 0 := by
    apply pullJet insertPY hinsertPY
    have hrawPull := (hphiT.comp hinsertPY).eventually hPY
    have hp := hinsertPY.eventually hpcoord
    have hy := hinsertPY.eventually hycoord
    filter_upwards [hrawPull, hp, hy] with u hu hpu hyu
    apply hu
    · simpa only [Function.comp_apply, insertPY] using hpu
    · simpa only [Function.comp_apply, insertPY] using hyu
  have hAYPull : ∀ᶠ u : (P × ℝ) × ℝ in nhds 0,
      source (phi (insertAY u)) = 0 ∧
        fderiv ℝ (source ∘ phi) (insertAY u) = 0 := by
    apply pullJet insertAY hinsertAY
    have hrawPull := (hphiT.comp hinsertAY).eventually hAY
    have ha := hinsertAY.eventually hacoord
    have hy := hinsertAY.eventually hycoord
    filter_upwards [hrawPull, ha, hy] with u hu hau hyu
    apply hu
    · simpa only [Function.comp_apply, insertAY] using hau
    · simpa only [Function.comp_apply, insertAY] using hyu
  exact
    analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientFixedUnion_of_lowerClearedIdealMembership_chart_three_zeroJets
      hlam hdet henergy hdetNext henergyNext hfixed hgb hbaseGamma
        hbaseBeta horder hU hKcleared hphi hphi_zero hpsi hpsi_base hright
          hpcoord hycoord hacoord hqcoord
          (hPQPull.mono fun _ h ↦ h.1)
          (hPQPull.mono fun _ h ↦ h.2)
          (hPYPull.mono fun _ h ↦ h.1)
          (hPYPull.mono fun _ h ↦ h.2)
          (hAYPull.mono fun _ h ↦ h.1)
          (hAYPull.mono fun _ h ↦ h.2)

end

end ProofProject
