module

public import ProofProject.SixNodeTwoFaceCubicGcdFourLineActual
public import ProofProject.SixNodeTwoFaceCubicGcdFourLineRawChart
public import ProofProject.FourLineAllBranchSquareDivision
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnIdealMembershipPointwiseGermAdapter
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnCornerJet
public import ProofProject.SixNodeIdealMembershipCurrentEnergyCorrectedJet

@[expose] public section


/-!
# Four-line square promotion for the two-face coefficients

This module keeps the finite-order differential step separate
from the subsequent analytic-germ transport. It packages the exact eight
linewise zero-jet hypotheses consumed by `FourLineAllBranchSquareDivision`
and promotes a pair of scalar functions simultaneously. The specialized
functions at the end are the two affine-normal coefficient increments and
the two cleared quadratic coefficient increments pulled
back through the signed two-face raw chart.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 7000000

abbrev SixNodeFourLineParameter := (Fin 2 → ℝ) × ℝ

/-- The complete value/first-jet input on the four tied allocation lines. -/
structure FourLineAllBranchZeroJetData
    (f : SixNodeCubicGcdFourLineSource → ℝ) : Prop where
  valueAD : ∀ᶠ kt : SixNodeFourLineParameter in nhds 0,
    f (((kt.1, 0), kt.2), kt.2) = 0
  linearAD : ∀ᶠ kt : SixNodeFourLineParameter in nhds 0,
    fderiv ℝ f (((kt.1, 0), kt.2), kt.2) = 0
  valueAC : ∀ᶠ kt : SixNodeFourLineParameter in nhds 0,
    f (((kt.1, kt.2), 0), kt.2) = 0
  linearAC : ∀ᶠ kt : SixNodeFourLineParameter in nhds 0,
    fderiv ℝ f (((kt.1, kt.2), 0), kt.2) = 0
  valueBD : ∀ᶠ kt : SixNodeFourLineParameter in nhds 0,
    f (((kt.1, 0), kt.2), 0) = 0
  linearBD : ∀ᶠ kt : SixNodeFourLineParameter in nhds 0,
    fderiv ℝ f (((kt.1, 0), kt.2), 0) = 0
  valueBC : ∀ᶠ kt : SixNodeFourLineParameter in nhds 0,
    f (((kt.1, kt.2), 0), 0) = 0
  linearBC : ∀ᶠ kt : SixNodeFourLineParameter in nhds 0,
    fderiv ℝ f (((kt.1, kt.2), 0), 0) = 0

/-- A coordinatewise ordinary-square decomposition in the two four-line
generators `((b-c-d)*b,c*d)`. -/
structure FourLinePairCoefficientSquareData
    (f : Fin 2 → SixNodeCubicGcdFourLineSource → ℝ) where
  quad : Fin 2 → SixNodeCubicGcdFourLineSource → ℝ
  cross : Fin 2 → SixNodeCubicGcdFourLineSource → ℝ
  opposite : Fin 2 → SixNodeCubicGcdFourLineSource → ℝ
  quad_continuousAt : ∀ j, ContinuousAt (quad j) 0
  cross_continuousAt : ∀ j, ContinuousAt (cross j) 0
  opposite_continuousAt : ∀ j, ContinuousAt (opposite j) 0
  square : ∀ j, ∀ᶠ x in nhds 0,
    f j x =
      ((x.2 - x.1.1.2 - x.1.2) * x.2) ^ 2 * quad j x +
      ((x.2 - x.1.1.2 - x.1.2) * x.2) *
          (x.1.1.2 * x.1.2) * cross j x +
      (x.1.1.2 * x.1.2) ^ 2 * opposite j x

/-- Apply the scalar all-branch square division to both entries of a
coefficient pair. -/
theorem nonempty_fourLinePairCoefficientSquareData_of_zeroJets
    {f : Fin 2 → SixNodeCubicGcdFourLineSource → ℝ}
    (hsmooth : ∀ j, ContDiffAt ℝ 9 (f j) 0)
    (hjets : ∀ j, FourLineAllBranchZeroJetData (f j)) :
    Nonempty (FourLinePairCoefficientSquareData f) := by
  have hexists : ∀ j : Fin 2,
      ∃ quad cross opposite : SixNodeCubicGcdFourLineSource → ℝ,
        ContDiffAt ℝ 0 quad 0 ∧
        ContDiffAt ℝ 0 cross 0 ∧
        ContDiffAt ℝ 0 opposite 0 ∧
        ∀ᶠ x in nhds 0,
          f j x =
            ((x.2 - x.1.1.2 - x.1.2) * x.2) ^ 2 * quad x +
            ((x.2 - x.1.1.2 - x.1.2) * x.2) *
                (x.1.1.2 * x.1.2) * cross x +
            (x.1.1.2 * x.1.2) ^ 2 * opposite x := by
    intro j
    let h := hjets j
    have hsourceZero :
        ((((0 : Fin 2 → ℝ), (0 : ℝ)), (0 : ℝ)), (0 : ℝ)) =
          (0 : SixNodeCubicGcdFourLineSource) := rfl
    simpa only [hsourceZero] using
      exists_contDiffAt_fourLine_pair_sq_decomposition_of_all_line_zeroJets
        (P := Fin 2 → ℝ) (p₀ := 0) (hsmooth j)
          h.valueAD h.linearAD h.valueAC h.linearAC
          h.valueBD h.linearBD h.valueBC h.linearBC
  choose quad cross opposite hquad hcross hopposite hsquare using hexists
  exact ⟨{
    quad := quad
    cross := cross
    opposite := opposite
    quad_continuousAt := fun j ↦ (hquad j).continuousAt
    cross_continuousAt := fun j ↦ (hcross j).continuousAt
    opposite_continuousAt := fun j ↦ (hopposite j).continuousAt
    square := hsquare }⟩

/-- Coefficient form of the collision-safe signed corner jet.  Unlike the
moving-root version, this statement exposes the two affine coefficients
directly.  It is valid at every nearby nonnegative regular fixed weight and
does not assume that the recovered quadratic has separated roots. -/
theorem
    eventually_sixNodeSignedEndpointFactorNormalCoefficientIncrement_cornerJets
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0) :
    let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
    let G : SixNodeSignedEndpointWeightChartSpace gamma beta →
        (Fin 2 → ℝ) := fun p ↦
      sixNodeExplicitFactorNormalCoefficients lam
          (threeStepWeightReturn lam
            (sixNodeSignedEndpointWeight base gamma beta pivot p)) -
        sixNodeExplicitFactorNormalCoefficients lam
          (sixNodeSignedEndpointWeight base gamma beta pivot p)
    ∀ᶠ p in nhds origin,
      sixNodeExplicitFactorNormal lam
          (sixNodeSignedEndpointWeight base gamma beta pivot p) = 0 →
        G p = 0 ∧ HasFDerivAt G
          (0 : SixNodeSignedEndpointWeightChartSpace gamma beta →L[ℝ]
            (Fin 2 → ℝ)) p := by
  dsimp only
  let Chart := SixNodeSignedEndpointWeightChartSpace gamma beta
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let W : Chart → Fin 6 → ℝ :=
    sixNodeSignedEndpointWeight base gamma beta pivot
  let WR : Chart → Fin 6 → ℝ := fun p ↦ threeStepWeightReturn lam (W p)
  let Uc : Chart → Fin 2 → ℝ := fun p ↦
    sixNodeExplicitFactorNormalCoefficients lam (W p)
  let UcPlus : Chart → Fin 2 → ℝ := fun p ↦
    sixNodeExplicitFactorNormalCoefficients lam (WR p)
  let G : Chart → Fin 2 → ℝ := fun p ↦ UcPlus p - Uc p
  have hWDiff : Differentiable ℝ W :=
    (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).differentiable (by simp)
  have hregular :=
    eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hdet henergy hdetNext henergyNext
  have hretainedPositive : ∀ᶠ p in nhds origin,
      ∀ i, i ≠ gamma → i ≠ beta → 0 < W p i := by
    apply Filter.eventually_all.mpr
    intro i
    by_cases hig : i = gamma
    · exact Filter.Eventually.of_forall fun _ hi ↦ False.elim (hi hig)
    by_cases hib : i = beta
    · exact Filter.Eventually.of_forall fun _ _ hi ↦ False.elim (hi hib)
    have hi : ContinuousAt (fun p ↦ W p i) origin := by
      exact ((contDiff_apply ℝ (fun _ ↦ ℝ) i).comp
        (contDiff_sixNodeSignedEndpointWeight
          base gamma beta pivot)).continuous.continuousAt
    have hi0 : W origin i = base i := by
      simp [W, origin]
    have ht : Tendsto (fun p ↦ W p i) (nhds origin)
        (nhds (base i)) := by
      simpa only [hi0] using hi.tendsto
    filter_upwards [ht.eventually
      (eventually_gt_nhds (hbaseRetained i hig hib))] with p hp
    exact fun _ _ ↦ hp
  filter_upwards [hregular, hretainedPositive] with p hreg hret
  intro hUzero
  let w := W p
  have hmass : ∑ i : Fin 6, w i = 1 := by
    exact sum_sixNodeSignedEndpointWeight hsum gamma beta pivot p
  have hfixedW : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeNodalPolynomial lam +
        Polynomial.C (threeStepWeightEnergy lam w) :=
    sixNode_fixedSheet_of_explicitFactorNormal_eq_zero_of_regular
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hmass hUzero
  have hreturn : threeStepWeightReturn lam w = w :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hreg.1 hreg.2.1 hreg.2.2.1 hreg.2.2.2 hfixedW
  have hwNonneg : ∀ i, 0 ≤ w i := by
    intro i
    by_cases hig : i = gamma
    · subst i
      rw [show w gamma = p.2.1 ^ 2 by
        simpa [w, W] using sixNodeSignedEndpointWeight_gamma
          hbaseGamma hgb hgp p]
      exact sq_nonneg _
    by_cases hib : i = beta
    · subst i
      rw [show w beta = p.2.2 ^ 2 by
        simpa [w, W] using sixNodeSignedEndpointWeight_beta
          hbaseBeta hgb hbp p]
      exact sq_nonneg _
    exact (hret i hig hib).le
  have henergyPos : 0 < threeStepWeightEnergy lam w := by
    have hn : 0 ≤ threeStepWeightEnergy lam w := by
      unfold threeStepWeightEnergy cubicMonicEnergy
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hwNonneg i) (sq_nonneg _)
    exact lt_of_le_of_ne hn hreg.2.1.symm
  have hnextNonneg : ∀ i, 0 ≤ threeStepWeightMap lam w i :=
    fun i ↦ threeStepWeightMap_nonneg hwNonneg i
  have henergyNextPos :
      0 < threeStepWeightEnergy lam (threeStepWeightMap lam w) := by
    have hn : 0 ≤
        threeStepWeightEnergy lam (threeStepWeightMap lam w) := by
      unfold threeStepWeightEnergy cubicMonicEnergy
      exact Finset.sum_nonneg fun i _ ↦
        mul_nonneg (hnextNonneg i) (sq_nonneg _)
    exact lt_of_le_of_ne hn hreg.2.2.2.symm
  have hWAt : DifferentiableAt ℝ W p := hWDiff p
  have hUcWeight : DifferentiableAt ℝ
      (sixNodeExplicitFactorNormalCoefficients lam) w := by
    rw [differentiableAt_pi]
    intro j
    exact (contDiffAt_sixNodeExplicitFactorNormal_coeff
      hlam hreg.1 hreg.2.1 hreg.2.2.1 j).differentiableAt (by simp)
  have hReturnWeight : DifferentiableAt ℝ (threeStepWeightReturn lam) w :=
    (contDiffAt_threeStepWeightReturn lam hreg.1 hreg.2.1
      hreg.2.2.1 hreg.2.2.2).differentiableAt (by simp)
  let weightG : (Fin 6 → ℝ) → (Fin 2 → ℝ) := fun v ↦
    sixNodeExplicitFactorNormalCoefficients lam
          (threeStepWeightReturn lam v) -
      sixNodeExplicitFactorNormalCoefficients lam v
  have hweightGDiff : DifferentiableAt ℝ weightG w := by
    have houter : DifferentiableAt ℝ
        (sixNodeExplicitFactorNormalCoefficients lam)
        (threeStepWeightReturn lam w) := by
      rw [hreturn]
      exact hUcWeight
    exact (houter.comp w hReturnWeight).sub hUcWeight
  have hGDiff : DifferentiableAt ℝ G p := by
    simpa only [G, UcPlus, Uc, WR, W, weightG, Function.comp_def] using
      hweightGDiff.comp p hWAt
  have hGDeriv : fderiv ℝ G p = 0 := by
    have hcomp := fderiv_comp p hweightGDiff hWAt
    change fderiv ℝ G p = 0
    rw [show G = weightG ∘ W by rfl, hcomp]
    apply ContinuousLinearMap.ext
    intro dp
    let z := (fderiv ℝ W p) dp
    have hzsum : ∑ i : Fin 6, z i = 0 := by
      have hcoordDiff (i : Fin 6) : DifferentiableAt ℝ
          (fun q ↦ W q i) p := by
        change DifferentiableAt ℝ
          ((fun v : Fin 6 → ℝ ↦ v i) ∘ W) p
        exact (differentiableAt_apply i _).comp p hWAt
      have hsumDerivative :
          fderiv ℝ (fun q ↦ ∑ i : Fin 6, W q i) p = 0 := by
        have heq : (fun q ↦ ∑ i : Fin 6, W q i) =
            (fun _ : Chart ↦ (1 : ℝ)) := by
          funext q
          exact sum_sixNodeSignedEndpointWeight
            hsum gamma beta pivot q
        rw [heq]
        simp
      have hsumMaps :
          (∑ i : Fin 6, fderiv ℝ (fun q ↦ W q i) p) = 0 := by
        rw [← fderiv_fun_sum (u := (Finset.univ : Finset (Fin 6)))
          (fun i _ ↦ hcoordDiff i)]
        simpa only [Finset.sum_apply] using hsumDerivative
      calc
        ∑ i : Fin 6, z i =
            ∑ i : Fin 6, (fderiv ℝ (fun q ↦ W q i) p) dp := by
          apply Finset.sum_congr rfl
          intro i _
          have happ := congrArg (fun L ↦ L dp) (fderiv_apply hWAt i)
          have happ' : ((fderiv ℝ W p) dp) i =
              (fderiv ℝ (fun q ↦ W q i) p) dp := by
            simpa only [ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.proj_apply] using happ.symm
          simpa only [z] using happ'
        _ = (∑ i : Fin 6, fderiv ℝ (fun q ↦ W q i) p) dp := by
          simp
        _ = 0 := by rw [hsumMaps]; simp
    have hzeroTangent : ∀ i, w i = 0 → z i = 0 := by
      intro i hi
      by_cases hig : i = gamma
      · subst i
        have hmin : IsLocalMin (fun q ↦ W q gamma) p := by
          filter_upwards [] with q
          rw [show W p gamma = 0 by simpa [w] using hi]
          rw [show W q gamma = q.2.1 ^ 2 by
            simpa [W] using sixNodeSignedEndpointWeight_gamma
              hbaseGamma hgb hgp q]
          exact sq_nonneg _
        have hscalar := hmin.fderiv_eq_zero
        have happ := congrArg (fun L ↦ L dp) (fderiv_apply hWAt gamma)
        rw [hscalar] at happ
        have happ' : ((fderiv ℝ W p) dp) gamma = 0 := by
          simpa only [ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, zero_apply] using happ.symm
        simpa only [z] using happ'
      by_cases hib : i = beta
      · subst i
        have hmin : IsLocalMin (fun q ↦ W q beta) p := by
          filter_upwards [] with q
          rw [show W p beta = 0 by simpa [w] using hi]
          rw [show W q beta = q.2.2 ^ 2 by
            simpa [W] using sixNodeSignedEndpointWeight_beta
              hbaseBeta hgb hbp q]
          exact sq_nonneg _
        have hscalar := hmin.fderiv_eq_zero
        have happ := congrArg (fun L ↦ L dp) (fderiv_apply hWAt beta)
        rw [hscalar] at happ
        have happ' : ((fderiv ℝ W p) dp) beta = 0 := by
          simpa only [ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, zero_apply] using happ.symm
        simpa only [z] using happ'
      exact False.elim ((hret i hig hib).ne' hi)
    have hz :=
      sixNode_factorNormalCoefficientReturnIncrement_fderiv_apply_eq_zero_of_regular_nonnegativeFixedSheet
        (z := z) hlam hwNonneg hzeroTangent hmass hzsum hreg.1
          henergyPos hreg.2.2.1 henergyNextPos hfixedW
    simpa only [ContinuousLinearMap.comp_apply, weightG, z, zero_apply] using hz
  have hG0 : G p = 0 := by
    simp only [G, UcPlus, Uc, WR, W, w, hreturn, sub_self]
  have hGFD : HasFDerivAt G
      (0 : Chart →L[ℝ] (Fin 2 → ℝ)) p := by
    have h := hGDiff.hasFDerivAt
    rw [hGDeriv] at h
    exact h
  exact ⟨hG0, hGFD⟩

/-- At any regular unit-mass point of the signed endpoint chart, exact
factor-normal vanishing makes the current-energy corrected quadratic
coefficient pair vanish pointwise. This uses only exact fixed return; no
claim about the transverse first derivative is made. -/
theorem
    sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement_eq_zero_of_factorNormal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta)
    (hdet :
      (finiteMomentGram 3 lam
        (sixNodeSignedEndpointWeight base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack p))).det ≠ 0)
    (henergy :
      threeStepWeightEnergy lam
        (sixNodeSignedEndpointWeight base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack p)) ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam
        (threeStepWeightMap lam
          (sixNodeSignedEndpointWeight base gamma beta pivot
            (sixNodeSignedEndpointLowerRawColonPack p)))).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam
        (threeStepWeightMap lam
          (sixNodeSignedEndpointWeight base gamma beta pivot
            (sixNodeSignedEndpointLowerRawColonPack p))) ≠ 0)
    (hmass :
      ∑ i : Fin 6,
        sixNodeSignedEndpointWeight base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack p) i = 1)
    (hnormal :
      sixNodeExplicitFactorNormal lam
        (sixNodeSignedEndpointWeight base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack p)) = 0) :
    sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
      lam base gamma beta pivot p = 0 := by
  let w := sixNodeSignedEndpointWeight base gamma beta pivot
    (sixNodeSignedEndpointLowerRawColonPack p)
  have hfixedW : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam w) :=
    sixNode_fixedSheet_of_explicitFactorNormal_eq_zero_of_regular
      hlam hdet henergy hdetNext henergyNext hmass hnormal
  have hreturn : threeStepWeightReturn lam w = w :=
    threeStepWeightReturn_eq_of_regular_sixNode_fixedSheet
      hlam hdet henergy hdetNext henergyNext hfixedW
  funext j
  simp [sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement,
    sixNodeSignedEndpointLowerRawReturnedQuadraticCoefficient,
    sixNodeSignedEndpointLowerRawCurrentQuadraticCoefficient,
    sixNodeSignedEndpointReturnedQuadraticCoefficients,
    sixNodeSignedEndpointCurrentQuadraticCoefficients,
    sixNodeSignedEndpointLowerRawIdealMembershipFactorRemainderCoefficients,
    sixNodeFactorRemainder, w, hreturn, hnormal]

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- The affine factor-normal coefficient return increment pulled back to
the signed two-face four-line source. -/
def twoFaceFourLineFactorNormalCoefficientIncrement
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (j : Fin 2) (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  let p := d.twoFaceLowerRawFourLineChart
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed x
  sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
        lam base gamma beta pivot j p -
    sixNodeSignedEndpointLowerRawFactorNormalCoefficient
      lam base gamma beta pivot j p

/-- The cleared quadratic coefficient increment pulled
back to the signed two-face four-line source. -/
def twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (j : Fin 2) (x : SixNodeCubicGcdFourLineSource) : ℝ :=
  sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
    lam base gamma beta pivot
      (d.twoFaceLowerRawFourLineChart
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed x) j

theorem twoFaceFourLineFactorNormalCoefficientIncrement_contDiffAt_nine
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (j : Fin 2) :
    ContDiffAt ℝ 9
      (d.twoFaceFourLineFactorNormalCoefficientIncrement
        lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hdetNext henergyNext hfixed j) 0 := by
  let chart := d.twoFaceLowerRawFourLineChart
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let outer := fun p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta ↦
    sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
          lam base gamma beta pivot j p -
      sixNodeSignedEndpointLowerRawFactorNormalCoefficient
        lam base gamma beta pivot j p
  have houterTop : ContDiffAt ℝ ⊤ outer 0 :=
    ((analyticAt_sixNodeSignedEndpointLowerRawReturnedFactorNormalCoefficient
        (pivot := pivot) hlam hdet henergy hdetNext henergyNext hfixed j).sub
      (analyticAt_sixNodeSignedEndpointLowerRawFactorNormalCoefficient
        (pivot := pivot) hlam hdet henergy hdetNext j)).contDiffAt
  have houter : ContDiffAt ℝ 9 outer 0 :=
    houterTop.of_le (show (9 : WithTop ℕ∞) ≤ ⊤ by simp)
  have hchart : ContDiffAt ℝ 9 chart 0 :=
    (d.twoFaceLowerRawFourLineChart_contDiffAt_top
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed).of_le
        (show (9 : WithTop ℕ∞) ≤ ⊤ by simp)
  have hchart0 : chart 0 = 0 := by
    exact d.twoFaceLowerRawFourLineChart_zero
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have houter' : ContDiffAt ℝ 9 outer (chart 0) := by
    rw [hchart0]
    exact houter
  change ContDiffAt ℝ 9 (outer ∘ chart) 0
  exact houter'.comp 0 hchart

theorem twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement_contDiffAt_nine
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (horder : lam gamma < lam beta) (j : Fin 2) :
    ContDiffAt ℝ 9
      (d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement
        lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hdetNext henergyNext hfixed j) 0 := by
  let chart := d.twoFaceLowerRawFourLineChart
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let outer := fun p : SixNodeSignedEndpointTwoFaceReturnCoefficientIdealRaw gamma beta ↦
    sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
      lam base gamma beta pivot p j
  have houterTop : ContDiffAt ℝ ⊤ outer 0 :=
    (analyticAt_pi_iff.mp
      (analyticAt_sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
        (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
          hdetNext henergyNext hfixed horder) j).contDiffAt
  have houter : ContDiffAt ℝ 9 outer 0 :=
    houterTop.of_le (show (9 : WithTop ℕ∞) ≤ ⊤ by simp)
  have hchart : ContDiffAt ℝ 9 chart 0 :=
    (d.twoFaceLowerRawFourLineChart_contDiffAt_top
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed).of_le
        (show (9 : WithTop ℕ∞) ≤ ⊤ by simp)
  have hchart0 : chart 0 = 0 := by
    exact d.twoFaceLowerRawFourLineChart_zero
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have houter' : ContDiffAt ℝ 9 outer (chart 0) := by
    rw [hchart0]
    exact houter
  change ContDiffAt ℝ 9 (outer ∘ chart) 0
  exact houter'.comp 0 hchart

private theorem
    eventually_twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficient_value_zero_of_factorNormal
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (insert : A → SixNodeCubicGcdFourLineSource)
    (hinsert : Tendsto insert (nhds 0) (nhds 0))
    (hnormal : ∀ᶠ a in nhds 0,
      sixNodeExplicitFactorNormal lam
        (sixNodeSignedEndpointWeight base gamma beta pivot
          (d.twoFaceFourLineChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (insert a))) = 0) :
    ∀ j : Fin 2, ∀ᶠ a in nhds 0,
      d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement
        lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hdetNext henergyNext hfixed j (insert a) = 0 := by
  let phi := d.twoFaceFourLineChart
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let raw := d.twoFaceLowerRawFourLineChart
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hphi : ContDiffAt ℝ ⊤ phi 0 :=
    d.twoFaceFourLineChart_contDiffAt_top
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hphi0 : phi 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta :=
    d.twoFaceFourLineChart_zero
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hphiT : Tendsto phi (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    simpa only [hphi0] using hphi.continuousAt.tendsto
  have hphiAlongT := hphiT.comp hinsert
  have hregular :=
    eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hdet henergy hdetNext henergyNext
  have hregularAlong := hphiAlongT.eventually hregular
  intro j
  filter_upwards [hnormal, hregularAlong] with a hnorm hreg
  have hpack :
      sixNodeSignedEndpointLowerRawColonPack (raw (insert a)) =
        phi (insert a) := by
    rfl
  have hmass : ∑ i : Fin 6,
      sixNodeSignedEndpointWeight base gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack (raw (insert a))) i = 1 := by
    rw [hpack]
    exact sum_sixNodeSignedEndpointWeight hsum gamma beta pivot _
  have hnormalRaw :
      sixNodeExplicitFactorNormal lam
        (sixNodeSignedEndpointWeight base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack (raw (insert a)))) = 0 := by
    rwa [hpack]
  have hvalue :=
    sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement_eq_zero_of_factorNormal
      hlam (raw (insert a))
        (by simpa only [Function.comp_apply, hpack] using hreg.1)
        (by simpa only [Function.comp_apply, hpack] using hreg.2.1)
        (by simpa only [Function.comp_apply, hpack] using hreg.2.2.1)
        (by simpa only [Function.comp_apply, hpack] using hreg.2.2.2)
        hmass hnormalRaw
  change
    sixNodeSignedEndpointLowerRawIdealMembershipCorrectedQuadraticCoefficientIncrement
      lam base gamma beta pivot (raw (insert a)) j = 0
  exact congrFun hvalue j

private theorem
    eventually_twoFaceFourLineFactorCoefficient_zeroJets_of_factorNormal
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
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
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (insert : A → SixNodeCubicGcdFourLineSource)
    (hinsert : Tendsto insert (nhds 0) (nhds 0))
    (hnormal : ∀ᶠ a in nhds 0,
      sixNodeExplicitFactorNormal lam
        (sixNodeSignedEndpointWeight base gamma beta pivot
          (d.twoFaceFourLineChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (insert a))) = 0) :
    ∀ j : Fin 2, ∀ᶠ a in nhds 0,
      d.twoFaceFourLineFactorNormalCoefficientIncrement
            lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
              hsum hdet henergy hdetNext henergyNext hfixed j (insert a) = 0 ∧
        fderiv ℝ
          (d.twoFaceFourLineFactorNormalCoefficientIncrement
            lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
              hsum hdet henergy hdetNext henergyNext hfixed j) (insert a) = 0 := by
  let Chart := SixNodeSignedEndpointWeightChartSpace gamma beta
  let phi : SixNodeCubicGcdFourLineSource → Chart :=
    d.twoFaceFourLineChart
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let G : Chart → Fin 2 → ℝ := fun p ↦
    sixNodeExplicitFactorNormalCoefficients lam
          (threeStepWeightReturn lam
            (sixNodeSignedEndpointWeight base gamma beta pivot p)) -
      sixNodeExplicitFactorNormalCoefficients lam
        (sixNodeSignedEndpointWeight base gamma beta pivot p)
  have hphi : ContDiffAt ℝ ⊤ phi 0 :=
    d.twoFaceFourLineChart_contDiffAt_top
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hphi0 : phi 0 = sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    exact d.twoFaceFourLineChart_zero
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hphiT : Tendsto phi (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    simpa only [hphi0] using hphi.continuousAt.tendsto
  have hphiAlongT := hphiT.comp hinsert
  have hcorner :=
    eventually_sixNodeSignedEndpointFactorNormalCoefficientIncrement_cornerJets
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum
        hdet henergy hdetNext henergyNext
  have hcornerAlong := hphiAlongT.eventually hcorner
  have hphiOne : ContDiffAt ℝ 1 phi 0 :=
    hphi.of_le (show (1 : WithTop ℕ∞) ≤ ⊤ by simp)
  have hphiDiff : ∀ᶠ x in nhds 0, DifferentiableAt ℝ phi x :=
    (hphiOne.eventually (by norm_num)).mono fun _ hx ↦
      hx.differentiableAt (by norm_num)
  have hphiDiffAlong := hinsert.eventually hphiDiff
  intro j
  filter_upwards [hnormal, hcornerAlong, hphiDiffAlong] with
      a hnorm hcornera hphidiff
  have hjet := hcornera hnorm
  have hvecComp := hjet.2.comp (insert a) hphidiff.hasFDerivAt
  have hvec : HasFDerivAt (G ∘ phi)
      (0 : SixNodeCubicGcdFourLineSource →L[ℝ] (Fin 2 → ℝ))
      (insert a) := by
    simpa only [ContinuousLinearMap.zero_comp] using hvecComp
  have hscalar : HasFDerivAt (fun x ↦ (G (phi x)) j)
      (0 : SixNodeCubicGcdFourLineSource →L[ℝ] ℝ) (insert a) := by
    have hdiff : DifferentiableAt ℝ (fun x ↦ (G (phi x)) j) (insert a) :=
      (differentiableAt_pi.mp hvec.differentiableAt) j
    have hzero : fderiv ℝ (fun x ↦ (G (phi x)) j) (insert a) = 0 := by
      have hzero' : fderiv ℝ (fun x ↦ (G ∘ phi) x j) (insert a) = 0 := by
        rw [fderiv_apply hvec.differentiableAt j, hvec.fderiv]
        simp
      simpa only [Function.comp_apply] using hzero'
    rw [← hzero]
    exact hdiff.hasFDerivAt
  constructor
  · change (G (phi (insert a))) j = 0
    have hG0 : G (phi (insert a)) = 0 := by
      simpa only [G, Function.comp_apply] using hjet.1
    rw [hG0]
    rfl
  · have hscalar' : HasFDerivAt
        (d.twoFaceFourLineFactorNormalCoefficientIncrement
          lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
            hsum hdet henergy hdetNext henergyNext hfixed j)
        (0 : SixNodeCubicGcdFourLineSource →L[ℝ] ℝ) (insert a) := by
      change HasFDerivAt (fun x ↦ (G (phi x)) j) 0 (insert a)
      exact hscalar
    exact hscalar'.fderiv

/-- The current-energy shear makes both corrected quadratic coefficients
have zero complete first jets at every point of an actual allocation line. -/
private theorem
    eventually_twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficient_zeroJets_of_factorNormal
    {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (horder : lam gamma < lam beta)
    (insert : A → SixNodeCubicGcdFourLineSource)
    (hinsert : Tendsto insert (nhds 0) (nhds 0))
    (hnormal : ∀ᶠ a in nhds 0,
      sixNodeExplicitFactorNormal lam
        (sixNodeSignedEndpointWeight base gamma beta pivot
          (d.twoFaceFourLineChart
            hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
              (insert a))) = 0) :
    ∀ j : Fin 2, ∀ᶠ a in nhds 0,
      d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement
            lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
              hsum hdet henergy hdetNext henergyNext hfixed j (insert a) = 0 ∧
        fderiv ℝ
          (d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement
            lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
              hsum hdet henergy hdetNext henergyNext hfixed j) (insert a) = 0 := by
  let Chart := SixNodeSignedEndpointWeightChartSpace gamma beta
  let phi : SixNodeCubicGcdFourLineSource → Chart :=
    d.twoFaceFourLineChart
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  let W : Chart → Fin 6 → ℝ :=
    sixNodeSignedEndpointWeight base gamma beta pivot
  let G : Chart → Fin 2 → ℝ := fun p ↦
    sixNodeIdealMembershipWeightCorrectedQuadraticCoefficientIncrement lam (W p)
  have hphi : ContDiffAt ℝ ⊤ phi 0 :=
    d.twoFaceFourLineChart_contDiffAt_top
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hphi0 : phi 0 = sixNodeSignedEndpointWeightChartOrigin gamma beta :=
    d.twoFaceFourLineChart_zero
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
  have hphiT : Tendsto phi (nhds 0)
      (nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta)) := by
    simpa only [hphi0] using hphi.continuousAt.tendsto
  have hphiAlongT := hphiT.comp hinsert
  have hcorner :=
    eventually_sixNodeSignedEndpointIdealMembershipCorrectedQuadraticCoefficientIncrement_cornerJets
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hlam hgb hbaseGamma hbaseBeta horder hsum hdet henergy
        hdetNext henergyNext
  have hcornerAlong := hphiAlongT.eventually hcorner
  have hphiOne : ContDiffAt ℝ 1 phi 0 :=
    hphi.of_le (show (1 : WithTop ℕ∞) ≤ ⊤ by simp)
  have hphiDiff : ∀ᶠ x in nhds 0, DifferentiableAt ℝ phi x :=
    (hphiOne.eventually (by norm_num)).mono fun _ hx ↦
      hx.differentiableAt (by norm_num)
  have hphiDiffAlong := hinsert.eventually hphiDiff
  have htarget (j : Fin 2) :
      d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement
          lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
            hsum hdet henergy hdetNext henergyNext hfixed j =
        fun x ↦ (G (phi x)) j := by
    funext x
    rfl
  intro j
  filter_upwards [hnormal, hcornerAlong, hphiDiffAlong] with
      a hnorm hcornera hphidiff
  have hjet := hcornera hnorm
  have hvecComp := hjet.2.comp (insert a) hphidiff.hasFDerivAt
  have hvec : HasFDerivAt (G ∘ phi)
      (0 : SixNodeCubicGcdFourLineSource →L[ℝ] (Fin 2 → ℝ))
      (insert a) := by
    simpa only [ContinuousLinearMap.zero_comp] using hvecComp
  have hscalar : HasFDerivAt (fun x ↦ (G (phi x)) j)
      (0 : SixNodeCubicGcdFourLineSource →L[ℝ] ℝ) (insert a) := by
    have hdiff : DifferentiableAt ℝ (fun x ↦ (G (phi x)) j) (insert a) :=
      (differentiableAt_pi.mp hvec.differentiableAt) j
    have hzero : fderiv ℝ (fun x ↦ (G (phi x)) j) (insert a) = 0 := by
      have hzero' : fderiv ℝ (fun x ↦ (G ∘ phi) x j) (insert a) = 0 := by
        rw [fderiv_apply hvec.differentiableAt j, hvec.fderiv]
        simp
      simpa only [Function.comp_apply] using hzero'
    rw [← hzero]
    exact hdiff.hasFDerivAt
  constructor
  · rw [htarget j]
    have hG0 : G (phi (insert a)) = 0 := by
      simpa only [G, W, Function.comp_apply] using hjet.1
    change G (phi (insert a)) j = 0
    rw [hG0]
    rfl
  · rw [htarget j]
    exact hscalar.fderiv

/-- The two affine-normal coefficient increments have zero value and zero
complete first derivative on every one of the four actual allocation
lines.  This is the coefficient-level information hidden inside the usual
moving-normal corner theorem. -/
theorem twoFaceIdealMembershipFourLineFactorCoefficientZeroJets
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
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
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base) :
    ∀ j : Fin 2, FourLineAllBranchZeroJetData
      (d.twoFaceFourLineFactorNormalCoefficientIncrement
        lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hdetNext henergyNext hfixed j) := by
  let insertAC : SixNodeFourLineParameter →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, kt.2), 0), kt.2)
  let insertAD : SixNodeFourLineParameter →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, 0), kt.2), kt.2)
  let insertBD : SixNodeFourLineParameter →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, 0), kt.2), 0)
  let insertBC : SixNodeFourLineParameter →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, kt.2), 0), 0)
  have hinsertAC : Tendsto insertAC (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertAC 0 := by
      dsimp only [insertAC]
      fun_prop
    have ht := h.tendsto
    rw [show insertAC 0 = 0 by ext <;> simp [insertAC]] at ht
    exact ht
  have hinsertAD : Tendsto insertAD (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertAD 0 := by
      dsimp only [insertAD]
      fun_prop
    have ht := h.tendsto
    rw [show insertAD 0 = 0 by ext <;> simp [insertAD]] at ht
    exact ht
  have hinsertBD : Tendsto insertBD (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertBD 0 := by
      dsimp only [insertBD]
      fun_prop
    have ht := h.tendsto
    rw [show insertBD 0 = 0 by ext <;> simp [insertBD]] at ht
    exact ht
  have hinsertBC : Tendsto insertBC (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertBC 0 := by
      dsimp only [insertBC]
      fun_prop
    have ht := h.tendsto
    rw [show insertBC 0 = 0 by ext <;> simp [insertBC]] at ht
    exact ht
  have hnormalAC := d.eventually_twoFaceFourLineAC_factorNormal_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hself
  have hnormalAD := d.eventually_twoFaceFourLineAD_factorNormal_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hself
  have hnormalBD := d.eventually_twoFaceFourLineBD_factorNormal_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hself
  have hnormalBC := d.eventually_twoFaceFourLineBC_factorNormal_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hself
  have hjetsAC := d.eventually_twoFaceFourLineFactorCoefficient_zeroJets_of_factorNormal
    hlam hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum hdet henergy
      hdetNext henergyNext hfixed insertAC hinsertAC
      (by simpa only [insertAC] using hnormalAC)
  have hjetsAD := d.eventually_twoFaceFourLineFactorCoefficient_zeroJets_of_factorNormal
    hlam hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum hdet henergy
      hdetNext henergyNext hfixed insertAD hinsertAD
      (by simpa only [insertAD] using hnormalAD)
  have hjetsBD := d.eventually_twoFaceFourLineFactorCoefficient_zeroJets_of_factorNormal
    hlam hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum hdet henergy
      hdetNext henergyNext hfixed insertBD hinsertBD
      (by simpa only [insertBD] using hnormalBD)
  have hjetsBC := d.eventually_twoFaceFourLineFactorCoefficient_zeroJets_of_factorNormal
    hlam hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum hdet henergy
      hdetNext henergyNext hfixed insertBC hinsertBC
      (by simpa only [insertBC] using hnormalBC)
  intro j
  exact {
    valueAD := (hjetsAD j).mono fun _ h ↦ h.1
    linearAD := (hjetsAD j).mono fun _ h ↦ h.2
    valueAC := (hjetsAC j).mono fun _ h ↦ h.1
    linearAC := (hjetsAC j).mono fun _ h ↦ h.2
    valueBD := (hjetsBD j).mono fun _ h ↦ h.1
    linearBD := (hjetsBD j).mono fun _ h ↦ h.2
    valueBC := (hjetsBC j).mono fun _ h ↦ h.1
    linearBC := (hjetsBC j).mono fun _ h ↦ h.2 }

/-- The two current-energy corrected recovered-quadratic coefficients have
zero value and zero complete first derivative on all four actual allocation
lines. -/
theorem twoFaceIdealMembershipFourLineCorrectedQuadraticCoefficientZeroJets
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (horder : lam gamma < lam beta)
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base) :
    ∀ j : Fin 2, FourLineAllBranchZeroJetData
      (d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement
        lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hdetNext henergyNext hfixed j) := by
  let insertAC : SixNodeFourLineParameter →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, kt.2), 0), kt.2)
  let insertAD : SixNodeFourLineParameter →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, 0), kt.2), kt.2)
  let insertBD : SixNodeFourLineParameter →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, 0), kt.2), 0)
  let insertBC : SixNodeFourLineParameter →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, kt.2), 0), 0)
  have hinsertAC : Tendsto insertAC (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertAC 0 := by
      dsimp only [insertAC]
      fun_prop
    simpa [show insertAC 0 = 0 by ext <;> simp [insertAC]] using h.tendsto
  have hinsertAD : Tendsto insertAD (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertAD 0 := by
      dsimp only [insertAD]
      fun_prop
    simpa [show insertAD 0 = 0 by ext <;> simp [insertAD]] using h.tendsto
  have hinsertBD : Tendsto insertBD (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertBD 0 := by
      dsimp only [insertBD]
      fun_prop
    simpa [show insertBD 0 = 0 by ext <;> simp [insertBD]] using h.tendsto
  have hinsertBC : Tendsto insertBC (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertBC 0 := by
      dsimp only [insertBC]
      fun_prop
    simpa [show insertBC 0 = 0 by ext <;> simp [insertBC]] using h.tendsto
  have hnormalAC := d.eventually_twoFaceFourLineAC_factorNormal_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hself
  have hnormalAD := d.eventually_twoFaceFourLineAD_factorNormal_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hself
  have hnormalBD := d.eventually_twoFaceFourLineBD_factorNormal_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hself
  have hnormalBC := d.eventually_twoFaceFourLineBC_factorNormal_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hself
  have hjetsAC :=
    d.eventually_twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficient_zeroJets_of_factorNormal
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
        henergyNext hfixed horder insertAC hinsertAC
        (by simpa only [insertAC] using hnormalAC)
  have hjetsAD :=
    d.eventually_twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficient_zeroJets_of_factorNormal
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
        henergyNext hfixed horder insertAD hinsertAD
        (by simpa only [insertAD] using hnormalAD)
  have hjetsBD :=
    d.eventually_twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficient_zeroJets_of_factorNormal
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
        henergyNext hfixed horder insertBD hinsertBD
        (by simpa only [insertBD] using hnormalBD)
  have hjetsBC :=
    d.eventually_twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficient_zeroJets_of_factorNormal
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
        henergyNext hfixed horder insertBC hinsertBC
        (by simpa only [insertBC] using hnormalBC)
  intro j
  exact {
    valueAD := (hjetsAD j).mono fun _ h ↦ h.1
    linearAD := (hjetsAD j).mono fun _ h ↦ h.2
    valueAC := (hjetsAC j).mono fun _ h ↦ h.1
    linearAC := (hjetsAC j).mono fun _ h ↦ h.2
    valueBD := (hjetsBD j).mono fun _ h ↦ h.1
    linearBD := (hjetsBD j).mono fun _ h ↦ h.2
    valueBC := (hjetsBC j).mono fun _ h ↦ h.1
    linearBC := (hjetsBC j).mono fun _ h ↦ h.2 }

/-- The two affine factor-normal coefficient increments admit the required
ordinary source-coordinate square decompositions without any hypothesis on
the corrected quadratic coefficients. -/
theorem nonempty_twoFaceIdealMembershipFourLineFactorCoefficientSquares
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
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
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base) :
    Nonempty (FourLinePairCoefficientSquareData
      (d.twoFaceFourLineFactorNormalCoefficientIncrement
        lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hdetNext henergyNext hfixed)) := by
  exact nonempty_fourLinePairCoefficientSquareData_of_zeroJets
    (fun j ↦ d.twoFaceFourLineFactorNormalCoefficientIncrement_contDiffAt_nine
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
        hdetNext henergyNext hfixed j)
    (d.twoFaceIdealMembershipFourLineFactorCoefficientZeroJets
      hlam hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum hdet henergy
        hdetNext henergyNext hfixed hPzero hself)

/-- The exact source-coordinate differential residual.  Once these four
coefficient functions have zero complete first jets on each allocation
line, finite-order Hadamard division supplies all four ordinary squares.
The structure says nothing about analytic-germ transport. -/
structure TwoFaceIdealMembershipFourLineCoefficientZeroJetData
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) : Prop where
  factor : ∀ j, FourLineAllBranchZeroJetData
    (d.twoFaceFourLineFactorNormalCoefficientIncrement
      lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
        hsum hdet henergy hdetNext henergyNext hfixed j)
  corrected : ∀ j, FourLineAllBranchZeroJetData
    (d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement
      lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
        hsum hdet henergy hdetNext henergyNext hfixed j)

/-- Minimal differential residual after the collision-safe factor-return
calculation: only the two current-energy corrected quadratic coefficients
still need all-four-line zero jets. -/
structure TwoFaceIdealMembershipFourLineCorrectedZeroJetData
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) : Prop where
  corrected : ∀ j, FourLineAllBranchZeroJetData
    (d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement
      lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
        hsum hdet henergy hdetNext henergyNext hfixed j)

/-- the first-derivative condition on the current-energy four-line jet:
the two corrected quadratic coefficients must have zero complete ambient
derivative at every point of each of the four allocation lines. Their
values are not included, because exact fixed return proves those
unconditionally. -/
structure TwoFaceIdealMembershipFourLineCorrectedDerivativeData
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) : Prop where
  linearAD : ∀ j : Fin 2, ∀ᶠ kt : SixNodeFourLineParameter in nhds 0,
    fderiv ℝ
      (d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement
        lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hdetNext henergyNext hfixed j)
      (((kt.1, 0), kt.2), kt.2) = 0
  linearAC : ∀ j : Fin 2, ∀ᶠ kt : SixNodeFourLineParameter in nhds 0,
    fderiv ℝ
      (d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement
        lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hdetNext henergyNext hfixed j)
      (((kt.1, kt.2), 0), kt.2) = 0
  linearBD : ∀ j : Fin 2, ∀ᶠ kt : SixNodeFourLineParameter in nhds 0,
    fderiv ℝ
      (d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement
        lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hdetNext henergyNext hfixed j)
      (((kt.1, 0), kt.2), 0) = 0
  linearBC : ∀ j : Fin 2, ∀ᶠ kt : SixNodeFourLineParameter in nhds 0,
    fderiv ℝ
      (d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement
        lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
          hsum hdet henergy hdetNext henergyNext hfixed j)
      (((kt.1, kt.2), 0), 0) = 0

/-- Exact fixed return supplies all four linewise values, reducing the
corrected zero-jet package to the derivative-only structure above. -/
theorem twoFaceIdealMembershipFourLineCorrectedZeroJetData_of_derivatives
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (hlinear : d.TwoFaceIdealMembershipFourLineCorrectedDerivativeData
      lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
        hsum hdet henergy hdetNext henergyNext hfixed) :
    d.TwoFaceIdealMembershipFourLineCorrectedZeroJetData
      lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
        hsum hdet henergy hdetNext henergyNext hfixed := by
  let insertAC : SixNodeFourLineParameter →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, kt.2), 0), kt.2)
  let insertAD : SixNodeFourLineParameter →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, 0), kt.2), kt.2)
  let insertBD : SixNodeFourLineParameter →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, 0), kt.2), 0)
  let insertBC : SixNodeFourLineParameter →
      SixNodeCubicGcdFourLineSource := fun kt ↦
    (((kt.1, kt.2), 0), 0)
  have hinsertAC : Tendsto insertAC (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertAC 0 := by
      dsimp only [insertAC]
      fun_prop
    simpa [show insertAC 0 = 0 by ext <;> simp [insertAC]] using h.tendsto
  have hinsertAD : Tendsto insertAD (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertAD 0 := by
      dsimp only [insertAD]
      fun_prop
    simpa [show insertAD 0 = 0 by ext <;> simp [insertAD]] using h.tendsto
  have hinsertBD : Tendsto insertBD (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertBD 0 := by
      dsimp only [insertBD]
      fun_prop
    simpa [show insertBD 0 = 0 by ext <;> simp [insertBD]] using h.tendsto
  have hinsertBC : Tendsto insertBC (nhds 0) (nhds 0) := by
    have h : ContinuousAt insertBC 0 := by
      dsimp only [insertBC]
      fun_prop
    simpa [show insertBC 0 = 0 by ext <;> simp [insertBC]] using h.tendsto
  have hnormalAC := d.eventually_twoFaceFourLineAC_factorNormal_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hself
  have hnormalAD := d.eventually_twoFaceFourLineAD_factorNormal_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hself
  have hnormalBD := d.eventually_twoFaceFourLineBD_factorNormal_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hself
  have hnormalBC := d.eventually_twoFaceFourLineBC_factorNormal_zero
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      hfixed hPzero hself
  have hvalueAC :=
    d.eventually_twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficient_value_zero_of_factorNormal
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
        henergyNext hfixed insertAC hinsertAC
        (by simpa only [insertAC] using hnormalAC)
  have hvalueAD :=
    d.eventually_twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficient_value_zero_of_factorNormal
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
        henergyNext hfixed insertAD hinsertAD
        (by simpa only [insertAD] using hnormalAD)
  have hvalueBD :=
    d.eventually_twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficient_value_zero_of_factorNormal
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
        henergyNext hfixed insertBD hinsertBD
        (by simpa only [insertBD] using hnormalBD)
  have hvalueBC :=
    d.eventually_twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficient_value_zero_of_factorNormal
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
        henergyNext hfixed insertBC hinsertBC
        (by simpa only [insertBC] using hnormalBC)
  exact { corrected := fun j ↦ {
    valueAD := by simpa only [insertAD] using hvalueAD j
    linearAD := hlinear.linearAD j
    valueAC := by simpa only [insertAC] using hvalueAC j
    linearAC := hlinear.linearAC j
    valueBD := by simpa only [insertBD] using hvalueBD j
    linearBD := hlinear.linearBD j
    valueBC := by simpa only [insertBC] using hvalueBC j
    linearBC := hlinear.linearBC j } }

/-- All four smooth source-coordinate square decompositions, conditional
only on their exact all-line zero jets. -/
theorem nonempty_twoFaceIdealMembershipFourLineCoefficientSquares_of_zeroJets
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (horder : lam gamma < lam beta)
    (hjets : d.TwoFaceIdealMembershipFourLineCoefficientZeroJetData
      lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
        hsum hdet henergy hdetNext henergyNext hfixed) :
    Nonempty (FourLinePairCoefficientSquareData
        (d.twoFaceFourLineFactorNormalCoefficientIncrement
          lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
            hsum hdet henergy hdetNext henergyNext hfixed)) ∧
      Nonempty (FourLinePairCoefficientSquareData
        (d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement
          lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
            hsum hdet henergy hdetNext henergyNext hfixed)) := by
  constructor
  · exact nonempty_fourLinePairCoefficientSquareData_of_zeroJets
      (fun j ↦ d.twoFaceFourLineFactorNormalCoefficientIncrement_contDiffAt_nine
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
          hdetNext henergyNext hfixed j) hjets.factor
  · exact nonempty_fourLinePairCoefficientSquareData_of_zeroJets
      (fun j ↦
        d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement_contDiffAt_nine
          hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
            hdetNext henergyNext hfixed horder j) hjets.corrected

/-- The four actual affine-coefficient squares are unconditional; the only
remaining differential input for the four-coefficient source package is
the corrected-quadratic all-line jet structure above. -/
theorem nonempty_twoFaceIdealMembershipFourLineCoefficientSquares_of_correctedZeroJets
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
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
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (horder : lam gamma < lam beta)
    (hcorrected : d.TwoFaceIdealMembershipFourLineCorrectedZeroJetData
      lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
        hsum hdet henergy hdetNext henergyNext hfixed) :
    Nonempty (FourLinePairCoefficientSquareData
        (d.twoFaceFourLineFactorNormalCoefficientIncrement
          lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
            hsum hdet henergy hdetNext henergyNext hfixed)) ∧
      Nonempty (FourLinePairCoefficientSquareData
        (d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement
          lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
            hsum hdet henergy hdetNext henergyNext hfixed)) := by
  have hfactor := d.twoFaceIdealMembershipFourLineFactorCoefficientZeroJets
    hlam hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum hdet henergy
      hdetNext henergyNext hfixed hPzero hself
  constructor
  · exact nonempty_fourLinePairCoefficientSquareData_of_zeroJets
      (fun j ↦ d.twoFaceFourLineFactorNormalCoefficientIncrement_contDiffAt_nine
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
          hdetNext henergyNext hfixed j) hfactor
  · exact nonempty_fourLinePairCoefficientSquareData_of_zeroJets
      (fun j ↦
        d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement_contDiffAt_nine
          hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
            hdetNext henergyNext hfixed horder j) hcorrected.corrected

/-- Both coefficient pairs have smooth four-line square decompositions as
soon as the eight corrected-quadratic linewise derivative identities are
supplied.  All linewise value identities and the factor pair are proved
internally from exact fixed return. -/
theorem nonempty_twoFaceIdealMembershipFourLineCoefficientSquares_of_correctedDerivatives
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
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
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (horder : lam gamma < lam beta)
    (hlinear : d.TwoFaceIdealMembershipFourLineCorrectedDerivativeData
      lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
        hsum hdet henergy hdetNext henergyNext hfixed) :
    Nonempty (FourLinePairCoefficientSquareData
        (d.twoFaceFourLineFactorNormalCoefficientIncrement
          lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
            hsum hdet henergy hdetNext henergyNext hfixed)) ∧
      Nonempty (FourLinePairCoefficientSquareData
        (d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement
          lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
            hsum hdet henergy hdetNext henergyNext hfixed)) := by
  apply d.nonempty_twoFaceIdealMembershipFourLineCoefficientSquares_of_correctedZeroJets
    hlam hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum hdet henergy
      hdetNext henergyNext hfixed hPzero hself horder
  exact d.twoFaceIdealMembershipFourLineCorrectedZeroJetData_of_derivatives
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
      henergyNext hfixed hPzero hself hlinear

/-- Both coefficient pairs admit the four required ordinary
source-coordinate square decompositions. The current-energy normalization
discharges internally the eight linewise derivative identities that appeared
in the conditional interface. -/
theorem nonempty_twoFaceIdealMembershipFourLineCoefficientSquares
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (d : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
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
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : d.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (horder : lam gamma < lam beta) :
    Nonempty (FourLinePairCoefficientSquareData
        (d.twoFaceFourLineFactorNormalCoefficientIncrement
          lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
            hsum hdet henergy hdetNext henergyNext hfixed)) ∧
      Nonempty (FourLinePairCoefficientSquareData
        (d.twoFaceFourLineIdealMembershipCorrectedQuadraticCoefficientIncrement
          lam base gamma beta pivot hlam hgb hgp hbp hbaseGamma hbaseBeta
            hsum hdet henergy hdetNext henergyNext hfixed)) := by
  apply d.nonempty_twoFaceIdealMembershipFourLineCoefficientSquares_of_correctedZeroJets
    hlam hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum hdet henergy
      hdetNext henergyNext hfixed hPzero hself horder
  exact {
    corrected := d.twoFaceIdealMembershipFourLineCorrectedQuadraticCoefficientZeroJets
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hdetNext
        henergyNext hfixed horder hPzero hself }

end SixNodeCubicGcdSplitRootData

end

end ProofProject
