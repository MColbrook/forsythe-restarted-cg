module

public import ProofProject.SixNodeUpperFaceCoefficientRecoveredCoefficientSign
public import ProofProject.SixNodeFiveNodeFacePositiveReference
public import ProofProject.SixNodeQuadraticGcdAllocationReconstruction
public import ProofProject.SixNodeFixedSheetCubicRootGeometry

@[expose] public section


/-!
# Strict coefficient sign at a four-node endpoint

All positive face approximants and the closed-gap curvature bound are
constructed from the actual fixed six-node base. Thus the negative sign
of the recovered intrinsic coefficient is a conclusion, not an additional
source hypothesis. Coprimality is not assumed.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private theorem lowerSecondKindInterlacing_of_upperFace
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {beta : Fin 6} (hbeta : beta = 3 ∨ beta = 4)
    {P : ℝ[X]} (hP : P.IsMonicOfDegree 3)
    (hsign : SixNodeFixedSheetCubicSigns lam P) :
    FiveNodeCubicLowerSecondKindInterlacing
      (sixNodeFaceSpectrum beta lam) (lam beta) P := by
  obtain ⟨a, ha, b, hb, c, hc, hfac⟩ :=
    monicCubic_factor_of_sixNodeFixedSheetCubicSigns hord hP hsign
  rcases hbeta with rfl | rfl
  · refine ⟨a, b, c, hfac, ?_, ?_, ?_, hb.2, ?_⟩
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using ha
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using
        And.intro hb.1 (hb.2.trans hord.2.2.2.1)
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hc
    · exact hord.2.2.2.1.trans hc.1
  · refine ⟨a, b, c, hfac, ?_, ?_, ?_, ?_, hc.1⟩
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using ha
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using hb
    · simpa [sixNodeFaceSpectrum, Fin.succAbove] using
        And.intro (hord.2.2.2.1.trans hc.1) hc.2
    · exact hb.2.trans hord.2.2.2.1

theorem sixNodeUpperFaceCoefficient_recoveredCoefficient_neg_at_twoFace
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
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
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hself : sixNodeCanonicalCubic lam base ≠
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
    {coeffA coeffMixed f₂ : SixNodeUpperFaceCoefficientConcreteChart gamma beta → ℝ}
    (hcoeffA : AnalyticAt ℝ coeffA 0)
    (hdecomp : ∀ᶠ x in nhds 0,
      sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot x =
        sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x *
            sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x ^ 2 * coeffA x +
          sixNodeUpperFaceCoefficientPivotD lam base gamma beta pivot x * x.2 ^ 2 *
            sixNodeUpperFaceCoefficientPhysicalA lam base gamma beta pivot x *
            sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot x * coeffMixed x +
          x.2 ^ 2 * sixNodeUpperFaceCoefficientPhysicalQ lam base gamma beta pivot x ^ 2 * f₂ x) :
    coeffA 0 < 0 := by
  let P := sixNodeCanonicalCubic lam base
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam base)
  let H := threeStepWeightEnergy lam base
  let mu := sixNodeFaceSpectrum beta lam
  let wf := sixNodeFaceRestriction beta base
  have hP : P.IsMonicOfDegree 3 := sixNodeCanonicalCubic_isMonicOfDegree _ _
  have hQ : Q.IsMonicOfDegree 3 := sixNodeCanonicalCubic_isMonicOfDegree _ _
  have hH : 0 < H :=
    sixNode_twoFace_base_energy_pos hbaseGamma hbaseBeta hbaseRetained henergy
  have hPsign : SixNodeFixedSheetCubicSigns lam P :=
    sixNode_twoFace_base_cubicSigns hord hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hfixed
  have hprod (i : Fin 6) : P.eval (lam i) * Q.eval (lam i) = H :=
    sixNode_product_at_nodes_of_fixedSheet hfixed i
  have hQsign : SixNodeFixedSheetCubicSigns lam Q := by
    rcases hPsign with ⟨h0, h1, h2, h3, h4, h5⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · nlinarith [hprod 0]
    · nlinarith [hprod 1]
    · nlinarith [hprod 2]
    · nlinarith [hprod 3]
    · nlinarith [hprod 4]
    · nlinarith [hprod 5]
  have hmuOrder : FiveNodeStrictOrder mu := by
    rcases hbeta with rfl | rfl
    · simpa [mu, FiveNodeStrictOrder, sixNodeFaceSpectrum, Fin.succAbove] using
        And.intro hord.1 (And.intro hord.2.1
          (And.intro (hord.2.2.1.trans hord.2.2.2.1) hord.2.2.2.2))
    · simpa [mu, FiveNodeStrictOrder, sixNodeFaceSpectrum, Fin.succAbove] using
        And.intro hord.1 (And.intro hord.2.1
          (And.intro hord.2.2.1 (hord.2.2.2.1.trans hord.2.2.2.2)))
  have hmu1 : mu 1 = lam 1 := by
    rcases hbeta with rfl | rfl <;> simp [mu, sixNodeFaceSpectrum, Fin.succAbove]
  have hmu2 : mu 2 = lam 2 := by
    rcases hbeta with rfl | rfl <;> simp [mu, sixNodeFaceSpectrum, Fin.succAbove]
  have hgap : lam 2 < lam beta := by
    rcases hbeta with rfl | rfl
    · exact hord.2.2.1
    · exact hord.2.2.1.trans hord.2.2.2.1
  have horder : lam gamma < lam beta := by
    rcases hgamma with rfl | rfl
    · exact hord.2.1.trans hgap
    · exact hgap
  have hsigma : lam beta ∈ Icc (lam 3) (lam 4) := by
    rcases hbeta with rfl | rfl
    · exact ⟨le_rfl, hord.2.2.2.1.le⟩
    · exact ⟨hord.2.2.2.1.le, le_rfl⟩
  obtain ⟨theta₀, htheta₀, w₀, hw₀, hmass₀, hrec₀⟩ :=
    sixNode_exists_positive_lowerFaceReference hord hQ hQsign hsigma rfl
  have hnonneg : ∀ i, 0 ≤ base i := by
    intro i
    by_cases hig : i = gamma
    · simpa [hig, hbaseGamma]
    by_cases hib : i = beta
    · simpa [hib, hbaseBeta]
    exact (hbaseRetained i hig hib).le
  have hwf : ∀ i, 0 ≤ wf i := fun i ↦ hnonneg (beta.succAbove i)
  have hmass : ∑ i : Fin 5, wf i = 1 := by
    rw [sum_fin_six_eq_face_of_eq_zero beta base hbaseBeta] at hsum
    exact hsum
  have hK := sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
    hord.injective hdet henergy hgb hbaseGamma hbaseBeta
  have hweight := sixNodeFixedFactorWeight_explicit_eq_of_regular
    hord.injective hdet henergy hfixed
  have hrec : ∀ i, wf i = fiveNodeNodalWeight mu i *
      (mu i - lam gamma) * Q.eval (mu i) := by
    intro i
    have hi := congrFun hweight (beta.succAbove i)
    rw [hK] at hi
    dsimp only [sixNodeFixedFactorWeight] at hi
    rw [show fiveNodeNodalWeight mu i =
      (mu i - lam beta) * sixNodeNodalWeight lam (beta.succAbove i) from
        fiveNodeNodalWeight_face_eq_gap_mul_sixNodeNodalWeight hord.injective beta i]
    change base (beta.succAbove i) = _
    rw [← hi]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    change _ = (lam (beta.succAbove i) - lam beta) *
      sixNodeNodalWeight lam (beta.succAbove i) *
      (lam (beta.succAbove i) - lam gamma) * _
    dsimp only [Q, mu, sixNodeFaceSpectrum]
    ring
  obtain ⟨weights, pivots, hweights, hpivots, hpositive, hweightsSum, hrecovery⟩ :=
    fiveNode_recoveredFixedPair_exists_positive_approximation
      hwf hmass hw₀ hmass₀ hrec hrec₀
  have hpivotsIoo : ∀ n, pivots n ∈ Ioo (lam 1) (lam 2) := by
    intro n
    have hclosed := fiveNode_recoveredPivot_mem_lower_Icc_of_positive_reference
      (fun i ↦ (hpositive n i).le) hw₀ htheta₀ (hrecovery n) hrec₀
    have hne := fiveNode_positive_recovery_parameter_ne_nodes
      (hpositive n) (hrecovery n)
    have hopen := And.intro (lt_of_le_of_ne hclosed.1 (hne 1).symm)
      (lt_of_le_of_ne hclosed.2 (hne 2))
    change pivots n ∈ Ioo (mu 1) (mu 2) at hopen
    simpa only [hmu1, hmu2] using hopen
  obtain ⟨c0, hc0, hcurvature⟩ :=
    exists_fiveNodeMissingRootCurvature_lower_closed_uniform_factor hmuOrder
      (lowerSecondKindInterlacing_of_upperFace hord hbeta hP hPsign)
      (lowerSecondKindInterlacing_of_upperFace hord hbeta hQ hQsign) hH
  have hfactorPolynomial : P * Q - C H =
      Lagrange.nodal Finset.univ mu * (X - C (lam beta)) := by
    change sixNodeCanonicalCubic lam base *
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) - C H = _
    rw [hfixed]
    change sixNodeNodalPolynomial lam + C H - C H = _
    rw [add_sub_cancel_right, sixNodeNodalPolynomial_eq_face_mul beta lam, mul_comm]
  apply sixNodeUpperFaceCoefficient_recoveredCoefficient_neg_of_positive_face_approximation
    hord.injective hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy
      hdetNext henergyNext hfixed horder hgap hP hQ hself hH hc0
        hfactorPolynomial weights pivots hweights hpivots hpositive hweightsSum
          hrecovery hpivotsIoo ?_ hcoeffA hdecomp
  simpa only [← hmu1, ← hmu2] using hcurvature

end

end ProofProject
