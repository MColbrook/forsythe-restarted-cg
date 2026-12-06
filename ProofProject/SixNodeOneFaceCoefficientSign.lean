module

public import ProofProject.SixNodeOneFaceCoefficient

@[expose] public section


/-!
# Strict coefficient sign at every non-self-dual positive edge

The fixed six-node recovery formula supplies the positive five-node pair.
Its retained root lies in the open complementary gap.  The actual square
coefficient is therefore strictly negative in either edge orientation.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 10000000

theorem sixNodeOneFace_fixedRecovery_and_retainedRoot_ne_nodes
    {lam base : Fin 6 → ℝ} {alpha : Fin 6} {theta : ℝ}
    (hlam : Function.Injective lam)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C theta) * (X - C (lam alpha)))
    (hgap : theta ≠ lam alpha) :
    (∀ i, sixNodeFaceRestriction alpha base i =
      fiveNodeNodalWeight (sixNodeFaceSpectrum alpha lam) i *
        (sixNodeFaceSpectrum alpha lam i - theta) *
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam base)).eval
            (sixNodeFaceSpectrum alpha lam i)) ∧
      (∀ i, theta ≠ lam i) := by
  have hweight := sixNodeFixedFactorWeight_explicit_eq_of_regular hlam hdet henergy hfixed
  rw [hK] at hweight
  constructor
  · intro i
    have hi := congrFun hweight (alpha.succAbove i)
    dsimp only [sixNodeFixedFactorWeight] at hi
    rw [fiveNodeNodalWeight_face_eq_gap_mul_sixNodeNodalWeight hlam alpha i]
    change base (alpha.succAbove i) = _
    rw [← hi]
    simp only [eval_mul, eval_sub, eval_X, eval_C]
    dsimp only [sixNodeFaceSpectrum]
    ring
  · intro i htheta
    by_cases hi : i = alpha
    · exact hgap (htheta.trans (congrArg lam hi))
    have hw := congrFun hweight i
    simp [sixNodeFixedFactorWeight, htheta] at hw
    exact (hbaseRetained i hi).ne' hw.symm

theorem sixNodeOneFaceCoefficient_recoveredCoefficient_neg_of_nonSelfDual
    (upper : Bool) {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho sigma : ℝ}
    (hord : SixNodeStrictOrder lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base = (X - C rho) * (X - C sigma))
    (hrho : rho ∈ Icc (lam 1) (lam 2)) (hsigma : sigma ∈ Icc (lam 3) (lam 4))
    (hdeleted : (if upper then sigma else rho) = lam alpha)
    (hself : sixNodeCanonicalCubic lam base ≠
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
    {A M F : SixNodeOneFaceWeightChartSpace alpha → ℝ}
    (hA : AnalyticAt ℝ A 0)
    (hdecomp : ∀ᶠ p in nhds 0,
      sixNodeOneFaceCoefficientDeletedSource upper lam base alpha pivot p =
        sixNodeOneFaceCoefficientRetainedNormal upper lam base alpha pivot p ^ 2 * A p +
          p.2 ^ 2 * sixNodeOneFaceCoefficientRetainedNormal upper lam base alpha pivot p *
            sixNodeOneFaceCoefficientRetainedNormal (!upper) lam base alpha pivot p * M p +
          p.2 ^ 2 * sixNodeOneFaceCoefficientRetainedNormal (!upper) lam base alpha pivot p ^ 2 * F p) :
    A 0 < 0 := by
  let P := sixNodeCanonicalCubic lam base
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam base)
  let H := threeStepWeightEnergy lam base
  let theta := if upper then rho else sigma
  have hrs : rho < sigma := hrho.2.trans_lt (hord.2.2.1.trans_le hsigma.1)
  have hgap : theta ≠ lam alpha := by
    cases upper
    · change rho = lam alpha at hdeleted
      exact hdeleted ▸ hrs.ne'
    · change sigma = lam alpha at hdeleted
      exact hdeleted ▸ hrs.ne
  have hKface : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C theta) * (X - C (lam alpha)) := by
    cases upper
    · change rho = lam alpha at hdeleted
      simpa only [theta, Bool.false_eq_true, ↓reduceIte, hdeleted, mul_comm] using hK
    · change sigma = lam alpha at hdeleted
      simpa only [theta, ↓reduceIte, hdeleted] using hK
  obtain ⟨hrecovery, hthetaNodes⟩ := sixNodeOneFace_fixedRecovery_and_retainedRoot_ne_nodes
    hord.injective hbaseRetained hdet henergy hfixed hKface hgap
  obtain ⟨hw, heval, hreturn, horder⟩ := sixNodeOneFaceCoefficient_regular_faceData upper
    hord.injective hbaseAlpha hbaseRetained hdet henergy hdetNext henergyNext
      hfixed hK hrs hdeleted
  have hsumFace : ∑ i : Fin 5, sixNodeFaceRestriction alpha base i = 1 := by
    rwa [sum_fin_six_eq_face_of_eq_zero alpha base hbaseAlpha] at hsum
  have hH : 0 < H := sixNode_twoFace_base_energy_pos hbaseAlpha hbaseAlpha
    (fun i hi _ ↦ hbaseRetained i hi) henergy
  have hfactor : P * Q - C H = Lagrange.nodal Finset.univ (sixNodeFaceSpectrum alpha lam) *
      (X - C (lam alpha)) := by
    dsimp only [P, Q, H]
    rw [hfixed, add_sub_cancel_right, sixNodeNodalPolynomial_eq_face_mul alpha lam, mul_comm]
  have hcoefficient := sixNodeOneFaceCoefficient_recoveredCoefficient_eq_neg_curvature upper
    hord.injective hap hbaseAlpha hw hsumFace heval hreturn horder
      (sixNodeCanonicalCubic_isMonicOfDegree _ _) (sixNodeCanonicalCubic_isMonicOfDegree _ _)
        hself hH hfactor hrecovery hgap.symm hA hdecomp
  have hPsign : SixNodeFixedSheetCubicSigns lam P := sixNode_twoFace_base_cubicSigns
    hord hbaseAlpha hbaseAlpha (fun i hi _ ↦ hbaseRetained i hi) hdet henergy hfixed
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
  obtain ⟨hPrho, hQrho⟩ := fixedSheetCubic_eval_pos_on_closedLowerRootGap
    hord hH hfixed hPsign hQsign hrho
  obtain ⟨hPsigma, hQsigma⟩ := fixedSheetCubic_eval_neg_on_closedUpperRootGap
    hord hH hfixed hPsign hQsign hsigma
  have hD : fiveNodeCompletedNodalPolynomial (sixNodeFaceSpectrum alpha lam) (lam alpha) =
      sixNodeNodalPolynomial lam := by
    rw [fiveNodeCompletedNodalPolynomial_eq_lagrange,
      sixNodeNodalPolynomial_eq_face_mul alpha lam, mul_comm]
  have hcurvature : 0 < fiveNodeMissingRootCurvature P Q
      (fiveNodeCompletedNodalPolynomial (sixNodeFaceSpectrum alpha lam) (lam alpha))
        H theta (lam alpha) := by
    rw [hD]
    cases upper
    · change rho = lam alpha at hdeleted
      have hopen : sigma ∈ Ioo (lam 3) (lam 4) :=
        ⟨lt_of_le_of_ne hsigma.1 (hthetaNodes 3).symm,
          lt_of_le_of_ne hsigma.2 (hthetaNodes 4)⟩
      change 0 < fiveNodeMissingRootCurvature P Q (sixNodeNodalPolynomial lam) H sigma (lam alpha)
      rw [← hdeleted, fiveNodeMissingRootCurvature_eq_firstRootCurvature_swapped]
      exact sixNodeFirstRootCurvature_pos hH
        (sixNodeNodalPolynomial_pos_on_three_four hord hopen) hPrho hQrho hPsigma hQsigma
    · change sigma = lam alpha at hdeleted
      have hopen : rho ∈ Ioo (lam 1) (lam 2) :=
        ⟨lt_of_le_of_ne hrho.1 (hthetaNodes 1).symm,
          lt_of_le_of_ne hrho.2 (hthetaNodes 2)⟩
      change 0 < fiveNodeMissingRootCurvature P Q (sixNodeNodalPolynomial lam) H rho (lam alpha)
      rw [← hdeleted, fiveNodeMissingRootCurvature_eq_secondRootCurvature]
      exact sixNodeSecondRootCurvature_pos hH
        (sixNodeNodalPolynomial_pos_on_one_two hord hopen) hPrho hQrho hPsigma hQsigma
  rw [hcoefficient]
  exact neg_neg_of_pos (div_pos hcurvature (pow_pos (abs_pos.mpr (sub_ne_zero.mpr hgap.symm)) 3))

end

end ProofProject
