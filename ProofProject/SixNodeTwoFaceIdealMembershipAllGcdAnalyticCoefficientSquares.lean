module

public import ProofProject.SixNodeIdealMembershipQuadraticGcdRawAnalyticCoefficientSquares
public import ProofProject.SixNodeTwoFaceCubicGcdRawAnalyticCoefficientSquares
public import ProofProject.SixNodeCubicGcdTrichotomy
public import ProofProject.SixNodeQuadraticGcdTwoFaceReturnCompletionProvider

@[expose] public section


/-!
# Coefficient squares on every two-face factor-allocation stratum

This module gives the coprime, linear-GCD, proper quadratic-GCD, and
self-dual cubic-GCD calculations behind one endpoint theorem. The
conclusion is stated in the actual lower raw chart.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 12000000

/-- At every regular two-face fixed-sheet state, all four coefficient
increments in lie in the square of the actual affine-normal ideal.
The proof exhausts the four possible GCD strata of the consecutive monic
cubics. -/
theorem sixNode_twoFaceIdealMembershipRawAnalyticCoefficientSquares_actual
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (horder : lam gamma < lam beta)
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
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)) :
    (∀ j : Fin 2,
      sixNodeSignedEndpointLowerRawFactorNormalCoefficientIncrementGerm
            (gamma := gamma) (beta := beta) (pivot := pivot)
              hord.injective hdet henergy hdetNext henergyNext hfixed j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hord.injective hdet henergy hdetNext) ^ 2) ∧
      (∀ j : Fin 2,
        sixNodeSignedEndpointLowerRawQuadraticCoefficientIncrementGerm
              (gamma := gamma) (beta := beta) (pivot := pivot)
                hord.injective hdet henergy hdetNext henergyNext hfixed j +
          sixNodeSignedEndpointLowerRawIdealMembershipQuadraticCorrectionGerm
            (pivot := pivot) hord.injective hdet henergy hdetNext j ∈
        (sixNodeSignedEndpointLowerRawFactorNormalCoefficientIdeal
          (gamma := gamma) (beta := beta) (pivot := pivot)
            hord.injective hdet henergy hdetNext) ^ 2) := by
  let P := sixNodeCanonicalCubic lam base
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam base)
  have hP : P.IsMonicOfDegree 3 :=
    sixNodeCanonicalCubic_isMonicOfDegree lam base
  have hQ : Q.IsMonicOfDegree 3 :=
    sixNodeCanonicalCubic_isMonicOfDegree lam
      (threeStepWeightMap lam base)
  have henergyPos : 0 < threeStepWeightEnergy lam base :=
    sixNode_twoFace_base_energy_pos hbaseGamma hbaseBeta
      hbaseRetained henergy
  have hPsign : SixNodeFixedSheetCubicSigns lam P := by
    simpa only [P] using
      (sixNode_twoFace_base_cubicSigns hord hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hfixed)
  by_cases hself : P = Q
  · obtain ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, split, hPzero⟩ :=
      exists_sixNodeCubicGcdSplitRootData_of_selfDualFixedSheet
        hord henergyPos hfixed (by simpa only [P, Q] using hself.symm) hPsign
    have hr₀r₁lt : r₀ < r₁ :=
      hr₀.2.trans (hord.2.1.trans hr₁.1)
    have hr₁r₂lt : r₁ < r₂ :=
      hr₁.2.trans (hord.2.2.2.1.trans hr₂.1)
    exact split.twoFaceIdealMembershipRawAnalyticCoefficientSquares_actual
      hord hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained hsum hdet
        henergy hdetNext henergyNext hfixed
          (by simpa only [P, Q] using hself.symm)
            (ne_of_lt hr₀r₁lt)
            (ne_of_lt (hr₀r₁lt.trans hr₁r₂lt))
            (ne_of_lt hr₁r₂lt) hPzero horder
  · rcases monicCubic_coprime_or_linearGcd_or_quadraticGcd
        hP hQ hself with hcoprime | hlinear | hquadratic
    · have hNrank : Module.finrank ℝ
          (LinearMap.range
            (sixNodeCubicFactorizationNormalMap P Q)) = 2 :=
        finrank_range_sixNodeCubicFactorizationNormalMap_of_coprime
          hP hQ hcoprime
      exact
        sixNodeSignedEndpointLowerRawIdealMembershipAnalyticCoefficientSquares_of_factorizationNormalRankTwo
          hord.injective hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained
            hsum hdet henergy hdetNext henergyNext hfixed horder
              (by simpa only [P, Q] using hNrank)
    · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hAB⟩ := hlinear
      have hNrank : Module.finrank ℝ
          (LinearMap.range
            (sixNodeCubicFactorizationNormalMap P Q)) = 2 :=
        finrank_range_sixNodeCubicFactorizationNormalMap_of_linear_gcd
          hP hG hA hB hPA hQB hAB
      exact
        sixNodeSignedEndpointLowerRawIdealMembershipAnalyticCoefficientSquares_of_factorizationNormalRankTwo
          hord.injective hgb hgp hbp hbaseGamma hbaseBeta hbaseRetained
            hsum hdet henergy hdetNext henergyNext hfixed horder
              (by simpa only [P, Q] using hNrank)
    · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hAB⟩ := hquadratic
      obtain ⟨x, hx, y, hy, z, hz, hPfactor, hGcase⟩ :=
        monicQuadraticFactor_of_fixedSheetCubic hord hP hPsign
          hG hA hPA
      have hxy : x < y := hx.2.trans (hord.2.1.trans hy.1)
      have hyz : y < z := hy.2.trans (hord.2.2.2.1.trans hz.1)
      have hxz : x < z := hxy.trans hyz
      obtain ⟨k, hBk⟩ := Polynomial.isMonicOfDegree_one_iff.mp hB
      let b := -k
      have hBform : B = X - C b := by
        rw [hBk]
        simp only [b, map_neg, sub_neg_eq_add]
      rcases hGcase with hGxy | hGxz | hGyz
      · have hAform : A = X - C z := by
          apply mul_left_cancel₀ hG.monic.ne_zero
          calc
            G * A = P := hPA.symm
            _ = (X - C x) * (X - C y) * (X - C z) := hPfactor
            _ = G * (X - C z) := by rw [hGxy]
        have hxyNe : x ≠ y := ne_of_lt hxy
        have hxzNe : x ≠ z := ne_of_lt hxz
        have hyzNe : y ≠ z := ne_of_lt hyz
        obtain ⟨split, hPzero, hQzero⟩ :=
          exists_sixNodeQuadraticGcdSplitRootData_of_explicitQuadraticGcdRoots
            hbaseGamma hbaseBeta hbaseRetained henergy hfixed
              (by simpa only [P] using hPA)
              (by simpa only [Q] using hQB) hAB hGxy hAform hBform
                hxyNe hxzNe hyzNe
        exact split.twoFaceIdealMembershipRawAnalyticCoefficientSquares_actual
          hxyNe hxzNe hyzNe hord.injective hgb hgp hbp horder
            hbaseGamma hbaseBeta hbaseRetained hsum hdet henergy hdetNext
              henergyNext hfixed hG hA hB
                (by simpa only [P] using hPA)
                (by simpa only [Q] using hQB) hAB hPzero hQzero
      · have hAform : A = X - C y := by
          apply mul_left_cancel₀ hG.monic.ne_zero
          calc
            G * A = P := hPA.symm
            _ = (X - C x) * (X - C y) * (X - C z) := hPfactor
            _ = G * (X - C y) := by rw [hGxz]; ring
        have hxzNe : x ≠ z := ne_of_lt hxz
        have hxyNe : x ≠ y := ne_of_lt hxy
        have hzyNe : z ≠ y := ne_of_gt hyz
        obtain ⟨split, hPzero, hQzero⟩ :=
          exists_sixNodeQuadraticGcdSplitRootData_of_explicitQuadraticGcdRoots
            hbaseGamma hbaseBeta hbaseRetained henergy hfixed
              (by simpa only [P] using hPA)
              (by simpa only [Q] using hQB) hAB hGxz hAform hBform
                hxzNe hxyNe hzyNe
        exact split.twoFaceIdealMembershipRawAnalyticCoefficientSquares_actual
          hxzNe hxyNe hzyNe hord.injective hgb hgp hbp horder
            hbaseGamma hbaseBeta hbaseRetained hsum hdet henergy hdetNext
              henergyNext hfixed hG hA hB
                (by simpa only [P] using hPA)
                (by simpa only [Q] using hQB) hAB hPzero hQzero
      · have hAform : A = X - C x := by
          apply mul_left_cancel₀ hG.monic.ne_zero
          calc
            G * A = P := hPA.symm
            _ = (X - C x) * (X - C y) * (X - C z) := hPfactor
            _ = G * (X - C x) := by rw [hGyz]; ring
        have hyzNe : y ≠ z := ne_of_lt hyz
        have hyxNe : y ≠ x := ne_of_gt hxy
        have hzxNe : z ≠ x := ne_of_gt hxz
        obtain ⟨split, hPzero, hQzero⟩ :=
          exists_sixNodeQuadraticGcdSplitRootData_of_explicitQuadraticGcdRoots
            hbaseGamma hbaseBeta hbaseRetained henergy hfixed
              (by simpa only [P] using hPA)
              (by simpa only [Q] using hQB) hAB hGyz hAform hBform
                hyzNe hyxNe hzxNe
        exact split.twoFaceIdealMembershipRawAnalyticCoefficientSquares_actual
          hyzNe hyxNe hzxNe hord.injective hgb hgp hbp horder
            hbaseGamma hbaseBeta hbaseRetained hsum hdet henergy hdetNext
              henergyNext hfixed hG hA hB
                (by simpa only [P] using hPA)
                (by simpa only [Q] using hQB) hAB hPzero hQzero

end

end ProofProject
