module

public import ProofProject.SixNodeUpperFaceCoefficientQuadraticGcdFixedUnionSquare
public import ProofProject.SixNodeUpperFaceCoefficientRawSourceRankTwoSquare
public import ProofProject.SixNodeTwoFaceIdealMembershipAllGcdAnalyticCoefficientSquares

@[expose] public section


/-!
# The upper fixed-union square on every non-self-dual stratum

The coprime and linear-GCD cases have rank-two factorisation normal. The
proper quadratic-GCD case is supplied by the horizontal normal-crossing
argument. A neutral external mode excludes the remaining self-dual cubic
case before this theorem is used by the completion-level provider.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 16000000
set_option maxRecDepth 12000

/-- Every non-self-dual two-face fixed-sheet state satisfies the upper
fixed-union square. -/
theorem
    analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientRawSourceDifference_fixedUnion_of_nonSelfDual
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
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
    (hself : sixNodeCanonicalCubic lam base ≠
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    AnalyticPairSquareMembershipAt
      (sixNodeUpperFaceCoefficientRawSourceDifference lam base gamma beta pivot)
      (sixNodeUpperFaceCoefficientFixedLowerGenerator lam base gamma beta pivot)
      (sixNodeUpperFaceCoefficientFixedUpperGenerator lam base gamma beta pivot) 0 := by
  let P := sixNodeCanonicalCubic lam base
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam base)
  have hP : P.IsMonicOfDegree 3 :=
    sixNodeCanonicalCubic_isMonicOfDegree lam base
  have hQ : Q.IsMonicOfDegree 3 :=
    sixNodeCanonicalCubic_isMonicOfDegree lam
      (threeStepWeightMap lam base)
  have hPsign : SixNodeFixedSheetCubicSigns lam P := by
    simpa only [P] using
      (sixNode_twoFace_base_cubicSigns hord hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hfixed)
  rcases monicCubic_coprime_or_linearGcd_or_quadraticGcd
      hP hQ (by simpa only [P, Q] using hself) with
      hcoprime | hlinear | hquadratic
  · have hNrank : Module.finrank ℝ
        (LinearMap.range
          (sixNodeCubicFactorizationNormalMap P Q)) = 2 :=
      finrank_range_sixNodeCubicFactorizationNormalMap_of_coprime
        hP hQ hcoprime
    exact
      analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientRawSourceDifference_fixedUnion_of_factorizationNormalRankTwo
        hord hsum hdet henergy hdetNext henergyNext hfixed hgb hgp hbp
          hbaseGamma hbaseBeta hbaseRetained horder
            (by simpa only [P, Q] using hNrank)
  · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hAB⟩ := hlinear
    have hNrank : Module.finrank ℝ
        (LinearMap.range
          (sixNodeCubicFactorizationNormalMap P Q)) = 2 :=
      finrank_range_sixNodeCubicFactorizationNormalMap_of_linear_gcd
        hP hG hA hB hPA hQB hAB
    exact
      analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientRawSourceDifference_fixedUnion_of_factorizationNormalRankTwo
        hord hsum hdet henergy hdetNext henergyNext hfixed hgb hgp hbp
          hbaseGamma hbaseBeta hbaseRetained horder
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
      exact
        split.analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientRawSourceDifference_fixedUnion
          hxyNe hxzNe hyzNe hord hgb hgp hbp horder hbaseGamma
            hbaseBeta hbaseRetained hsum hdet henergy hdetNext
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
      exact
        split.analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientRawSourceDifference_fixedUnion
          hxzNe hxyNe hzyNe hord hgb hgp hbp horder hbaseGamma
            hbaseBeta hbaseRetained hsum hdet henergy hdetNext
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
      exact
        split.analyticPairSquareMembershipAt_sixNodeUpperFaceCoefficientRawSourceDifference_fixedUnion
          hyzNe hyxNe hzxNe hord hgb hgp hbp horder hbaseGamma
            hbaseBeta hbaseRetained hsum hdet henergy hdetNext
              henergyNext hfixed hG hA hB
                (by simpa only [P] using hPA)
                (by simpa only [Q] using hQB) hAB hPzero hQzero

end

end ProofProject
