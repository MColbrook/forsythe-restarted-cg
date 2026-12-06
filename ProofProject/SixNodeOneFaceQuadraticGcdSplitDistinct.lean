module

public import ProofProject.SixNodeQuadraticGcdTwoFaceReturnCompletionProvider

@[expose] public section


/-!
# Distinct split roots at a one-face quadratic-gcd collision

The existing two-face split constructor also applies when its two deleted
indices coincide.  This companion packages that observation and retains the
three root-distinctness facts needed by the signed one-face chart.
-/

namespace ProofProject

noncomputable section

open Polynomial Set

set_option maxHeartbeats 6000000

/-- A root-choice-free one-face quadratic-gcd split, retaining the common
factor root distinctness needed by the crossed-root chart. -/
theorem
    exists_sixNodeQuadraticGcdSplitRootData_of_oneFaceQuadraticGcd_distinct
    {lam base : Fin 6 → ℝ} {alpha : Fin 6}
    {G A B : Polynomial ℝ}
    (hord : SixNodeStrictOrder lam)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hG : G.IsMonicOfDegree 2)
    (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B) :
    ∃ r₀ r₁ a b : ℝ,
      ∃ split : SixNodeQuadraticGcdSplitRootData
          (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
            r₀ r₁ a b,
        r₀ ≠ r₁ ∧ r₀ ≠ a ∧ r₁ ≠ a ∧
          sixNodeQuadraticGcdSameLeft (split.root 0) =
            sixNodeCanonicalCubic lam base ∧
          sixNodeQuadraticGcdSameRight (split.root 0) =
            sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
  have htwoRetained : ∀ i, i ≠ alpha → i ≠ alpha → 0 < base i :=
    fun i hi _ ↦ hbaseRetained i hi
  have hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) :=
    sixNode_twoFace_base_cubicSigns hord hbaseAlpha hbaseAlpha
      htwoRetained hdet henergy hfixed
  obtain ⟨x, hx, y, hy, z, hz, hPfactor, hGcase⟩ :=
    monicQuadraticFactor_of_fixedSheetCubic hord
      (sixNodeCanonicalCubic_isMonicOfDegree lam base) hPsign hG hA hPA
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
        G * A = sixNodeCanonicalCubic lam base := hPA.symm
        _ = (X - C x) * (X - C y) * (X - C z) := hPfactor
        _ = G * (X - C z) := by rw [hGxy]
    have hxyNe : x ≠ y := ne_of_lt hxy
    have hxzNe : x ≠ z := ne_of_lt hxz
    have hyzNe : y ≠ z := ne_of_lt hyz
    obtain ⟨split, hPzero, hQzero⟩ :=
      exists_sixNodeQuadraticGcdSplitRootData_of_explicitQuadraticGcdRoots
        (gamma := alpha) (beta := alpha)
        hbaseAlpha hbaseAlpha htwoRetained henergy hfixed hPA hQB hcoprime
          hGxy hAform hBform hxyNe hxzNe hyzNe
    exact ⟨x, y, z, b, split, hxyNe, hxzNe, hyzNe, hPzero, hQzero⟩
  · have hAform : A = X - C y := by
      apply mul_left_cancel₀ hG.monic.ne_zero
      calc
        G * A = sixNodeCanonicalCubic lam base := hPA.symm
        _ = (X - C x) * (X - C y) * (X - C z) := hPfactor
        _ = G * (X - C y) := by rw [hGxz]; ring
    have hxzNe : x ≠ z := ne_of_lt hxz
    have hxyNe : x ≠ y := ne_of_lt hxy
    have hzyNe : z ≠ y := ne_of_gt hyz
    obtain ⟨split, hPzero, hQzero⟩ :=
      exists_sixNodeQuadraticGcdSplitRootData_of_explicitQuadraticGcdRoots
        (gamma := alpha) (beta := alpha)
        hbaseAlpha hbaseAlpha htwoRetained henergy hfixed hPA hQB hcoprime
          hGxz hAform hBform hxzNe hxyNe hzyNe
    exact ⟨x, z, y, b, split, hxzNe, hxyNe, hzyNe, hPzero, hQzero⟩
  · have hAform : A = X - C x := by
      apply mul_left_cancel₀ hG.monic.ne_zero
      calc
        G * A = sixNodeCanonicalCubic lam base := hPA.symm
        _ = (X - C x) * (X - C y) * (X - C z) := hPfactor
        _ = G * (X - C x) := by rw [hGyz]; ring
    have hyzNe : y ≠ z := ne_of_lt hyz
    have hyxNe : y ≠ x := ne_of_gt hxy
    have hzxNe : z ≠ x := ne_of_gt hxz
    obtain ⟨split, hPzero, hQzero⟩ :=
      exists_sixNodeQuadraticGcdSplitRootData_of_explicitQuadraticGcdRoots
        (gamma := alpha) (beta := alpha)
        hbaseAlpha hbaseAlpha htwoRetained henergy hfixed hPA hQB hcoprime
          hGyz hAform hBform hyzNe hyxNe hzxNe
    exact ⟨y, z, x, b, split, hyzNe, hyxNe, hzxNe, hPzero, hQzero⟩

end

end ProofProject
