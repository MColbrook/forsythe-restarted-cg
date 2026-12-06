module

public import ProofProject.SixNodePositiveCubicGcdProbeDeterminant
public import ProofProject.SixNodeCompletionPositiveSelfDualDeterminantClosure

@[expose] public section


/-!
# Concrete positive self-dual cubic-gcd determinant provider

The named recovered-quadratic roots lie in the two positive nodal gaps.
The common cubic is nonzero there, so none of its three roots can also be
a root of the recovered quadratic. The concrete probe determinant theorem
therefore supplies the completion coefficient witness.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators Interval

set_option maxHeartbeats 4000000

/-- The positive self-dual coefficient-determinant residual is fully
discharged by the explicit cubic-gcd probe calculation. -/
theorem sixNodePositiveSelfDualCubicGcdCoefficientDeterminantProvider_actual :
    SixNodePositiveSelfDualCubicGcdCoefficientDeterminantProvider := by
  intro lam base hord hbasePos hbaseSum hbaseFixed hself rho sigma hK hrs
    r₀ r₁ r₂ split hr₀r₁ hr₀r₂ hr₁r₂ hPzero
  obtain ⟨hrho, hsigma⟩ :=
    sixNode_positiveFixedSheet_namedRoots_mem_Ioo
      hord hbasePos hbaseFixed hrs hK
  have henergyPos : 0 < threeStepWeightEnergy lam base :=
    sixNode_threeStepWeightEnergy_pos_of_positive hord.injective hbasePos
  obtain ⟨hPsign, hQsign⟩ :=
    sixNodeCanonicalFixedSheet_cubicSigns hord hbasePos hbaseFixed
  obtain ⟨hGrhoPos, _hQrhoPos, hGsigmaNeg, _hQsigmaNeg⟩ :=
    sixNode_fixedSheetCubicSigns_at_rootGaps
      hord henergyPos hbaseFixed hPsign hQsign hrho hsigma
  have hGrho : (sixNodeCanonicalCubic lam base).eval rho ≠ 0 :=
    hGrhoPos.ne'
  have hGsigma : (sixNodeCanonicalCubic lam base).eval sigma ≠ 0 :=
    hGsigmaNeg.ne
  have hGfactor : sixNodeCanonicalCubic lam base =
      (X - C r₀) * (X - C r₁) * (X - C r₂) := by
    rw [← hPzero]
    exact split.positiveCubic_zero
  have hG₀ : (sixNodeCanonicalCubic lam base).eval r₀ = 0 := by
    simp [hGfactor]
  have hG₁ : (sixNodeCanonicalCubic lam base).eval r₁ = 0 := by
    simp [hGfactor]
  have hG₂ : (sixNodeCanonicalCubic lam base).eval r₂ = 0 := by
    simp [hGfactor]
  have hKne {r : ℝ}
      (hGr : (sixNodeCanonicalCubic lam base).eval r = 0) :
      (sixNodeExplicitRecoveredQuadratic lam base).eval r ≠ 0 := by
    intro hKr
    rw [hK] at hKr
    simp only [eval_mul, eval_sub, eval_X, eval_C] at hKr
    rcases mul_eq_zero.mp hKr with hr | hr
    · have hre : r = rho := sub_eq_zero.mp hr
      rw [hre] at hGr
      exact hGrho hGr
    · have hre : r = sigma := sub_eq_zero.mp hr
      rw [hre] at hGr
      exact hGsigma hGr
  have hK₀ := hKne hG₀
  have hK₁ := hKne hG₁
  have hK₂ := hKne hG₂
  obtain ⟨coeff⟩ := split.exists_positiveFourLineCurrentNormalCoefficientData
    hord.injective hbasePos hbaseSum hbaseFixed hPzero hself hK hrs
  refine ⟨coeff, ?_⟩
  exact coeff.determinant_ne_zero_actual hself hPzero hK hrs
    hK₀ hK₁ hK₂ hGrho hGsigma hr₀r₁ hr₀r₂ hr₁r₂

/-- Completion four-line closure with no remaining positive
self-dual local-algebra hypothesis. -/
theorem sixNodePositiveSelfDualCubicGcdFourLineClosureProvider_actual :
    SixNodePositiveSelfDualCubicGcdFourLineClosureProvider :=
  sixNodePositiveSelfDualCubicGcdFourLineClosureProvider_of_coefficientDeterminants
    sixNodePositiveSelfDualCubicGcdCoefficientDeterminantProvider_actual

/-- Concrete positive self-dual fixed-forward provider. -/
theorem sixNodeCompletionPositiveSelfDualFixedForwardProvider_actual
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ} (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) :
    SixNodeCompletionPositiveSelfDualFixedForwardProvider
      hlam completion hcard :=
  sixNodeCompletionPositiveSelfDualFixedForwardProvider_of_cubicGcdFourLineClosure
    hlam hnonzero completion hcard
      sixNodePositiveSelfDualCubicGcdFourLineClosureProvider_actual

end

end ProofProject
