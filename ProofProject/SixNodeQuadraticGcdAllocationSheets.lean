module

public import ProofProject.SixNodeQuadraticGcdAllocationTangents

@[expose] public section


/-!
# Three-parameter zero-normal allocation sheets

The tied-root splitting parameter is independent of the two signed endpoint
amplitudes. This file therefore replaces the diagonal choice `(q,q)` by
arbitrary amplitudes `(x,y)`. The free monic quadratic is reconstructed
from the nodal values which make the two endpoint weights exactly `x²` and
`y²`. Both root allocations then give three-parameter fixed-factor
sheets through the quadratic-gcd collision.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 3000000

/-- The free monic quadratic with independently prescribed signed endpoint
amplitudes. -/
def sixNodeQuadraticGcdTwoAmplitudeEndpointFactor
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6)
    (x y : ℝ) (Q : Polynomial ℝ) : Polynomial ℝ :=
  sixNodeMonicQuadraticFromValues (lam gamma) (lam beta)
    ![x ^ 2 /
        (sixNodeNodalWeight lam gamma * Q.eval (lam gamma)),
      y ^ 2 /
        (sixNodeNodalWeight lam beta * Q.eval (lam beta))]

theorem sixNodeQuadraticGcdTwoAmplitudeEndpointFactor_isMonicOfDegree
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6)
    (x y : ℝ) (Q : Polynomial ℝ) :
    (sixNodeQuadraticGcdTwoAmplitudeEndpointFactor
      lam gamma beta x y Q).IsMonicOfDegree 2 :=
  sixNodeMonicQuadraticFromValues_isMonicOfDegree _ _ _

theorem sixNodeQuadraticGcdTwoAmplitudeEndpointFactor_zero
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (Q : Polynomial ℝ) :
    sixNodeQuadraticGcdTwoAmplitudeEndpointFactor
        lam gamma beta 0 0 Q =
      (X - C (lam gamma)) * (X - C (lam beta)) := by
  unfold sixNodeQuadraticGcdTwoAmplitudeEndpointFactor
  rw [show (![0 ^ 2 /
        (sixNodeNodalWeight lam gamma * Q.eval (lam gamma)),
      0 ^ 2 /
        (sixNodeNodalWeight lam beta * Q.eval (lam beta))] : Fin 2 → ℝ) =
      0 by
    funext i
    fin_cases i <;> simp]
  exact sixNodeMonicQuadraticFromValues_zero (hlam.ne hgb)

theorem sixNodeFixedFactorWeight_twoAmplitudeEndpointFactor_gamma
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {gamma beta : Fin 6} (hgb : gamma ≠ beta)
    (x y : ℝ) {Q : Polynomial ℝ}
    (hQgamma : Q.eval (lam gamma) ≠ 0) :
    sixNodeFixedFactorWeight lam
        (sixNodeQuadraticGcdTwoAmplitudeEndpointFactor
          lam gamma beta x y Q) Q gamma = x ^ 2 := by
  rw [sixNodeFixedFactorWeight]
  unfold sixNodeQuadraticGcdTwoAmplitudeEndpointFactor
  rw [sixNodeMonicQuadraticFromValues_eval_rho (hlam.ne hgb)]
  dsimp
  field_simp [sixNode_nodalWeight_ne_zero hlam gamma, hQgamma]

theorem sixNodeFixedFactorWeight_twoAmplitudeEndpointFactor_beta
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {gamma beta : Fin 6} (hgb : gamma ≠ beta)
    (x y : ℝ) {Q : Polynomial ℝ}
    (hQbeta : Q.eval (lam beta) ≠ 0) :
    sixNodeFixedFactorWeight lam
        (sixNodeQuadraticGcdTwoAmplitudeEndpointFactor
          lam gamma beta x y Q) Q beta = y ^ 2 := by
  rw [sixNodeFixedFactorWeight]
  unfold sixNodeQuadraticGcdTwoAmplitudeEndpointFactor
  rw [sixNodeMonicQuadraticFromValues_eval_sigma (hlam.ne hgb)]
  dsimp
  field_simp [sixNode_nodalWeight_ne_zero hlam beta, hQbeta]

namespace SixNodeQuadraticGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ a b : ℝ}

/-- Parameter order is `((x,y),q)`: two signed amplitudes followed by the
tied-root splitting coordinate. -/
abbrev TwoAmplitudeParameter := (ℝ × ℝ) × ℝ

def sameTwoAmplitudeEndpointFactor
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6)
    (p : TwoAmplitudeParameter) : Polynomial ℝ :=
  sixNodeQuadraticGcdTwoAmplitudeEndpointFactor lam gamma beta
    p.1.1 p.1.2 (sixNodeQuadraticGcdSameRight (d.root p.2))

def mixedTwoAmplitudeEndpointFactor
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6)
    (p : TwoAmplitudeParameter) : Polynomial ℝ :=
  sixNodeQuadraticGcdTwoAmplitudeEndpointFactor lam gamma beta
    p.1.1 p.1.2 (sixNodeQuadraticGcdMixedRight (d.root p.2))

def sameTwoAmplitudeWeight
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6)
    (p : TwoAmplitudeParameter) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (d.sameTwoAmplitudeEndpointFactor lam gamma beta p)
    (sixNodeQuadraticGcdSameRight (d.root p.2))

def sameTwoAmplitudeWeightSwap
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6)
    (p : TwoAmplitudeParameter) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (d.sameTwoAmplitudeEndpointFactor lam gamma beta p)
    (sixNodeQuadraticGcdSameLeft (d.root p.2))

def mixedTwoAmplitudeWeight
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6)
    (p : TwoAmplitudeParameter) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (d.mixedTwoAmplitudeEndpointFactor lam gamma beta p)
    (sixNodeQuadraticGcdMixedRight (d.root p.2))

def mixedTwoAmplitudeWeightSwap
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (lam : Fin 6 → ℝ) (gamma beta : Fin 6)
    (p : TwoAmplitudeParameter) : Fin 6 → ℝ :=
  sixNodeFixedFactorWeight lam
    (d.mixedTwoAmplitudeEndpointFactor lam gamma beta p)
    (sixNodeQuadraticGcdMixedLeft (d.root p.2))

theorem mixedLeft_eval_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (x : ℝ) :
    AnalyticAt ℝ
      (fun q ↦ (sixNodeQuadraticGcdMixedLeft (d.root q)).eval x) 0 := by
  simp only [sixNodeQuadraticGcdMixedLeft, eval_mul, eval_sub, eval_X,
    eval_C]
  exact (((analyticAt_const.sub (d.root_analyticAt 0)).mul
    (analyticAt_const.sub (d.root_analyticAt 3))).mul
      (analyticAt_const.sub (d.root_analyticAt 4)))

theorem mixedRight_eval_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    (x : ℝ) :
    AnalyticAt ℝ
      (fun q ↦ (sixNodeQuadraticGcdMixedRight (d.root q)).eval x) 0 := by
  simp only [sixNodeQuadraticGcdMixedRight, eval_mul, eval_sub, eval_X,
    eval_C]
  exact (((analyticAt_const.sub (d.root_analyticAt 1)).mul
    (analyticAt_const.sub (d.root_analyticAt 2))).mul
      (analyticAt_const.sub (d.root_analyticAt 5)))

/-- Analyticity of the free quadratic on the same-allocation sheet. -/
theorem sameTwoAmplitudeEndpointFactor_eval_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam)
    (hQgamma :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam gamma) ≠ 0)
    (hQbeta :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam beta) ≠ 0)
    (t : ℝ) :
    AnalyticAt ℝ (fun p : TwoAmplitudeParameter ↦
      (d.sameTwoAmplitudeEndpointFactor lam gamma beta p).eval t) 0 := by
  let Qg : TwoAmplitudeParameter → ℝ := fun p ↦
    (sixNodeQuadraticGcdSameRight (d.root p.2)).eval (lam gamma)
  let Qb : TwoAmplitudeParameter → ℝ := fun p ↦
    (sixNodeQuadraticGcdSameRight (d.root p.2)).eval (lam beta)
  let zg : TwoAmplitudeParameter → ℝ := fun p ↦ p.1.1 ^ 2 /
    (sixNodeNodalWeight lam gamma * Qg p)
  let zb : TwoAmplitudeParameter → ℝ := fun p ↦ p.1.2 ^ 2 /
    (sixNodeNodalWeight lam beta * Qb p)
  have hq : AnalyticAt ℝ (fun p : TwoAmplitudeParameter ↦ p.2) 0 :=
    analyticAt_snd
  have hQg : AnalyticAt ℝ Qg 0 := by
    simpa [Qg, Function.comp_def] using
      (d.sameRight_eval_analyticAt (lam gamma)).comp_of_eq hq rfl
  have hQb : AnalyticAt ℝ Qb 0 := by
    simpa [Qb, Function.comp_def] using
      (d.sameRight_eval_analyticAt (lam beta)).comp_of_eq hq rfl
  have hx : AnalyticAt ℝ (fun p : TwoAmplitudeParameter ↦ p.1.1) 0 :=
    analyticAt_fst.comp analyticAt_fst
  have hy : AnalyticAt ℝ (fun p : TwoAmplitudeParameter ↦ p.1.2) 0 :=
    analyticAt_snd.comp analyticAt_fst
  have hzg : AnalyticAt ℝ zg 0 := by
    apply (hx.pow 2).div (analyticAt_const.mul hQg)
    exact mul_ne_zero (sixNode_nodalWeight_ne_zero hlam gamma) hQgamma
  have hzb : AnalyticAt ℝ zb 0 := by
    apply (hy.pow 2).div (analyticAt_const.mul hQb)
    exact mul_ne_zero (sixNode_nodalWeight_ne_zero hlam beta) hQbeta
  have hgammaTerm : AnalyticAt ℝ (fun p ↦
      ((zg p - (lam gamma) ^ 2) / (lam gamma - lam beta)) *
        (t - lam beta)) 0 :=
    ((hzg.sub analyticAt_const).div_const).mul analyticAt_const
  have hbetaTerm : AnalyticAt ℝ (fun p ↦
      ((zb p - (lam beta) ^ 2) / (lam beta - lam gamma)) *
        (t - lam gamma)) 0 :=
    ((hzb.sub analyticAt_const).div_const).mul analyticAt_const
  have hexpr : AnalyticAt ℝ (fun p ↦
      t ^ 2 +
        (((zg p - (lam gamma) ^ 2) / (lam gamma - lam beta)) *
            (t - lam beta) +
          ((zb p - (lam beta) ^ 2) / (lam beta - lam gamma)) *
            (t - lam gamma))) 0 :=
    analyticAt_const.add (hgammaTerm.add hbetaTerm)
  simpa [sameTwoAmplitudeEndpointFactor,
    sixNodeQuadraticGcdTwoAmplitudeEndpointFactor,
    sixNodeMonicQuadraticFromValues, sixNodeAffineFromRootValues,
    zg, zb, Qg, Qb] using hexpr

/-- Analyticity of the free quadratic on the mixed-allocation sheet. -/
theorem mixedTwoAmplitudeEndpointFactor_eval_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam)
    (hQgamma :
      (sixNodeQuadraticGcdMixedRight (d.root 0)).eval (lam gamma) ≠ 0)
    (hQbeta :
      (sixNodeQuadraticGcdMixedRight (d.root 0)).eval (lam beta) ≠ 0)
    (t : ℝ) :
    AnalyticAt ℝ (fun p : TwoAmplitudeParameter ↦
      (d.mixedTwoAmplitudeEndpointFactor lam gamma beta p).eval t) 0 := by
  let Qg : TwoAmplitudeParameter → ℝ := fun p ↦
    (sixNodeQuadraticGcdMixedRight (d.root p.2)).eval (lam gamma)
  let Qb : TwoAmplitudeParameter → ℝ := fun p ↦
    (sixNodeQuadraticGcdMixedRight (d.root p.2)).eval (lam beta)
  let zg : TwoAmplitudeParameter → ℝ := fun p ↦ p.1.1 ^ 2 /
    (sixNodeNodalWeight lam gamma * Qg p)
  let zb : TwoAmplitudeParameter → ℝ := fun p ↦ p.1.2 ^ 2 /
    (sixNodeNodalWeight lam beta * Qb p)
  have hq : AnalyticAt ℝ (fun p : TwoAmplitudeParameter ↦ p.2) 0 :=
    analyticAt_snd
  have hQg : AnalyticAt ℝ Qg 0 := by
    simpa [Qg, Function.comp_def] using
      (d.mixedRight_eval_analyticAt (lam gamma)).comp_of_eq hq rfl
  have hQb : AnalyticAt ℝ Qb 0 := by
    simpa [Qb, Function.comp_def] using
      (d.mixedRight_eval_analyticAt (lam beta)).comp_of_eq hq rfl
  have hx : AnalyticAt ℝ (fun p : TwoAmplitudeParameter ↦ p.1.1) 0 :=
    analyticAt_fst.comp analyticAt_fst
  have hy : AnalyticAt ℝ (fun p : TwoAmplitudeParameter ↦ p.1.2) 0 :=
    analyticAt_snd.comp analyticAt_fst
  have hzg : AnalyticAt ℝ zg 0 := by
    apply (hx.pow 2).div (analyticAt_const.mul hQg)
    exact mul_ne_zero (sixNode_nodalWeight_ne_zero hlam gamma) hQgamma
  have hzb : AnalyticAt ℝ zb 0 := by
    apply (hy.pow 2).div (analyticAt_const.mul hQb)
    exact mul_ne_zero (sixNode_nodalWeight_ne_zero hlam beta) hQbeta
  have hgammaTerm : AnalyticAt ℝ (fun p ↦
      ((zg p - (lam gamma) ^ 2) / (lam gamma - lam beta)) *
        (t - lam beta)) 0 :=
    ((hzg.sub analyticAt_const).div_const).mul analyticAt_const
  have hbetaTerm : AnalyticAt ℝ (fun p ↦
      ((zb p - (lam beta) ^ 2) / (lam beta - lam gamma)) *
        (t - lam gamma)) 0 :=
    ((hzb.sub analyticAt_const).div_const).mul analyticAt_const
  have hexpr : AnalyticAt ℝ (fun p ↦
      t ^ 2 +
        (((zg p - (lam gamma) ^ 2) / (lam gamma - lam beta)) *
            (t - lam beta) +
          ((zb p - (lam beta) ^ 2) / (lam beta - lam gamma)) *
            (t - lam gamma))) 0 :=
    analyticAt_const.add (hgammaTerm.add hbetaTerm)
  simpa [mixedTwoAmplitudeEndpointFactor,
    sixNodeQuadraticGcdTwoAmplitudeEndpointFactor,
    sixNodeMonicQuadraticFromValues, sixNodeAffineFromRootValues,
    zg, zb, Qg, Qb] using hexpr

theorem sameTwoAmplitudeWeight_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam)
    (hQgamma :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam gamma) ≠ 0)
    (hQbeta :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam beta) ≠ 0) :
    AnalyticAt ℝ (d.sameTwoAmplitudeWeight lam gamma beta) 0 := by
  rw [analyticAt_pi_iff]
  intro i
  change AnalyticAt ℝ (fun p : TwoAmplitudeParameter ↦
    sixNodeNodalWeight lam i *
      (d.sameTwoAmplitudeEndpointFactor lam gamma beta p).eval (lam i) *
      (sixNodeQuadraticGcdSameRight (d.root p.2)).eval (lam i)) 0
  exact (analyticAt_const.mul
    (d.sameTwoAmplitudeEndpointFactor_eval_analyticAt
      hlam hQgamma hQbeta (lam i))).mul
    (by
      simpa [Function.comp_def] using
        (d.sameRight_eval_analyticAt (lam i)).comp_of_eq
          (analyticAt_snd : AnalyticAt ℝ
            (fun p : TwoAmplitudeParameter ↦ p.2) 0) rfl)

theorem mixedTwoAmplitudeWeight_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam)
    (hQgamma :
      (sixNodeQuadraticGcdMixedRight (d.root 0)).eval (lam gamma) ≠ 0)
    (hQbeta :
      (sixNodeQuadraticGcdMixedRight (d.root 0)).eval (lam beta) ≠ 0) :
    AnalyticAt ℝ (d.mixedTwoAmplitudeWeight lam gamma beta) 0 := by
  rw [analyticAt_pi_iff]
  intro i
  change AnalyticAt ℝ (fun p : TwoAmplitudeParameter ↦
    sixNodeNodalWeight lam i *
      (d.mixedTwoAmplitudeEndpointFactor lam gamma beta p).eval (lam i) *
      (sixNodeQuadraticGcdMixedRight (d.root p.2)).eval (lam i)) 0
  exact (analyticAt_const.mul
    (d.mixedTwoAmplitudeEndpointFactor_eval_analyticAt
      hlam hQgamma hQbeta (lam i))).mul
    (by
      simpa [Function.comp_def] using
        (d.mixedRight_eval_analyticAt (lam i)).comp_of_eq
          (analyticAt_snd : AnalyticAt ℝ
            (fun p : TwoAmplitudeParameter ↦ p.2) 0) rfl)

theorem sameTwoAmplitudeWeightSwap_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam)
    (hQgamma :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam gamma) ≠ 0)
    (hQbeta :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam beta) ≠ 0) :
    AnalyticAt ℝ (d.sameTwoAmplitudeWeightSwap lam gamma beta) 0 := by
  rw [analyticAt_pi_iff]
  intro i
  change AnalyticAt ℝ (fun p : TwoAmplitudeParameter ↦
    sixNodeNodalWeight lam i *
      (d.sameTwoAmplitudeEndpointFactor lam gamma beta p).eval (lam i) *
      (sixNodeQuadraticGcdSameLeft (d.root p.2)).eval (lam i)) 0
  exact (analyticAt_const.mul
    (d.sameTwoAmplitudeEndpointFactor_eval_analyticAt
      hlam hQgamma hQbeta (lam i))).mul
    (by
      simpa [Function.comp_def] using
        (d.sameLeft_eval_analyticAt (lam i)).comp_of_eq
          (analyticAt_snd : AnalyticAt ℝ
            (fun p : TwoAmplitudeParameter ↦ p.2) 0) rfl)

theorem mixedTwoAmplitudeWeightSwap_analyticAt
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam)
    (hQgamma :
      (sixNodeQuadraticGcdMixedRight (d.root 0)).eval (lam gamma) ≠ 0)
    (hQbeta :
      (sixNodeQuadraticGcdMixedRight (d.root 0)).eval (lam beta) ≠ 0) :
    AnalyticAt ℝ (d.mixedTwoAmplitudeWeightSwap lam gamma beta) 0 := by
  rw [analyticAt_pi_iff]
  intro i
  change AnalyticAt ℝ (fun p : TwoAmplitudeParameter ↦
    sixNodeNodalWeight lam i *
      (d.mixedTwoAmplitudeEndpointFactor lam gamma beta p).eval (lam i) *
      (sixNodeQuadraticGcdMixedLeft (d.root p.2)).eval (lam i)) 0
  exact (analyticAt_const.mul
    (d.mixedTwoAmplitudeEndpointFactor_eval_analyticAt
      hlam hQgamma hQbeta (lam i))).mul
    (by
      simpa [Function.comp_def] using
        (d.mixedLeft_eval_analyticAt (lam i)).comp_of_eq
          (analyticAt_snd : AnalyticAt ℝ
            (fun p : TwoAmplitudeParameter ↦ p.2) 0) rfl)

theorem sameTwoAmplitudeWeight_zero_of_regular
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C (lam gamma)) * (X - C (lam beta)))
    (hQ : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    d.sameTwoAmplitudeWeight lam gamma beta 0 = base := by
  change sixNodeFixedFactorWeight lam
      (sixNodeQuadraticGcdTwoAmplitudeEndpointFactor lam gamma beta 0 0
        (sixNodeQuadraticGcdSameRight (d.root 0)))
      (sixNodeQuadraticGcdSameRight (d.root 0)) = base
  rw [
    sixNodeQuadraticGcdTwoAmplitudeEndpointFactor_zero hlam hgb, hQ, ← hK]
  exact sixNodeFixedFactorWeight_explicit_eq_of_regular
    hlam hdet henergy hfixed

theorem mixedTwoAmplitudeWeight_zero_of_regular
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C (lam gamma)) * (X - C (lam beta)))
    (hQ : sixNodeQuadraticGcdMixedRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    d.mixedTwoAmplitudeWeight lam gamma beta 0 = base := by
  change sixNodeFixedFactorWeight lam
      (sixNodeQuadraticGcdTwoAmplitudeEndpointFactor lam gamma beta 0 0
        (sixNodeQuadraticGcdMixedRight (d.root 0)))
      (sixNodeQuadraticGcdMixedRight (d.root 0)) = base
  rw [
    sixNodeQuadraticGcdTwoAmplitudeEndpointFactor_zero hlam hgb, hQ, ← hK]
  exact sixNodeFixedFactorWeight_explicit_eq_of_regular
    hlam hdet henergy hfixed

theorem sameTwoAmplitudeWeight_mass
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (gamma beta : Fin 6) (p : TwoAmplitudeParameter) :
    ∑ i : Fin 6, d.sameTwoAmplitudeWeight lam gamma beta p i = 1 := by
  exact sum_sixNodeFixedFactorWeight_eq_one hlam
    (sixNodeQuadraticGcdTwoAmplitudeEndpointFactor_isMonicOfDegree
      lam gamma beta p.1.1 p.1.2
        (sixNodeQuadraticGcdSameRight (d.root p.2)))
    (sixNodeQuadraticGcdSameRight_isMonicOfDegree (d.root p.2))

theorem mixedTwoAmplitudeWeight_mass
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (gamma beta : Fin 6) (p : TwoAmplitudeParameter) :
    ∑ i : Fin 6, d.mixedTwoAmplitudeWeight lam gamma beta p i = 1 := by
  exact sum_sixNodeFixedFactorWeight_eq_one hlam
    (sixNodeQuadraticGcdTwoAmplitudeEndpointFactor_isMonicOfDegree
      lam gamma beta p.1.1 p.1.2
        (sixNodeQuadraticGcdMixedRight (d.root p.2)))
    (sixNodeQuadraticGcdMixedRight_isMonicOfDegree (d.root p.2))

theorem sameTwoAmplitudeWeight_endpoints
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {gamma beta : Fin 6} (hgb : gamma ≠ beta)
    (p : TwoAmplitudeParameter)
    (hQgamma : (sixNodeQuadraticGcdSameRight (d.root p.2)).eval
      (lam gamma) ≠ 0)
    (hQbeta : (sixNodeQuadraticGcdSameRight (d.root p.2)).eval
      (lam beta) ≠ 0) :
    d.sameTwoAmplitudeWeight lam gamma beta p gamma = p.1.1 ^ 2 ∧
      d.sameTwoAmplitudeWeight lam gamma beta p beta = p.1.2 ^ 2 := by
  exact ⟨sixNodeFixedFactorWeight_twoAmplitudeEndpointFactor_gamma
      hlam hgb p.1.1 p.1.2 hQgamma,
    sixNodeFixedFactorWeight_twoAmplitudeEndpointFactor_beta
      hlam hgb p.1.1 p.1.2 hQbeta⟩

theorem mixedTwoAmplitudeWeight_endpoints
    (d : SixNodeQuadraticGcdSplitRootData D C₀ r₀ r₁ a b)
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {gamma beta : Fin 6} (hgb : gamma ≠ beta)
    (p : TwoAmplitudeParameter)
    (hQgamma : (sixNodeQuadraticGcdMixedRight (d.root p.2)).eval
      (lam gamma) ≠ 0)
    (hQbeta : (sixNodeQuadraticGcdMixedRight (d.root p.2)).eval
      (lam beta) ≠ 0) :
    d.mixedTwoAmplitudeWeight lam gamma beta p gamma = p.1.1 ^ 2 ∧
      d.mixedTwoAmplitudeWeight lam gamma beta p beta = p.1.2 ^ 2 := by
  exact ⟨sixNodeFixedFactorWeight_twoAmplitudeEndpointFactor_gamma
      hlam hgb p.1.1 p.1.2 hQgamma,
    sixNodeFixedFactorWeight_twoAmplitudeEndpointFactor_beta
      hlam hgb p.1.1 p.1.2 hQbeta⟩

/-! ## Promotion to actual zero-normal sheets -/

/-- The same allocation gives an actual three-parameter zero-normal sheet.
The two endpoint amplitudes are independent; the fixed-sheet level is
controlled only by the tied-root parameter `q`. -/
theorem eventually_sameTwoAmplitude_actualZeroNormal
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ p : TwoAmplitudeParameter in nhds 0,
      sixNodeCanonicalCubic lam
          (d.sameTwoAmplitudeWeight lam gamma beta p) =
            sixNodeQuadraticGcdSameLeft (d.root p.2) ∧
        threeStepWeightMap lam
            (d.sameTwoAmplitudeWeight lam gamma beta p) =
          d.sameTwoAmplitudeWeightSwap lam gamma beta p ∧
        sixNodeExplicitFactorNormal lam
            (d.sameTwoAmplitudeWeight lam gamma beta p) = 0 ∧
        d.sameTwoAmplitudeWeight lam gamma beta p gamma = p.1.1 ^ 2 ∧
        d.sameTwoAmplitudeWeight lam gamma beta p beta = p.1.2 ^ 2 := by
  let Param := TwoAmplitudeParameter
  let W : Param → Fin 6 → ℝ := d.sameTwoAmplitudeWeight lam gamma beta
  let W₁ : Param → Fin 6 → ℝ :=
    d.sameTwoAmplitudeWeightSwap lam gamma beta
  have hKbase :=
    sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hQgamma :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam gamma) ≠ 0 := by
    rw [hQzero]
    intro hz
    have hp := sixNode_product_at_nodes_of_fixedSheet hfixed gamma
    rw [hz, mul_zero] at hp
    exact henergy hp.symm
  have hQbeta :
      (sixNodeQuadraticGcdSameRight (d.root 0)).eval (lam beta) ≠ 0 := by
    rw [hQzero]
    intro hz
    have hp := sixNode_product_at_nodes_of_fixedSheet hfixed beta
    rw [hz, mul_zero] at hp
    exact henergy hp.symm
  have hWanalytic : AnalyticAt ℝ W 0 := by
    simpa only [W] using
      d.sameTwoAmplitudeWeight_analyticAt hlam hQgamma hQbeta
  have hWzero : W 0 = base := by
    exact d.sameTwoAmplitudeWeight_zero_of_regular hlam hgb hdet henergy
      hfixed hKbase hQzero
  have hW₁analytic : AnalyticAt ℝ W₁ 0 := by
    simpa only [W₁] using
      d.sameTwoAmplitudeWeightSwap_analyticAt hlam hQgamma hQbeta
  have hfixedZero : sixNodeQuadraticGcdSameLeft (d.root 0) *
        sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base) := by
    rw [hPzero, hQzero]
    exact hfixed
  have hdetWzero : (finiteMomentGram 3 lam (W 0)).det ≠ 0 := by
    rw [hWzero]
    exact hdet
  have hmapZeroRaw := threeStepWeightMap_fixedFactorWeight
    hlam (sixNodeQuadraticGcdSameLeft_isMonicOfDegree (d.root 0))
      (sixNodeQuadraticGcdSameRight_isMonicOfDegree (d.root 0))
      (sixNodeQuadraticGcdTwoAmplitudeEndpointFactor_isMonicOfDegree
        lam gamma beta 0 0
          (sixNodeQuadraticGcdSameRight (d.root 0)))
      henergy hfixedZero hdetWzero
  have hmapZero : threeStepWeightMap lam (W 0) = W₁ 0 := by
    simpa only [W, W₁, sameTwoAmplitudeWeight,
      sameTwoAmplitudeWeightSwap, sameTwoAmplitudeEndpointFactor,
      Prod.fst_zero, Prod.snd_zero] using hmapZeroRaw
  have hW₁zero : W₁ 0 = threeStepWeightMap lam base := by
    rw [hWzero] at hmapZero
    exact hmapZero.symm
  have hdetEvent : ∀ᶠ p in nhds (0 : Param),
      (finiteMomentGram 3 lam (W p)).det ≠ 0 := by
    have ht := (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
      hWanalytic.continuousAt.tendsto
    have ht' := ht
    rw [hWzero] at ht'
    simpa only [Function.comp_apply] using
      ht'.eventually (eventually_ne_nhds hdet)
  have hdetSwapEvent : ∀ᶠ p in nhds (0 : Param),
      (finiteMomentGram 3 lam (W₁ p)).det ≠ 0 := by
    have ht := (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
      hW₁analytic.continuousAt.tendsto
    have ht' := ht
    rw [hW₁zero] at ht'
    simpa only [Function.comp_apply] using
      ht'.eventually (eventually_ne_nhds hdetNext)
  have hproj : Tendsto (fun p : Param ↦ p.2) (nhds 0) (nhds 0) := by
    change Tendsto (fun p : (ℝ × ℝ) × ℝ ↦ p.2) (nhds 0) (nhds 0)
    exact continuousAt_snd.tendsto
  have henergyEvent : ∀ᶠ p in nhds (0 : Param),
      threeStepWeightEnergy lam base - p.2 ^ 2 ≠ 0 := by
    have hc : ContinuousAt
        (fun p : Param ↦ threeStepWeightEnergy lam base - p.2 ^ 2) 0 := by
      change ContinuousAt (fun p : (ℝ × ℝ) × ℝ ↦
        threeStepWeightEnergy lam base - p.2 ^ 2) 0
      fun_prop
    exact hc.tendsto.eventually
      (eventually_ne_nhds (by simpa using henergy))
  have hfixedEvent := hproj.eventually d.eventually_allocations_fixedProduct
  have hQg : AnalyticAt ℝ (fun p : Param ↦
      (sixNodeQuadraticGcdSameRight (d.root p.2)).eval (lam gamma)) 0 := by
    simpa [Function.comp_def] using
      (d.sameRight_eval_analyticAt (lam gamma)).comp_of_eq
        (analyticAt_snd : AnalyticAt ℝ (fun p : Param ↦ p.2) 0) rfl
  have hQb : AnalyticAt ℝ (fun p : Param ↦
      (sixNodeQuadraticGcdSameRight (d.root p.2)).eval (lam beta)) 0 := by
    simpa [Function.comp_def] using
      (d.sameRight_eval_analyticAt (lam beta)).comp_of_eq
        (analyticAt_snd : AnalyticAt ℝ (fun p : Param ↦ p.2) 0) rfl
  have hQgNe : ∀ᶠ p in nhds (0 : Param),
      (sixNodeQuadraticGcdSameRight (d.root p.2)).eval (lam gamma) ≠ 0 :=
    hQg.continuousAt.tendsto.eventually (eventually_ne_nhds hQgamma)
  have hQbNe : ∀ᶠ p in nhds (0 : Param),
      (sixNodeQuadraticGcdSameRight (d.root p.2)).eval (lam beta) ≠ 0 :=
    hQb.continuousAt.tendsto.eventually (eventually_ne_nhds hQbeta)
  filter_upwards [hdetEvent, hdetSwapEvent, henergyEvent, hfixedEvent,
    hQgNe, hQbNe] with p hdetp hdetSwapp hCp hfp hqg hqb
  have hactual := sixNodeFixedFactorWeight_actual_zeroNormal
    hlam (sixNodeQuadraticGcdSameLeft_isMonicOfDegree (d.root p.2))
      (sixNodeQuadraticGcdSameRight_isMonicOfDegree (d.root p.2))
      (sixNodeQuadraticGcdTwoAmplitudeEndpointFactor_isMonicOfDegree
        lam gamma beta p.1.1 p.1.2
          (sixNodeQuadraticGcdSameRight (d.root p.2)))
      hCp hfp.1 hdetp hdetSwapp
  rcases hactual with ⟨_, _, hcanonical, _, _, _, hmap, _, _, hnormal⟩
  have hend := d.sameTwoAmplitudeWeight_endpoints
    hlam hgb p hqg hqb
  exact ⟨hcanonical, hmap, hnormal, hend.1, hend.2⟩

/-- The mixed allocation gives the second actual zero-normal sheet through
the same collision point. -/
theorem eventually_mixedTwoAmplitude_actualZeroNormal
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdMixedLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdMixedRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ p : TwoAmplitudeParameter in nhds 0,
      sixNodeCanonicalCubic lam
          (d.mixedTwoAmplitudeWeight lam gamma beta p) =
            sixNodeQuadraticGcdMixedLeft (d.root p.2) ∧
        threeStepWeightMap lam
            (d.mixedTwoAmplitudeWeight lam gamma beta p) =
          d.mixedTwoAmplitudeWeightSwap lam gamma beta p ∧
        sixNodeExplicitFactorNormal lam
            (d.mixedTwoAmplitudeWeight lam gamma beta p) = 0 ∧
        d.mixedTwoAmplitudeWeight lam gamma beta p gamma = p.1.1 ^ 2 ∧
        d.mixedTwoAmplitudeWeight lam gamma beta p beta = p.1.2 ^ 2 := by
  let Param := TwoAmplitudeParameter
  let W : Param → Fin 6 → ℝ := d.mixedTwoAmplitudeWeight lam gamma beta
  let W₁ : Param → Fin 6 → ℝ :=
    d.mixedTwoAmplitudeWeightSwap lam gamma beta
  have hKbase :=
    sixNodeExplicitRecoveredQuadratic_eq_two_zero_nodes_of_regular
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hQgamma :
      (sixNodeQuadraticGcdMixedRight (d.root 0)).eval (lam gamma) ≠ 0 := by
    rw [hQzero]
    intro hz
    have hp := sixNode_product_at_nodes_of_fixedSheet hfixed gamma
    rw [hz, mul_zero] at hp
    exact henergy hp.symm
  have hQbeta :
      (sixNodeQuadraticGcdMixedRight (d.root 0)).eval (lam beta) ≠ 0 := by
    rw [hQzero]
    intro hz
    have hp := sixNode_product_at_nodes_of_fixedSheet hfixed beta
    rw [hz, mul_zero] at hp
    exact henergy hp.symm
  have hWanalytic : AnalyticAt ℝ W 0 := by
    simpa only [W] using
      d.mixedTwoAmplitudeWeight_analyticAt hlam hQgamma hQbeta
  have hWzero : W 0 = base := by
    exact d.mixedTwoAmplitudeWeight_zero_of_regular hlam hgb hdet henergy
      hfixed hKbase hQzero
  have hW₁analytic : AnalyticAt ℝ W₁ 0 := by
    simpa only [W₁] using
      d.mixedTwoAmplitudeWeightSwap_analyticAt hlam hQgamma hQbeta
  have hfixedZero : sixNodeQuadraticGcdMixedLeft (d.root 0) *
        sixNodeQuadraticGcdMixedRight (d.root 0) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base) := by
    rw [hPzero, hQzero]
    exact hfixed
  have hdetWzero : (finiteMomentGram 3 lam (W 0)).det ≠ 0 := by
    rw [hWzero]
    exact hdet
  have hmapZeroRaw := threeStepWeightMap_fixedFactorWeight
    hlam (sixNodeQuadraticGcdMixedLeft_isMonicOfDegree (d.root 0))
      (sixNodeQuadraticGcdMixedRight_isMonicOfDegree (d.root 0))
      (sixNodeQuadraticGcdTwoAmplitudeEndpointFactor_isMonicOfDegree
        lam gamma beta 0 0
          (sixNodeQuadraticGcdMixedRight (d.root 0)))
      henergy hfixedZero hdetWzero
  have hmapZero : threeStepWeightMap lam (W 0) = W₁ 0 := by
    simpa only [W, W₁, mixedTwoAmplitudeWeight,
      mixedTwoAmplitudeWeightSwap, mixedTwoAmplitudeEndpointFactor,
      Prod.fst_zero, Prod.snd_zero] using hmapZeroRaw
  have hW₁zero : W₁ 0 = threeStepWeightMap lam base := by
    rw [hWzero] at hmapZero
    exact hmapZero.symm
  have hdetEvent : ∀ᶠ p in nhds (0 : Param),
      (finiteMomentGram 3 lam (W p)).det ≠ 0 := by
    have ht := (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
      hWanalytic.continuousAt.tendsto
    have ht' := ht
    rw [hWzero] at ht'
    simpa only [Function.comp_apply] using
      ht'.eventually (eventually_ne_nhds hdet)
  have hdetSwapEvent : ∀ᶠ p in nhds (0 : Param),
      (finiteMomentGram 3 lam (W₁ p)).det ≠ 0 := by
    have ht := (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
      hW₁analytic.continuousAt.tendsto
    have ht' := ht
    rw [hW₁zero] at ht'
    simpa only [Function.comp_apply] using
      ht'.eventually (eventually_ne_nhds hdetNext)
  have hproj : Tendsto (fun p : Param ↦ p.2) (nhds 0) (nhds 0) := by
    change Tendsto (fun p : (ℝ × ℝ) × ℝ ↦ p.2) (nhds 0) (nhds 0)
    exact continuousAt_snd.tendsto
  have henergyEvent : ∀ᶠ p in nhds (0 : Param),
      threeStepWeightEnergy lam base - p.2 ^ 2 ≠ 0 := by
    have hc : ContinuousAt
        (fun p : Param ↦ threeStepWeightEnergy lam base - p.2 ^ 2) 0 := by
      change ContinuousAt (fun p : (ℝ × ℝ) × ℝ ↦
        threeStepWeightEnergy lam base - p.2 ^ 2) 0
      fun_prop
    exact hc.tendsto.eventually
      (eventually_ne_nhds (by simpa using henergy))
  have hfixedEvent := hproj.eventually d.eventually_allocations_fixedProduct
  have hQg : AnalyticAt ℝ (fun p : Param ↦
      (sixNodeQuadraticGcdMixedRight (d.root p.2)).eval (lam gamma)) 0 := by
    simpa [Function.comp_def] using
      (d.mixedRight_eval_analyticAt (lam gamma)).comp_of_eq
        (analyticAt_snd : AnalyticAt ℝ (fun p : Param ↦ p.2) 0) rfl
  have hQb : AnalyticAt ℝ (fun p : Param ↦
      (sixNodeQuadraticGcdMixedRight (d.root p.2)).eval (lam beta)) 0 := by
    simpa [Function.comp_def] using
      (d.mixedRight_eval_analyticAt (lam beta)).comp_of_eq
        (analyticAt_snd : AnalyticAt ℝ (fun p : Param ↦ p.2) 0) rfl
  have hQgNe : ∀ᶠ p in nhds (0 : Param),
      (sixNodeQuadraticGcdMixedRight (d.root p.2)).eval (lam gamma) ≠ 0 :=
    hQg.continuousAt.tendsto.eventually (eventually_ne_nhds hQgamma)
  have hQbNe : ∀ᶠ p in nhds (0 : Param),
      (sixNodeQuadraticGcdMixedRight (d.root p.2)).eval (lam beta) ≠ 0 :=
    hQb.continuousAt.tendsto.eventually (eventually_ne_nhds hQbeta)
  filter_upwards [hdetEvent, hdetSwapEvent, henergyEvent, hfixedEvent,
    hQgNe, hQbNe] with p hdetp hdetSwapp hCp hfp hqg hqb
  have hactual := sixNodeFixedFactorWeight_actual_zeroNormal
    hlam (sixNodeQuadraticGcdMixedLeft_isMonicOfDegree (d.root p.2))
      (sixNodeQuadraticGcdMixedRight_isMonicOfDegree (d.root p.2))
      (sixNodeQuadraticGcdTwoAmplitudeEndpointFactor_isMonicOfDegree
        lam gamma beta p.1.1 p.1.2
          (sixNodeQuadraticGcdMixedRight (d.root p.2)))
      hCp hfp.2 hdetp hdetSwapp
  rcases hactual with ⟨_, _, hcanonical, _, _, _, hmap, _, _, hnormal⟩
  have hend := d.mixedTwoAmplitudeWeight_endpoints
    hlam hgb p hqg hqb
  exact ⟨hcanonical, hmap, hnormal, hend.1, hend.2⟩

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
