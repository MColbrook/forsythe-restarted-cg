module

public import RestartedCG.QuarticExampleWeightNormalLiftBoundsStatement
public import RestartedCG.QuarticExampleActualLiftBounds
public import RestartedCG.QuarticExampleCubicEvaluationDerivative
public import RestartedCG.QuarticExampleRawAffineChart
public import RestartedCG.QuarticExampleCoreLiftBoxes

@[expose] public section


namespace ForsytheCG

open ProofProject Polynomial Filter

set_option maxHeartbeats 800000 in
theorem prescribedWeightNormalLiftBounds : PrescribedWeightNormalLiftBounds := by
  intro α c₀ v qStar omega
  dsimp only
  intro hd q hq p u h₀ h₁ c B hB hu hh₀ hh₁ hc hDeg hNodal i
  let d := restartFourDataOf α c₀ v qStar omega
  let a := d.alpha q
  let ξ := restartFourCoreRoot d q
  let w (b : ℝ) (j : Fin 6) := restartFourWeightP d q b j
  let s (j : Fin 6) := prescribedCoreWeightSlope d j q
  let C₀ := restartFourC
  have hC : (1 : ℝ) / 4 ≤ C₀ := by norm_num [C₀, restartFourC]
  have hCpos : 0 < C₀ := by linarith only [hC]
  have hData := hd
  obtain ⟨_, _, _, _, _, hAll, _⟩ := hData
  obtain ⟨hMinus, _, _, ha, _, _, _, hCore, hNorm, _⟩ := hAll q hq
  have hξ (j : Fin 6) : |ξ j| ≤ 5 :=
    abs_le.mpr ⟨by linarith only [(hCore j).2.2.1], (hCore j).2.2.2.le⟩
  have hwpos (j : Fin 6) : 0 < w a j := (by positivity : 0 < (1 : ℝ) / 2 ^ 19).trans (hCore j).1
  have hw (j : Fin 6) : |w a j| ≤ 1 := by
    rw [abs_of_pos (hwpos j)]
    exact (Finset.single_le_sum (fun k _ ↦ (hwpos k).le) (Finset.mem_univ j)).trans_eq hNorm
  have hSlopeForm (b : ℝ) (j : Fin 6) : w b j = (b - ξ j) * s j := by
    simp only [w, s, restartFourWeightP, prescribedCoreWeightSlope, ξ, div_eq_mul_inv]
    ring
  have hSlope (j : Fin 6) : |s j| ≤ 8 := by
    have hGap := (prescribedCoreLiftBoxes α c₀ v qStar omega q hq a ha).2.1 j
    rw [abs_sub_comm] at hGap
    have hBound := hw j
    rw [hSlopeForm, abs_mul] at hBound
    have hLow := mul_le_mul_of_nonneg_right hGap (abs_nonneg (s j))
    linarith only [hBound, hLow]
  have hs₀ : (1 : ℝ) / 16 < prescribedChartSlopeValue d q :=
    (prescribedRawAffineChart α c₀ v qStar omega q hq).1
  have hRatio (j : Fin 6) : |s j / prescribedChartSlopeValue d q| ≤ 128 := by
    rw [abs_div, abs_of_pos (by linarith only [hs₀] : 0 < prescribedChartSlopeValue d q)]
    apply (div_le_iff₀ (by linarith only [hs₀])).2
    linarith only [hSlope j, hs₀]
  have hP (j : Fin 6) : (1 : ℝ) / 2 ^ 16 ≤ |restartFourP.eval (ξ j)| := by
    have hZero : (restartFourFminus q).eval (ξ j) = 0 := by
      rw [hMinus.2, eval_prod]
      apply Finset.prod_eq_zero (Finset.mem_univ (restartFourCoreIndex j))
      simp [ξ, restartFourCoreRoot, d]
    simp only [restartFourFminus, eval_sub, eval_mul, eval_C] at hZero
    have hProd : |restartFourP.eval (ξ j)| * |(restartFourQ q).eval (ξ j)| = C₀ := by
      rw [← abs_mul, sub_eq_zero.mp hZero, abs_of_pos hCpos]
    have hqabs : |q| ≤ 5 := by
      obtain ⟨hL, hU⟩ := hq
      norm_num [restartFourQInterval] at hL hU
      exact abs_le.mpr ⟨by linarith only [hL], by linarith only [hU]⟩
    have hqFixed (k : Fin 3) : |restartFourQFixedRoot k| ≤ 5 := by
      fin_cases k <;> norm_num [restartFourQFixedRoot]
    have hQ : |(restartFourQ q).eval (ξ j)| ≤ (2 : ℝ) ^ 14 := by
      rw [restartFourQ, eval_mul, eval_prod, abs_mul, Finset.abs_prod]
      simp only [eval_sub, eval_X, eval_C]
      have hD : |ξ j - q| ≤ 10 := (abs_sub _ _).trans (by linarith only [hξ j, hqabs])
      have hBound : (∏ k : Fin 3, |ξ j - restartFourQFixedRoot k|) ≤ (10 : ℝ) ^ 3 :=
        (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun k _ ↦
          (abs_sub _ _).trans (by linarith only [hξ j, hqFixed k] : _ ≤ (10 : ℝ)))).trans (by norm_num)
      exact (mul_le_mul hD hBound (by positivity) (by norm_num)).trans (by norm_num)
    have h := mul_le_mul_of_nonneg_left hQ (abs_nonneg (restartFourP.eval (ξ j)))
    linarith only [h, hC, hProd]
  have hCoeff := prescribedNodalIncomingLiftBound α c₀ v qStar omega q hq a ha
    (p a) u h₀ h₁ c B (hDeg a) hB hu hh₀ hh₁ hc (hNodal a)
  have hDiff := prescribedDifferentiatedIncomingLift d hd q hq a ha u h₀ h₁ c B p hB hu
    (Filter.Eventually.of_forall fun b ↦ ⟨hDeg b, hNodal b⟩)
  have hEval (j : Fin 6) := prescribedCubicEvaluationDerivative p a (ξ j)
    ((2 : ℝ) ^ 19 * B) ((2 : ℝ) ^ 34 * B) hDeg (hξ j) (by positivity) (by positivity) hCoeff hDiff
  let A (b : ℝ) (j : Fin 6) := c / C₀ - (p b).eval (ξ j) / restartFourP.eval (ξ j)
  have hCratio : |c / C₀| ≤ 4 * B := by
    rw [abs_div, abs_of_pos hCpos]
    apply (div_le_iff₀ hCpos).2
    have h := mul_le_mul_of_nonneg_left hC (show 0 ≤ 4 * B by positivity)
    linarith only [hc, h]
  have hA (j : Fin 6) : |A a j| ≤ (2 : ℝ) ^ 45 * B := by
    have hp := (hEval j).1
    have hRatioP : |(p a).eval (ξ j) / restartFourP.eval (ξ j)| ≤ (2 : ℝ) ^ 44 * B := by
      rw [abs_div]
      apply (div_le_iff₀ (by linarith only [hP j])).2
      have h := mul_le_mul_of_nonneg_left (hP j) (show 0 ≤ (2 : ℝ) ^ 44 * B by positivity)
      linarith only [hp, h]
    exact (abs_sub _ _).trans ((add_le_add hCratio hRatioP).trans (by linarith only [hB]))
  have hWeight (j : Fin 6) :
      |prescribedCoreWeightVariation d q a (p a) c j| ≤ (2 : ℝ) ^ 45 * B := by
    change |w a j * A a j| ≤ _
    rw [abs_mul]
    simpa only [one_mul] using mul_le_mul (hw j) (hA j) (abs_nonneg _) zero_le_one
  have hWeightDeriv (j : Fin 6) :
      ∃ k : ℝ, HasDerivAt (fun b ↦ prescribedCoreWeightVariation d q b (p b) c j) k a ∧
        |k| ≤ (2 : ℝ) ^ 61 * B := by
    obtain ⟨e, he, hE⟩ := (hEval j).2
    let Pj := restartFourP.eval (ξ j)
    have hAderiv : HasDerivAt (fun b ↦ A b j) (0 - e / Pj) a :=
      (hasDerivAt_const a (c / C₀)).sub (he.div_const Pj)
    have hwderiv : HasDerivAt (fun b ↦ w b j) (s j) a := by
      rw [show (fun b ↦ w b j) = (fun b ↦ (b - ξ j) * s j) from funext (fun b ↦ hSlopeForm b j)]
      simpa only [Pi.sub_apply, id_eq, sub_zero, one_mul] using
        (((hasDerivAt_id a).sub (hasDerivAt_const a (ξ j))).mul_const (s j))
    refine ⟨_, hwderiv.mul hAderiv, ?_⟩
    have hE' : |0 - e / Pj| ≤ (2 : ℝ) ^ 59 * B := by
      rw [zero_sub, abs_neg, abs_div]
      apply (div_le_iff₀ (by linarith only [hP j])).2
      have h := mul_le_mul_of_nonneg_left (hP j) (show 0 ≤ (2 : ℝ) ^ 59 * B by positivity)
      linarith only [hE, h]
    calc
      _ ≤ |s j * A a j| + |w a j * (0 - e / Pj)| := abs_add_le _ _
      _ ≤ 8 * ((2 : ℝ) ^ 45 * B) + 1 * ((2 : ℝ) ^ 59 * B) := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul (hSlope j) (hA j) (abs_nonneg _) (by norm_num))
          (mul_le_mul (hw j) hE' (abs_nonneg _) zero_le_one)
      _ ≤ _ := by linarith only [hB]
  let j := i.succ.castAdd 1
  let R := s j / prescribedChartSlopeValue d q
  change |prescribedCoreWeightVariation d q a (p a) c j -
      R * prescribedCoreWeightVariation d q a (p a) c 0| ≤ _ ∧ _
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ |prescribedCoreWeightVariation d q a (p a) c j| +
          |R * prescribedCoreWeightVariation d q a (p a) c 0| := abs_sub _ _
      _ ≤ (2 : ℝ) ^ 45 * B + 128 * ((2 : ℝ) ^ 45 * B) := by
        rw [abs_mul]
        exact add_le_add (hWeight j) (mul_le_mul (hRatio j) (hWeight 0) (abs_nonneg _) (by norm_num))
      _ ≤ _ := by linarith only [hB]
  · obtain ⟨kj, hj, hkj⟩ := hWeightDeriv j
    obtain ⟨k₀, h₀, hk₀⟩ := hWeightDeriv 0
    refine ⟨kj - R * k₀, hj.sub (h₀.const_mul R), ?_⟩
    calc
      _ ≤ |kj| + |R * k₀| := abs_sub _ _
      _ ≤ (2 : ℝ) ^ 61 * B + 128 * ((2 : ℝ) ^ 61 * B) := by
        rw [abs_mul]
        exact add_le_add hkj (mul_le_mul (hRatio j) hk₀ (abs_nonneg _) (by norm_num))
      _ ≤ _ := by linarith only [hB]

end ForsytheCG

#print axioms ForsytheCG.prescribedWeightNormalLiftBounds
