module

public import ProofProject.SixNodeCompletionExceptionalCocycleCanonical
public import ProofProject.FiveNodeCompletionActualMultiplierExpansion
public import ProofProject.SixNodeFiveNodeZeroDeletion

@[expose] public section


/-!
# Collision-safe multiplier expansion at a six-node exceptional face

Deleting the exceptional Lagrange coefficient leaves five retained core
nodes plus the neutral external node. The existing coefficient chart is
therefore already the exact six-sample chart required by exceptional-face estimates--(m).
This file performs that reindexing and obtains the quadratic coefficient-tail
remainder without assuming convergence or coprimality of cubic roots.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The multiplier part of either exceptional raw cocycle, before adding
the moving-root logarithmic correction. -/
def sixNodeCompletionRawMultiplierLogSum
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    (external : ι) (beta : Fin 6 → ℝ) (n : ℕ) : ℝ :=
  2 * Real.log
      |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
        (lam external)| +
    2 * ∑ i : Fin 6, beta i * Real.log
      |threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
        (lam (orderedSpectralIndexEquiv
          lam hlam data.completion hcard i))|

/-- Removing a zero coefficient identifies the six-node exceptional raw
sum with the existing five-retained-plus-external coefficient chart. -/
theorem sixNodeCompletionRawMultiplierLogSum_eq_deletedCoefficientChart
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    (external : ι) (beta : Fin 6 → ℝ) (alpha : Fin 6)
    (hbeta : beta alpha = 0) (n : ℕ) :
    sixNodeCompletionRawMultiplierLogSum
        hlam data hcard external beta n =
      fiveNodeCoefficientMultiplierLogSum
        (Fin.snoc
          (sixNodeFaceSpectrum alpha
            (orderedCompletionSpectrum hlam data hcard))
          (lam external))
        (Fin.snoc (fun i : Fin 5 ↦ beta (alpha.succAbove i)) 1)
        (fiveNodeOrbitMultiplierCoefficientPoint lam y n) := by
  unfold sixNodeCompletionRawMultiplierLogSum
  rw [fiveNodeCoefficientMultiplierLogSum_snoc]
  simp_rw [fiveNodeCoefficientMultiplier_orbit_eq_threeStepTwoBlockMultiplier]
  rw [Real.log_abs]
  simp_rw [Real.log_abs]
  rw [sum_fin_six_eq_face_of_eq_zero alpha
    (fun i : Fin 6 ↦ beta i * Real.log
      (threeStepTwoBlockMultiplier lam (y (2 * n)) (y (2 * n + 1))
        (lam (orderedSpectralIndexEquiv
          lam hlam data.completion hcard i)))) (by simp [hbeta])]
  rfl

/-- Generic exceptional-face multiplier expansion.  The coefficient at
`alpha` is deleted, while all five retained coefficients are the ordinary
six-node Lagrange cardinals. -/
theorem eventually_sixNodeCompletion_omittedLagrange_actualMultiplierExpansion
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    (alpha : Fin 6) {external : ι}
    (hexternal : ThreeStepCompletionNeutralIndex data external)
    (beta : Fin 6 → ℝ)
    (hbetaAlpha : beta alpha = 0)
    (hbetaRetained : ∀ i, i ≠ alpha →
      beta i = sixNodeLagrangeCoeff
        (orderedCompletionSpectrum hlam data hcard) (lam external) i) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      ‖sixNodeCompletionRawMultiplierLogSum
            hlam data hcard external beta n -
          (-4 * (p - pStar).2 / data.energy -
            2 * sixNodeLagrangeCoeff
                (orderedCompletionSpectrum hlam data hcard)
                (lam external) alpha / data.energy *
              (fiveNodeCoefficientProductFirstVariationPolynomial
                data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
                  (p - pStar).2).eval
                    (orderedCompletionSpectrum hlam data hcard alpha))‖ ≤
        C * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  let mu5 : Fin 5 → ℝ := sixNodeFaceSpectrum alpha mu
  let beta5 : Fin 5 → ℝ := fun i ↦ beta (alpha.succAbove i)
  let betaAlpha : ℝ := sixNodeLagrangeCoeff mu (lam external) alpha
  have hmu : Function.Injective mu :=
    (orderedCompletionSpectrum_strictMono hlam data hcard).injective
  have hcore (i : Fin 5) :
      monicCubicCoefficientEval data.cEven (mu5 i) *
          monicCubicCoefficientEval data.cOdd (mu5 i) = data.energy := by
    simpa [mu5, mu, monicCubicCoefficientEval_eq_generalMonicEval,
      threeStepLimitEval] using
        data.ordered_completion_equation hlam hcard (alpha.succAbove i)
  have hext :
      monicCubicCoefficientEval data.cEven (lam external) *
          monicCubicCoefficientEval data.cOdd (lam external) =
        -data.energy := by
    simpa [ThreeStepCompletionNeutralIndex,
      monicCubicCoefficientEval_eq_generalMonicEval,
      threeStepLimitEval] using hexternal
  have hinterp : FiveNodeCompletionDistinctInterpolation
      mu5 (mu alpha) (lam external) beta5 betaAlpha := by
    intro f hf
    have h := sixNode_lagrange_eval hmu hf (lam external)
    rw [Fin.sum_univ_succAbove
      (fun i : Fin 6 ↦
        sixNodeLagrangeCoeff mu (lam external) i * f.eval (mu i)) alpha] at h
    calc
      f.eval (lam external) =
          sixNodeLagrangeCoeff mu (lam external) alpha *
              f.eval (mu alpha) +
            ∑ i : Fin 5,
              sixNodeLagrangeCoeff mu (lam external) (alpha.succAbove i) *
                f.eval (mu (alpha.succAbove i)) := h
      _ = ∑ i : Fin 5, beta5 i * f.eval (mu5 i) +
          betaAlpha * f.eval (mu alpha) := by
        rw [add_comm]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        rw [← hbetaRetained (alpha.succAbove i)
          (Fin.succAbove_ne alpha i)]
        rfl
  obtain ⟨C₁, hC₁, hrem⟩ :=
    eventually_fiveNode_distinct_multiplierExpansion
      mu5 (mu alpha) (lam external) data.energy data.cEven data.cOdd
        beta5 betaAlpha data.energy_pos.ne' hcore hext hinterp
        (fiveNodeOrbitMultiplierCoefficientPoint lam y)
        data.fiveNodeOrbitMultiplierCoefficientPoint_tendsto
  obtain ⟨C₂, hC₂, hbound⟩ :=
    eventually_norm_fiveNodeOrbitMultiplierCoefficientPoint_sub_limit_le_defect
      hblock data
  refine ⟨C₁ * C₂ ^ 2, mul_pos hC₁ (sq_pos_of_pos hC₂), ?_⟩
  filter_upwards [hrem, hbound] with n hn hbn
  dsimp only
  have hd : 0 ≤ fiveNodeCompletionEnergyDefect data n := by
    unfold fiveNodeCompletionEnergyDefect
    have hmono := threeStepOrbit_energy_mono hblock
    apply sub_nonneg.mpr
    apply ge_of_tendsto data.energy_tendsto
    exact eventually_atTop.mpr
      ⟨2 * n, fun m hm ↦ hmono hm⟩
  rw [sixNodeCompletionRawMultiplierLogSum_eq_deletedCoefficientChart
    hlam data hcard external beta alpha hbetaAlpha n]
  calc
    _ ≤ C₁ * ‖fiveNodeOrbitMultiplierCoefficientPoint lam y n -
          fiveNodeLimitMultiplierCoefficientPoint data‖ ^ 2 := by
      simpa [mu, mu5, beta5, betaAlpha,
        fiveNodeLimitMultiplierCoefficientPoint] using hn
    _ ≤ C₁ * (C₂ * fiveNodeCompletionEnergyDefect data n) ^ 2 := by
      gcongr
    _ = (C₁ * C₂ ^ 2) *
        fiveNodeCompletionEnergyDefect data n ^ 2 := by ring

/-- Upper multiplier expansion, with node `4` omitted. -/
theorem eventually_sixNodeCompletion_upperExceptional_actualMultiplierExpansion
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {external : ι}
    (hexternal : ThreeStepCompletionNeutralIndex data external) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      ‖sixNodeCompletionRawMultiplierLogSum hlam data hcard external
            (sixNodeUpperExceptionalBeta
              (orderedCompletionSpectrum hlam data hcard) (lam external)) n -
          (-4 * (p - pStar).2 / data.energy -
            2 * sixNodeUpperExceptionalBetaAlpha
                (orderedCompletionSpectrum hlam data hcard)
                (lam external) / data.energy *
              (fiveNodeCoefficientProductFirstVariationPolynomial
                data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
                  (p - pStar).2).eval
                    (orderedCompletionSpectrum hlam data hcard 4))‖ ≤
        C * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  apply eventually_sixNodeCompletion_omittedLagrange_actualMultiplierExpansion
    hlam hblock data hcard 4 hexternal
      (sixNodeUpperExceptionalBeta
        (orderedCompletionSpectrum hlam data hcard) (lam external))
  · exact sixNodeUpperExceptionalBeta_omitted _ _
  · intro i hi
    simp [sixNodeUpperExceptionalBeta, hi]

/-- Reflected lower expansion, with node `1` omitted. -/
theorem eventually_sixNodeCompletion_lowerExceptional_actualMultiplierExpansion
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {external : ι}
    (hexternal : ThreeStepCompletionNeutralIndex data external) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      let p := fiveNodeOrbitMultiplierCoefficientPoint lam y n
      let pStar := fiveNodeLimitMultiplierCoefficientPoint data
      ‖sixNodeCompletionRawMultiplierLogSum hlam data hcard external
            (sixNodeLowerExceptionalBeta
              (orderedCompletionSpectrum hlam data hcard) (lam external)) n -
          (-4 * (p - pStar).2 / data.energy -
            2 * sixNodeLowerExceptionalBetaAlpha
                (orderedCompletionSpectrum hlam data hcard)
                (lam external) / data.energy *
              (fiveNodeCoefficientProductFirstVariationPolynomial
                data.cEven data.cOdd (p - pStar).1.1 (p - pStar).1.2
                  (p - pStar).2).eval
                    (orderedCompletionSpectrum hlam data hcard 1))‖ ≤
        C * fiveNodeCompletionEnergyDefect data n ^ 2 := by
  apply eventually_sixNodeCompletion_omittedLagrange_actualMultiplierExpansion
    hlam hblock data hcard 1 hexternal
      (sixNodeLowerExceptionalBeta
        (orderedCompletionSpectrum hlam data hcard) (lam external))
  · exact sixNodeLowerExceptionalBeta_omitted _ _
  · intro i hi
    simp [sixNodeLowerExceptionalBeta, hi]

end

end ProofProject
