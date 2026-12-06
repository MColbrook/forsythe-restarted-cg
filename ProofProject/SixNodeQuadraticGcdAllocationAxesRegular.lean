module

public import ProofProject.SixNodePositiveQuadraticGcdMixedAllocationAxes

@[expose] public section


/-!
# Regular (not necessarily positive) quadratic-gcd allocation axes

The positive allocation-axis proofs use positivity only to obtain the three
regular moment determinants and the nonzero energy at the base.  This module
exposes the same local actual-data conclusions with those regularity facts as
explicit hypotheses, which is the form needed at a one-face endpoint.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 7000000

namespace SixNodeQuadraticGcdSplitRootData

variable {r₀ r₁ a b : ℝ}

theorem eventually_positiveSameFreeKWeight_actual_of_regular
    {lam base : Fin 6 → ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ p : SixNodePositiveQuadraticGcdAxisParameter in nhds 0,
      sixNodeCanonicalCubic lam (d.positiveSameFreeKWeight lam base p) =
          sixNodeQuadraticGcdSameLeft (d.root p.2) ∧
        sixNodeExplicitRecoveredQuadratic lam
            (d.positiveSameFreeKWeight lam base p) =
          sixNodePositiveFreeRecoveredQuadratic lam base
            ![p.1.1, p.1.2] ∧
        sixNodeExplicitFactorNormal lam
            (d.positiveSameFreeKWeight lam base p) = 0 := by
  let W := d.positiveSameFreeKWeight lam base
  let W₁ := d.positiveSameFreeKWeightSwap lam base
  have hKbase :
      (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  have hWzero : W 0 = base := by
    change sixNodeFixedFactorWeight lam
      (sixNodePositiveFreeRecoveredQuadratic lam base 0)
      (sixNodeQuadraticGcdSameRight (d.root 0)) = base
    rw [sixNodePositiveFreeRecoveredQuadratic_zero hKbase, hQzero]
    exact sixNodeFixedFactorWeight_explicit_eq_of_regular
      hlam hdet henergy hbaseFixed
  have hfixedZero : sixNodeQuadraticGcdSameLeft (d.root 0) *
        sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base) := by
    rw [hPzero, hQzero]
    exact hbaseFixed
  have hdetWzero : (finiteMomentGram 3 lam (W 0)).det ≠ 0 := by
    rw [hWzero]
    exact hdet
  have hfreeZero : sixNodePositiveFreeRecoveredQuadratic lam base
        ![((0 : SixNodePositiveQuadraticGcdAxisParameter).1.1),
          ((0 : SixNodePositiveQuadraticGcdAxisParameter).1.2)] =
      sixNodeExplicitRecoveredQuadratic lam base := by
    have hzeroVector :
        (![((0 : SixNodePositiveQuadraticGcdAxisParameter).1.1),
          ((0 : SixNodePositiveQuadraticGcdAxisParameter).1.2)] :
            Fin 2 → ℝ) = 0 := by
      funext j
      fin_cases j <;> rfl
    rw [hzeroVector]
    exact sixNodePositiveFreeRecoveredQuadratic_zero hKbase
  have hdetArgument : (finiteMomentGram 3 lam
      (sixNodeFixedFactorWeight lam
        (sixNodeExplicitRecoveredQuadratic lam base)
        (sixNodeQuadraticGcdSameRight (d.root 0)))).det ≠ 0 := by
    rw [← hfreeZero]
    change (finiteMomentGram 3 lam (W 0)).det ≠ 0
    exact hdetWzero
  have hmapZero := threeStepWeightMap_fixedFactorWeight
    hlam (sixNodeQuadraticGcdSameLeft_isMonicOfDegree (d.root 0))
      (sixNodeQuadraticGcdSameRight_isMonicOfDegree (d.root 0))
      hKbase henergy hfixedZero hdetArgument
  have hmapZero' : threeStepWeightMap lam (W 0) = W₁ 0 := by
    change threeStepWeightMap lam
      (sixNodeFixedFactorWeight lam
        (sixNodePositiveFreeRecoveredQuadratic lam base
          ![((0 : SixNodePositiveQuadraticGcdAxisParameter).1.1),
            ((0 : SixNodePositiveQuadraticGcdAxisParameter).1.2)])
        (sixNodeQuadraticGcdSameRight (d.root 0))) =
      sixNodeFixedFactorWeight lam
        (sixNodePositiveFreeRecoveredQuadratic lam base
          ![((0 : SixNodePositiveQuadraticGcdAxisParameter).1.1),
            ((0 : SixNodePositiveQuadraticGcdAxisParameter).1.2)])
        (sixNodeQuadraticGcdSameLeft (d.root 0))
    rw [hfreeZero]
    exact hmapZero
  have hW₁zero : W₁ 0 = threeStepWeightMap lam base := by
    rw [hWzero] at hmapZero'
    exact hmapZero'.symm
  have hdetEvent : ∀ᶠ p in nhds
      (0 : SixNodePositiveQuadraticGcdAxisParameter),
      (finiteMomentGram 3 lam (W p)).det ≠ 0 := by
    have ht : Tendsto (fun p ↦ (finiteMomentGram 3 lam (W p)).det)
        (nhds 0) (nhds (finiteMomentGram 3 lam (W 0)).det) := by
      simpa only [W, Function.comp_def] using
        (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
          (d.positiveSameFreeKWeight_contDiffAt lam base).continuousAt.tendsto
    have ht' : Tendsto (fun p ↦ (finiteMomentGram 3 lam (W p)).det)
        (nhds 0) (nhds (finiteMomentGram 3 lam base).det) := by
      simpa only [hWzero] using ht
    exact ht'.eventually (eventually_ne_nhds hdet)
  have hdetSwapEvent : ∀ᶠ p in nhds
      (0 : SixNodePositiveQuadraticGcdAxisParameter),
      (finiteMomentGram 3 lam (W₁ p)).det ≠ 0 := by
    have ht : Tendsto (fun p ↦ (finiteMomentGram 3 lam (W₁ p)).det)
        (nhds 0) (nhds (finiteMomentGram 3 lam (W₁ 0)).det) := by
      simpa only [W₁, Function.comp_def] using
        (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
          (d.positiveSameFreeKWeightSwap_contDiffAt lam base).continuousAt.tendsto
    have ht' : Tendsto (fun p ↦ (finiteMomentGram 3 lam (W₁ p)).det)
        (nhds 0)
        (nhds (finiteMomentGram 3 lam
          (threeStepWeightMap lam base)).det) := by
      simpa only [hW₁zero] using ht
    exact ht'.eventually (eventually_ne_nhds hdetNext)
  have henergyEvent : ∀ᶠ p in nhds
      (0 : SixNodePositiveQuadraticGcdAxisParameter),
      threeStepWeightEnergy lam base - p.2 ^ 2 ≠ 0 := by
    have hc : ContinuousAt
        (fun p : SixNodePositiveQuadraticGcdAxisParameter ↦
          threeStepWeightEnergy lam base - p.2 ^ 2) 0 := by fun_prop
    exact hc.tendsto.eventually
      (eventually_ne_nhds (by simpa using henergy))
  have hproj : Tendsto
      (fun p : SixNodePositiveQuadraticGcdAxisParameter ↦ p.2)
      (nhds 0) (nhds 0) := continuousAt_snd.tendsto
  have hfixedEvent := hproj.eventually d.eventually_allocations_fixedProduct
  filter_upwards [hdetEvent, hdetSwapEvent, henergyEvent, hfixedEvent] with
      p hdetp hdetSwapp hCp hfp
  have hactual := sixNodeFixedFactorWeight_actual_zeroNormal
    hlam (sixNodeQuadraticGcdSameLeft_isMonicOfDegree (d.root p.2))
      (sixNodeQuadraticGcdSameRight_isMonicOfDegree (d.root p.2))
      (sixNodePositiveFreeRecoveredQuadratic_isMonicOfDegree
        lam base ![p.1.1, p.1.2]) hCp hfp.1
      (by simpa only [W, positiveSameFreeKWeight] using hdetp)
      (by simpa only [W₁, positiveSameFreeKWeightSwap] using hdetSwapp)
  rcases hactual with ⟨_, _, hcanonical, _, _, _, _, hKactual, _, hnormal⟩
  exact ⟨hcanonical, hKactual, hnormal⟩

theorem eventually_positiveMixedFreeKWeight_actual_of_regular
    {lam base : Fin 6 → ℝ}
    (d : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (hbaseFixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : sixNodeQuadraticGcdSameLeft (d.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∀ᶠ p : SixNodePositiveQuadraticGcdAxisParameter in nhds 0,
      sixNodeCanonicalCubic lam (d.positiveMixedFreeKWeight lam base p) =
          sixNodeQuadraticGcdMixedLeft (d.root p.2) ∧
        sixNodeExplicitRecoveredQuadratic lam
            (d.positiveMixedFreeKWeight lam base p) =
          sixNodePositiveFreeRecoveredQuadratic lam base
            ![p.1.1, p.1.2] ∧
        sixNodeExplicitFactorNormal lam
            (d.positiveMixedFreeKWeight lam base p) = 0 := by
  let W := d.positiveMixedFreeKWeight lam base
  let W₁ := d.positiveMixedFreeKWeightSwap lam base
  have hPzeroMixed : sixNodeQuadraticGcdMixedLeft (d.root 0) =
      sixNodeCanonicalCubic lam base := by
    rw [d.mixedLeft_zero, ← d.sameLeft_zero]
    exact hPzero
  have hQzeroMixed : sixNodeQuadraticGcdMixedRight (d.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base) := by
    rw [d.mixedRight_zero, ← d.sameRight_zero]
    exact hQzero
  have hKbase :
      (sixNodeExplicitRecoveredQuadratic lam base).IsMonicOfDegree 2 :=
    sixNodeExplicitRecoveredQuadratic_isMonicOfDegree_of_regular
      hlam hdet henergy
  have hWzero : W 0 = base := by
    change sixNodeFixedFactorWeight lam
      (sixNodePositiveFreeRecoveredQuadratic lam base 0)
      (sixNodeQuadraticGcdMixedRight (d.root 0)) = base
    rw [sixNodePositiveFreeRecoveredQuadratic_zero hKbase, hQzeroMixed]
    exact sixNodeFixedFactorWeight_explicit_eq_of_regular
      hlam hdet henergy hbaseFixed
  have hfixedZero : sixNodeQuadraticGcdMixedLeft (d.root 0) *
        sixNodeQuadraticGcdMixedRight (d.root 0) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base) := by
    rw [hPzeroMixed, hQzeroMixed]
    exact hbaseFixed
  have hdetWzero : (finiteMomentGram 3 lam (W 0)).det ≠ 0 := by
    rw [hWzero]
    exact hdet
  have hfreeZero : sixNodePositiveFreeRecoveredQuadratic lam base
        ![((0 : SixNodePositiveQuadraticGcdAxisParameter).1.1),
          ((0 : SixNodePositiveQuadraticGcdAxisParameter).1.2)] =
      sixNodeExplicitRecoveredQuadratic lam base := by
    have hzeroVector :
        (![((0 : SixNodePositiveQuadraticGcdAxisParameter).1.1),
          ((0 : SixNodePositiveQuadraticGcdAxisParameter).1.2)] :
            Fin 2 → ℝ) = 0 := by
      funext j
      fin_cases j <;> rfl
    rw [hzeroVector]
    exact sixNodePositiveFreeRecoveredQuadratic_zero hKbase
  have hdetArgument : (finiteMomentGram 3 lam
      (sixNodeFixedFactorWeight lam
        (sixNodeExplicitRecoveredQuadratic lam base)
        (sixNodeQuadraticGcdMixedRight (d.root 0)))).det ≠ 0 := by
    rw [← hfreeZero]
    change (finiteMomentGram 3 lam (W 0)).det ≠ 0
    exact hdetWzero
  have hmapZero := threeStepWeightMap_fixedFactorWeight
    hlam (sixNodeQuadraticGcdMixedLeft_isMonicOfDegree (d.root 0))
      (sixNodeQuadraticGcdMixedRight_isMonicOfDegree (d.root 0))
      hKbase henergy hfixedZero hdetArgument
  have hmapZero' : threeStepWeightMap lam (W 0) = W₁ 0 := by
    change threeStepWeightMap lam
      (sixNodeFixedFactorWeight lam
        (sixNodePositiveFreeRecoveredQuadratic lam base
          ![((0 : SixNodePositiveQuadraticGcdAxisParameter).1.1),
            ((0 : SixNodePositiveQuadraticGcdAxisParameter).1.2)])
        (sixNodeQuadraticGcdMixedRight (d.root 0))) =
      sixNodeFixedFactorWeight lam
        (sixNodePositiveFreeRecoveredQuadratic lam base
          ![((0 : SixNodePositiveQuadraticGcdAxisParameter).1.1),
            ((0 : SixNodePositiveQuadraticGcdAxisParameter).1.2)])
        (sixNodeQuadraticGcdMixedLeft (d.root 0))
    rw [hfreeZero]
    exact hmapZero
  have hW₁zero : W₁ 0 = threeStepWeightMap lam base := by
    rw [hWzero] at hmapZero'
    exact hmapZero'.symm
  have hdetEvent : ∀ᶠ p in nhds
      (0 : SixNodePositiveQuadraticGcdAxisParameter),
      (finiteMomentGram 3 lam (W p)).det ≠ 0 := by
    have ht : Tendsto (fun p ↦ (finiteMomentGram 3 lam (W p)).det)
        (nhds 0) (nhds (finiteMomentGram 3 lam (W 0)).det) := by
      simpa only [W, Function.comp_def] using
        (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
          (d.positiveMixedFreeKWeight_contDiffAt lam base).continuousAt.tendsto
    have ht' : Tendsto (fun p ↦ (finiteMomentGram 3 lam (W p)).det)
        (nhds 0) (nhds (finiteMomentGram 3 lam base).det) := by
      simpa only [hWzero] using ht
    exact ht'.eventually (eventually_ne_nhds hdet)
  have hdetSwapEvent : ∀ᶠ p in nhds
      (0 : SixNodePositiveQuadraticGcdAxisParameter),
      (finiteMomentGram 3 lam (W₁ p)).det ≠ 0 := by
    have ht : Tendsto (fun p ↦ (finiteMomentGram 3 lam (W₁ p)).det)
        (nhds 0) (nhds (finiteMomentGram 3 lam (W₁ 0)).det) := by
      simpa only [W₁, Function.comp_def] using
        (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
          (d.positiveMixedFreeKWeightSwap_contDiffAt lam base).continuousAt.tendsto
    have ht' : Tendsto (fun p ↦ (finiteMomentGram 3 lam (W₁ p)).det)
        (nhds 0)
        (nhds (finiteMomentGram 3 lam
          (threeStepWeightMap lam base)).det) := by
      simpa only [hW₁zero] using ht
    exact ht'.eventually (eventually_ne_nhds hdetNext)
  have henergyEvent : ∀ᶠ p in nhds
      (0 : SixNodePositiveQuadraticGcdAxisParameter),
      threeStepWeightEnergy lam base - p.2 ^ 2 ≠ 0 := by
    have hc : ContinuousAt
        (fun p : SixNodePositiveQuadraticGcdAxisParameter ↦
          threeStepWeightEnergy lam base - p.2 ^ 2) 0 := by fun_prop
    exact hc.tendsto.eventually
      (eventually_ne_nhds (by simpa using henergy))
  have hproj : Tendsto
      (fun p : SixNodePositiveQuadraticGcdAxisParameter ↦ p.2)
      (nhds 0) (nhds 0) := continuousAt_snd.tendsto
  have hfixedEvent := hproj.eventually d.eventually_allocations_fixedProduct
  filter_upwards [hdetEvent, hdetSwapEvent, henergyEvent, hfixedEvent] with
      p hdetp hdetSwapp hCp hfp
  have hactual := sixNodeFixedFactorWeight_actual_zeroNormal
    hlam (sixNodeQuadraticGcdMixedLeft_isMonicOfDegree (d.root p.2))
      (sixNodeQuadraticGcdMixedRight_isMonicOfDegree (d.root p.2))
      (sixNodePositiveFreeRecoveredQuadratic_isMonicOfDegree
        lam base ![p.1.1, p.1.2]) hCp hfp.2
      (by simpa only [W, positiveMixedFreeKWeight] using hdetp)
      (by simpa only [W₁, positiveMixedFreeKWeightSwap] using hdetSwapp)
  rcases hactual with ⟨_, _, hcanonical, _, _, _, _, hKactual, _, hnormal⟩
  exact ⟨hcanonical, hKactual, hnormal⟩

end SixNodeQuadraticGcdSplitRootData

end

end ProofProject
