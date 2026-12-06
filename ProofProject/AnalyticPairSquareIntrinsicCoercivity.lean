module

public import ProofProject.AnalyticPairSquareSeparateEvenRecovery
public import ProofProject.SixNodeCompletionFaceCoefficientAndQuotientParallelBoundary

@[expose] public section


/-!
# Coercivity from the recovered separately-even pair square

The separately-even square decomposition leaves, after subtracting the
selected `v*q^2*f₂` term, exactly

`d*a^2*coeffA + d*v*a*q*coeffMixed`.

This file performs the remaining uniform scalar bookkeeping. A negative
limit of `coeffA` gives the signed `d*a^2` coercivity, while boundedness of
the two analytic coefficients gives the absolute tail-energy estimate.
The completion upper and lower constructors leave only the source identity and coefficient convergence to be supplied by the local
analytic chart.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators Topology

set_option maxHeartbeats 4000000

/-- Uniform coercivity and absolute-energy control for the recovered
separately-even intrinsic source. This is the scalar content of the passage
from exceptional-face coefficient to the two fields in the completion intrinsic datum. -/
theorem exists_eventually_recovered_intrinsic_coercive_and_abs
    {d v a q E coeffA coeffMixed intrinsic : ℕ → ℝ}
    {A₀ M₀ D : ℝ}
    (hd : ∀ n, 0 ≤ d n) (hv : ∀ n, 0 ≤ v n)
    (hE : ∀ n, 0 ≤ E n) (hD : 0 ≤ D)
    (hdD : ∀ n, d n ≤ D) (hvOne : ∀ n, v n ≤ 1)
    (hcoeffA : Tendsto coeffA atTop (nhds A₀)) (hA₀ : A₀ < 0)
    (hcoeffMixed : Tendsto coeffMixed atTop (nhds M₀))
    (hintrinsic : ∀ᶠ n in atTop,
      intrinsic n = d n * a n ^ 2 * coeffA n +
        d n * v n * a n * q n * coeffMixed n) :
    ∃ c C K : ℝ, 0 < c ∧ 0 ≤ C ∧ 0 ≤ K ∧
      (∀ᶠ n in atTop,
        intrinsic n ≤ -c * (d n * a n ^ 2) +
          C * (v n * d n * |a n * q n|)) ∧
      ∀ᶠ n in atTop,
        |intrinsic n| ≤ K * (d n * a n ^ 2 + v n * q n ^ 2 + E n) := by
  let c : ℝ := -A₀ / 2
  let C : ℝ := |M₀| + 1
  let A : ℝ := |A₀| + 1
  let K : ℝ := A + C * (D + 1)
  have hc : 0 < c := by dsimp only [c]; linarith
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hcoeffAUpper : ∀ᶠ n in atTop, coeffA n ≤ -c := by
    have hlimit : A₀ < -c := by dsimp only [c]; linarith
    exact ((tendsto_order.1 hcoeffA).2 _ hlimit).mono fun _ hn ↦ hn.le
  have hcoeffAAbs : ∀ᶠ n in atTop, |coeffA n| ≤ A := by
    have habs : Tendsto (fun n ↦ |coeffA n|) atTop (nhds |A₀|) := by
      simpa only [Function.comp_def] using
        (continuous_abs.tendsto A₀).comp hcoeffA
    exact ((tendsto_order.1 habs).2 _ (by dsimp only [A]; linarith)).mono
      fun _ hn ↦ hn.le
  have hcoeffMixedAbs : ∀ᶠ n in atTop, |coeffMixed n| ≤ C := by
    have habs : Tendsto (fun n ↦ |coeffMixed n|) atTop (nhds |M₀|) := by
      simpa only [Function.comp_def] using
        (continuous_abs.tendsto M₀).comp hcoeffMixed
    exact ((tendsto_order.1 habs).2 _ (by dsimp only [C]; linarith)).mono
      fun _ hn ↦ hn.le
  refine ⟨c, C, K, hc, hC, hK, ?_, ?_⟩
  · filter_upwards [hintrinsic, hcoeffAUpper, hcoeffMixedAbs] with
        n hn hAn hMn
    let base : ℝ := d n * a n ^ 2
    let mixed : ℝ := v n * d n * |a n * q n|
    have hbase : 0 ≤ base := mul_nonneg (hd n) (sq_nonneg _)
    have hmixed : 0 ≤ mixed :=
      mul_nonneg (mul_nonneg (hv n) (hd n)) (abs_nonneg _)
    have hlead : base * coeffA n ≤ -c * base := by
      simpa only [mul_comm] using mul_le_mul_of_nonneg_left hAn hbase
    have hcross :
        d n * v n * a n * q n * coeffMixed n ≤ C * mixed := by
      calc
        d n * v n * a n * q n * coeffMixed n ≤
            |d n * v n * a n * q n * coeffMixed n| :=
          le_abs_self _
        _ = mixed * |coeffMixed n| := by
          dsimp only [mixed]
          simp only [abs_mul, abs_of_nonneg (hd n), abs_of_nonneg (hv n)]
          ring
        _ ≤ mixed * C := mul_le_mul_of_nonneg_left hMn hmixed
        _ = C * mixed := by ring
    rw [hn]
    change base * coeffA n +
        d n * v n * a n * q n * coeffMixed n ≤
      -c * base + C * mixed
    exact add_le_add hlead hcross
  · filter_upwards [hintrinsic, hcoeffAAbs, hcoeffMixedAbs] with
        n hn hAn hMn
    let base : ℝ := d n * a n ^ 2
    let vq : ℝ := v n * q n ^ 2
    let mixed : ℝ := v n * d n * |a n * q n|
    let tail : ℝ := base + vq + E n
    have hbase : 0 ≤ base := mul_nonneg (hd n) (sq_nonneg _)
    have hvq : 0 ≤ vq := mul_nonneg (hv n) (sq_nonneg _)
    have hmixed : 0 ≤ mixed :=
      mul_nonneg (mul_nonneg (hv n) (hd n)) (abs_nonneg _)
    have htail : 0 ≤ tail := by
      dsimp only [tail]
      linarith [hbase, hvq, hE n]
    have hbaseTail : base ≤ tail := by
      dsimp only [tail]
      linarith [hvq, hE n]
    have hvqTail : vq ≤ tail := by
      dsimp only [tail]
      linarith [hbase, hE n]
    have hvSq : v n ^ 2 ≤ v n := by
      nlinarith [hv n, hvOne n]
    have hdvSq : d n * v n ^ 2 * q n ^ 2 ≤ D * vq := by
      have hfirst : d n * v n ^ 2 ≤ D * v n := by
        exact mul_le_mul (hdD n) hvSq (sq_nonneg _) hD
      calc
        d n * v n ^ 2 * q n ^ 2 ≤ (D * v n) * q n ^ 2 :=
          mul_le_mul_of_nonneg_right hfirst (sq_nonneg _)
        _ = D * vq := by dsimp only [vq]; ring
    have hyoung := two_mul_weighted_mixed_le_sq_add_sq
      (epsilon := (1 : ℝ)) (v := v n) (d := d n)
      (a := a n) (q := q n) (hd n)
    have hmixedCore : mixed ≤ base + D * vq := by
      dsimp only [mixed, base] at hyoung ⊢
      nlinarith
    have hDvqTail : D * vq ≤ D * tail :=
      mul_le_mul_of_nonneg_left hvqTail hD
    have hmixedTail : mixed ≤ (D + 1) * tail := by
      calc
        mixed ≤ base + D * vq := hmixedCore
        _ ≤ tail + D * tail := add_le_add hbaseTail hDvqTail
        _ = (D + 1) * tail := by ring
    have hleadAbs : |base * coeffA n| ≤ A * tail := by
      rw [abs_mul, abs_of_nonneg hbase]
      calc
        base * |coeffA n| ≤ tail * A :=
          mul_le_mul hbaseTail hAn (abs_nonneg _) htail
        _ = A * tail := by ring
    have hcrossAbs :
        |d n * v n * a n * q n * coeffMixed n| ≤
          (C * (D + 1)) * tail := by
      have hrewrite :
          |d n * v n * a n * q n * coeffMixed n| =
            mixed * |coeffMixed n| := by
        dsimp only [mixed]
        simp only [abs_mul, abs_of_nonneg (hd n), abs_of_nonneg (hv n)]
        ring
      rw [hrewrite]
      calc
        mixed * |coeffMixed n| ≤ ((D + 1) * tail) * C :=
          mul_le_mul hmixedTail hMn (abs_nonneg _) (by positivity)
        _ = (C * (D + 1)) * tail := by ring
    rw [hn]
    calc
      |d n * a n ^ 2 * coeffA n +
          d n * v n * a n * q n * coeffMixed n| ≤
          |d n * a n ^ 2 * coeffA n| +
            |d n * v n * a n * q n * coeffMixed n| := abs_add_le _ _
      _ ≤ A * tail + (C * (D + 1)) * tail :=
        add_le_add hleadAbs hcrossAbs
      _ = K * tail := by dsimp only [K]; ring

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- Completion upper constructor. The input equality is precisely
the sampled recovered pair-square identity after the selected `v*q^2*f₂`
term has been removed. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_upperExceptionalFaceCoefficientIntrinsicData_of_recovered
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ coeffA coeffMixed : ℕ → ℝ) {A₀ M₀ : ℝ}
    (hf₂ : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, |f₂ n| ≤ B)
    (hcoeffA : Tendsto coeffA atTop (nhds A₀)) (hA₀ : A₀ < 0)
    (hcoeffMixed : Tendsto coeffMixed atTop (nhds M₀))
    (hintrinsic : ∀ᶠ n in atTop,
      sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n =
        sixNodeUpperExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) rho n *
            factorData.upperExceptionalPhysicalA n ^ 2 * coeffA n +
          sixNodeUpperExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) rho n *
            sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n *
            factorData.upperExceptionalPhysicalA n *
            factorData.upperExceptionalPhysicalQ n * coeffMixed n) :
    ∃ source : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData,
      source.f₂ = f₂ := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let d : ℕ → ℝ := fun n ↦
    sixNodeUpperExceptionalPivotDissipation mu rho n
  let v : ℕ → ℝ := fun n ↦
    sixNodeUpperExceptionalOmittedMass hlam completion hcard N n
  let a : ℕ → ℝ := factorData.upperExceptionalPhysicalA
  let q : ℕ → ℝ := factorData.upperExceptionalPhysicalQ
  let E : ℕ → ℝ := fun n ↦
    weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n))))
  let intrinsic : ℕ → ℝ := fun n ↦
    sixNodeUpperExceptionalFaceCoefficientIntrinsicSource
      hlam completion hcard N factorData f₂ n
  let D : ℝ := (mu 2 - mu 1) ^ 2
  have hd (n : ℕ) : 0 ≤ d n :=
    factorData.upperExceptionalPivotDissipation_nonnegative n
  have hv (n : ℕ) : 0 ≤ v n := by
    dsimp only [v, sixNodeUpperExceptionalOmittedMass]
    simpa [sixNodeCanonicalWeightOrbit] using
      (factorData.block n).weight_positive (0 : Fin 4) 4 |>.le
  have hvOne (n : ℕ) : v n ≤ 1 := by
    have hw (i : Fin 6) :
        0 ≤ orderedCompletionRetraction hlam completion hcard (N + n) i := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_positive (0 : Fin 4) i |>.le
    have hsum : ∑ i : Fin 6,
        orderedCompletionRetraction hlam completion hcard (N + n) i = 1 := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_sum (0 : Fin 4)
    dsimp only [v, sixNodeUpperExceptionalOmittedMass]
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ ↦ hw i) (Finset.mem_univ 4)
  have hE (n : ℕ) : 0 ≤ E n := by
    dsimp only [E, weightOutsideMass]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hdD (n : ℕ) : d n ≤ D := by
    simpa only [d, D, mu] using
      factorData.upperExceptionalPivotDissipation_le_fixedGap_sq n
  obtain ⟨c, C, K, hc, hC, hK, hcoercive, habs⟩ :=
    exists_eventually_recovered_intrinsic_coercive_and_abs
      hd hv hE hD hdD hvOne hcoeffA hA₀ hcoeffMixed
        (by simpa only [intrinsic, d, v, a, q, mu] using hintrinsic)
  refine ⟨{
    f₂ := f₂
    f₂_bounded := hf₂
    cIntrinsic := c
    sourceCoeff := C
    intrinsicAbsCoeff := K
    cIntrinsic_pos := hc
    sourceCoeff_nonnegative := hC
    intrinsicAbsCoeff_nonnegative := hK
    intrinsic := ?_
    intrinsic_abs := ?_ }, rfl⟩
  · simpa only [intrinsic, d, v, a, q, mu, mul_assoc] using hcoercive
  · simpa only [intrinsic, d, v, a, q, E, mu,
      sixNodeUpperExceptionalTailEnergy] using habs

/-- Order-reflected completion constructor. -/
theorem SixNodePseudoOrbitFactorSequenceData.exists_lowerExceptionalFaceCoefficientIntrinsicData_of_recovered
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (f₂ coeffA coeffMixed : ℕ → ℝ) {A₀ M₀ : ℝ}
    (hf₂ : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, |f₂ n| ≤ B)
    (hcoeffA : Tendsto coeffA atTop (nhds A₀)) (hA₀ : A₀ < 0)
    (hcoeffMixed : Tendsto coeffMixed atTop (nhds M₀))
    (hintrinsic : ∀ᶠ n in atTop,
      sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
          hlam completion hcard N factorData f₂ n =
        sixNodeLowerExceptionalPivotDissipation
            (orderedCompletionSpectrum hlam completion hcard) sigma n *
            factorData.lowerExceptionalPhysicalA n ^ 2 * coeffA n +
          sixNodeLowerExceptionalPivotDissipation
              (orderedCompletionSpectrum hlam completion hcard) sigma n *
            sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n *
            factorData.lowerExceptionalPhysicalA n *
            factorData.lowerExceptionalPhysicalQ n * coeffMixed n) :
    ∃ source : SixNodeLowerExceptionalFaceCoefficientIntrinsicData
        hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData,
      source.f₂ = f₂ := by
  let mu := orderedCompletionSpectrum hlam completion hcard
  let d : ℕ → ℝ := fun n ↦
    sixNodeLowerExceptionalPivotDissipation mu sigma n
  let v : ℕ → ℝ := fun n ↦
    sixNodeLowerExceptionalOmittedMass hlam completion hcard N n
  let a : ℕ → ℝ := factorData.lowerExceptionalPhysicalA
  let q : ℕ → ℝ := factorData.lowerExceptionalPhysicalQ
  let E : ℕ → ℝ := fun n ↦
    weightOutsideMass completion.completion
      (spectralWeight (y (2 * (N + n))))
  let intrinsic : ℕ → ℝ := fun n ↦
    sixNodeLowerExceptionalFaceCoefficientIntrinsicSource
      hlam completion hcard N factorData f₂ n
  let D : ℝ := (mu 4 - mu 3) ^ 2
  have hd (n : ℕ) : 0 ≤ d n :=
    factorData.lowerExceptionalPivotDissipation_nonnegative n
  have hv (n : ℕ) : 0 ≤ v n := by
    dsimp only [v, sixNodeLowerExceptionalOmittedMass]
    simpa [sixNodeCanonicalWeightOrbit] using
      (factorData.block n).weight_positive (0 : Fin 4) 1 |>.le
  have hvOne (n : ℕ) : v n ≤ 1 := by
    have hw (i : Fin 6) :
        0 ≤ orderedCompletionRetraction hlam completion hcard (N + n) i := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_positive (0 : Fin 4) i |>.le
    have hsum : ∑ i : Fin 6,
        orderedCompletionRetraction hlam completion hcard (N + n) i = 1 := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (factorData.block n).weight_sum (0 : Fin 4)
    dsimp only [v, sixNodeLowerExceptionalOmittedMass]
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ ↦ hw i) (Finset.mem_univ 1)
  have hE (n : ℕ) : 0 ≤ E n := by
    dsimp only [E, weightOutsideMass]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hdD (n : ℕ) : d n ≤ D := by
    simpa only [d, D, mu] using
      factorData.lowerExceptionalPivotDissipation_le_fixedGap_sq n
  obtain ⟨c, C, K, hc, hC, hK, hcoercive, habs⟩ :=
    exists_eventually_recovered_intrinsic_coercive_and_abs
      hd hv hE hD hdD hvOne hcoeffA hA₀ hcoeffMixed
        (by simpa only [intrinsic, d, v, a, q, mu] using hintrinsic)
  refine ⟨{
    f₂ := f₂
    f₂_bounded := hf₂
    cIntrinsic := c
    sourceCoeff := C
    intrinsicAbsCoeff := K
    cIntrinsic_pos := hc
    sourceCoeff_nonnegative := hC
    intrinsicAbsCoeff_nonnegative := hK
    intrinsic := ?_
    intrinsic_abs := ?_ }, rfl⟩
  · simpa only [intrinsic, d, v, a, q, mu, mul_assoc] using hcoercive
  · simpa only [intrinsic, d, v, a, q, E, mu,
      sixNodeLowerExceptionalTailEnergy] using habs

end

end ProofProject
