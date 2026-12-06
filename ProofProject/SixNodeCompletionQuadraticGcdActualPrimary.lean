module

public import ProofProject.SixNodeCompletionRawRootColonNormalForm
public import ProofProject.SixNodeQuadraticGcdTwoFaceReturnCompletionProvider

@[expose] public section


/-!
# Actual-primary sampling at a proper quadratic-gcd two-face cluster

The crossed-cubic construction supplies both horizontal normal-crossing
charts with signed-amplitude slots. This file feeds those charts
to the raw root-colon sampler and exposes the shifted actual-primary normal
form directly.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

namespace SixNodePseudoOrbitFactorSequenceData

theorem
    exists_shift_uniformCurrentReturnRootNormalForm_with_actualPrimaryTendsto_of_quadraticGcd_splitRootData
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ} {r₀ r₁ a b : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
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
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hG : G.IsMonicOfDegree 2) (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    (split : SixNodeQuadraticGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ a b)
    (hr₀r₁ : r₀ ≠ r₁) (hr₀a : r₀ ≠ a) (hr₁a : r₁ ≠ a)
    (hPzero : sixNodeQuadraticGcdSameLeft (split.root 0) =
      sixNodeCanonicalCubic lam base)
    (hQzero : sixNodeQuadraticGcdSameRight (split.root 0) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto w atTop (nhds base)) :
    ∃ N : ℕ, ∃ uniform :
        UniformCurrentReturnRootNormalForm hord (data.shift N),
      Tendsto (fun n ↦ uniform.normalForm.coefficientRho n -
          sixNodeLowerRootPrincipalCoefficient
            lam (w (N + n)) (rho (N + n)) (sigma (N + n)))
        atTop (nhds 0) ∧
      Tendsto (fun n ↦ uniform.normalForm.coefficientSigma n -
          sixNodeUpperRootPrincipalCoefficient
            lam (w (N + n)) (rho (N + n)) (sigma (N + n)))
        atTop (nhds 0) := by
  obtain ⟨lowerChart, upperChart, hlowerSlots, hupperSlots⟩ :=
    split.nonempty_quadraticGcd_horizontalNormalCrossingCharts
      hr₀r₁ hr₀a hr₁a hord.injective hgb hgp hbp horder
        hbaseGamma hbaseBeta hbaseRetained hsum hdet henergy hdetNext
          henergyNext hfixed hG hA hB hPA hQB hcoprime hPzero hQzero
  exact
    data.exists_shift_uniformCurrentReturnRootNormalForm_with_actualPrimaryTendsto_of_rawNormalCrossing
      hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hdetNext henergyNext hsum hfixed
          lowerChart (hlowerSlots.mono fun _ hx ↦ hx.1)
            (hlowerSlots.mono fun _ hx ↦ hx.2)
          upperChart (hupperSlots.mono fun _ hx ↦ hx.1)
            (hupperSlots.mono fun _ hx ↦ hx.2)
          hwSum hwNonneg hw

/-- The split roots and Morse coordinates needed by the raw normal-crossing
sampler are forced by any proper quadratic-gcd factorization, so they need
not be supplied by the caller. -/
theorem
    exists_shift_uniformCurrentReturnRootNormalForm_with_actualPrimaryTendsto_of_quadraticGcd
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {G A B : Polynomial ℝ}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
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
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hG : G.IsMonicOfDegree 2) (hA : A.IsMonicOfDegree 1)
    (hB : B.IsMonicOfDegree 1)
    (hPA : sixNodeCanonicalCubic lam base = G * A)
    (hQB : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) = G * B)
    (hcoprime : IsCoprime A B)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto w atTop (nhds base)) :
    ∃ N : ℕ, ∃ uniform :
        UniformCurrentReturnRootNormalForm hord (data.shift N),
      Tendsto (fun n ↦ uniform.normalForm.coefficientRho n -
          sixNodeLowerRootPrincipalCoefficient
            lam (w (N + n)) (rho (N + n)) (sigma (N + n)))
        atTop (nhds 0) ∧
      Tendsto (fun n ↦ uniform.normalForm.coefficientSigma n -
          sixNodeUpperRootPrincipalCoefficient
            lam (w (N + n)) (rho (N + n)) (sigma (N + n)))
        atTop (nhds 0) := by
  obtain ⟨charts⟩ :=
    nonempty_sixNodeQuadraticGcdHorizontalNormalCrossingChartsWithSlots_of_quadraticGcd
      hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
        hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed hG hA
          hB hPA hQB hcoprime
  exact
    data.exists_shift_uniformCurrentReturnRootNormalForm_with_actualPrimaryTendsto_of_rawNormalCrossing
      hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hdetNext henergyNext hsum hfixed
          charts.lowerChart
            (charts.lower_amplitude_slots.mono fun _ hx ↦ hx.1)
            (charts.lower_amplitude_slots.mono fun _ hx ↦ hx.2)
          charts.upperChart
            (charts.upper_amplitude_slots.mono fun _ hx ↦ hx.1)
            (charts.upper_amplitude_slots.mono fun _ hx ↦ hx.2)
          hwSum hwNonneg hw

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
