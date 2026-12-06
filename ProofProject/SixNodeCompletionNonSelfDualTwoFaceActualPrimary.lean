module

public import ProofProject.SixNodeCompletionCoprimeTwoFaceActualPrimary
public import ProofProject.SixNodeCompletionRankTwoActualPrimary
public import ProofProject.SixNodeCompletionQuadraticGcdActualPrimary
public import ProofProject.SixNodeCubicGcdTrichotomy

@[expose] public section


/-!
# Actual-primary sampling at every non-self-dual two-face cluster

The three proved local constructors cover the three possible
proper common-factor geometries of a pair of distinct monic cubics. This
file performs that finite algebraic case split once and exposes a single
sequence theorem.

The result is local to a convergent weight sequence. Passing
from these cluster-local choices to one normal form on a nonconvergent
completion tail is a separate compact patching problem.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

namespace SixNodePseudoOrbitFactorSequenceData

set_option maxHeartbeats 12000000

/-- At a regular two-face base with distinct canonical current and next
cubics, the coprime, linear-GCD, and quadratic-GCD actual-primary samplers
exhaust all possibilities. -/
theorem
    exists_shift_uniformCurrentReturnRootNormalForm_with_actualPrimaryTendsto_of_nonSelfDualTwoFace
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hne : sixNodeCanonicalCubic lam base ≠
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
  let P := sixNodeCanonicalCubic lam base
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam base)
  have hP : P.IsMonicOfDegree 3 := by
    exact sixNodeCanonicalCubic_isMonicOfDegree lam base
  have hQ : Q.IsMonicOfDegree 3 := by
    exact sixNodeCanonicalCubic_isMonicOfDegree lam
      (threeStepWeightMap lam base)
  have hnePQ : P ≠ Q := by
    simpa only [P, Q] using hne
  rcases monicCubic_coprime_or_linearGcd_or_quadraticGcd
      hP hQ hnePQ with hcoprime | hlinear | hquadratic
  · exact
      data.exists_shift_uniformCurrentReturnRootNormalForm_with_actualPrimaryTendsto_of_coprimeTwoFace
        hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
          hbaseRetained hdet henergy hdetNext henergyNext hbaseSum
            hfixed hcoprime hwSum hwNonneg hw
  · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hAB⟩ := hlinear
    have hPA' : sixNodeCanonicalCubic lam base = G * A := by
      simpa only [P] using hPA
    have hQB' :
        sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
          G * B := by
      simpa only [Q] using hQB
    have hrank : Module.finrank ℝ
        (LinearMap.range
          (sixNodeCubicFactorizationNormalMap
            (sixNodeCanonicalCubic lam base)
            (sixNodeCanonicalCubic lam
              (threeStepWeightMap lam base)))) = 2 := by
      exact
        finrank_range_sixNodeCubicFactorizationNormalMap_of_linear_gcd
          (sixNodeCanonicalCubic_isMonicOfDegree lam base)
            hG hA hB hPA' hQB' hAB
    exact
      data.exists_shift_uniformCurrentReturnRootNormalForm_with_actualPrimaryTendsto_of_factorizationNormalRankTwo
        hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
          hbaseRetained hdet henergy hdetNext henergyNext hbaseSum
            hfixed hrank hwSum hwNonneg hw
  · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hAB⟩ := hquadratic
    have hPA' : sixNodeCanonicalCubic lam base = G * A := by
      simpa only [P] using hPA
    have hQB' :
        sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
          G * B := by
      simpa only [Q] using hQB
    exact
      data.exists_shift_uniformCurrentReturnRootNormalForm_with_actualPrimaryTendsto_of_quadraticGcd
        hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
          hbaseRetained hbaseSum hdet henergy hdetNext henergyNext
            hfixed hG hA hB hPA' hQB' hAB hwSum hwNonneg hw

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
