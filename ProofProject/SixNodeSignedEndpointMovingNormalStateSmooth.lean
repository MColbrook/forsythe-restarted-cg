module

public import ProofProject.SixNodeSignedEndpointMovingNormalReturn

@[expose] public section


/-!
# Smooth reconstructed state in the moving-normal chart

The reconstructed weight and the two current roots form one smooth state
germ at a two-face base.  Their exact base values are retained here for
boundary-limit arguments.
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

/-- Smoothness and exact base values of weight and labelled roots after the
moving-normal inverse. -/
theorem sixNodeSignedEndpointMovingNormal_state_smooth_base
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam base)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam base))) :
    let target₀ := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
    let W := fun t ↦ sixNodeSignedEndpointTargetWeight
      base gamma beta pivot inv (movingInv t)
    let lower := fun t ↦ sixNodeSignedEndpointTargetCurrentLowerRoot
      lam base gamma beta pivot inv (movingInv t)
    let upper := fun t ↦ sixNodeSignedEndpointTargetCurrentUpperRoot
      lam base gamma beta pivot inv (movingInv t)
    ContDiffAt ℝ ⊤ W target₀ ∧
      ContDiffAt ℝ ⊤ lower target₀ ∧
      ContDiffAt ℝ ⊤ upper target₀ ∧
      W target₀ = base ∧ lower target₀ = lam gamma ∧
      upper target₀ = lam beta := by
  dsimp only
  let target₀ := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
    hdetNext henergyNext hsum hfixed hcoprime
  let source := fun t ↦ inv (movingInv t)
  let chart := fun t ↦ ((source t).2, (source t).1)
  let W := fun t ↦ sixNodeSignedEndpointWeight
    base gamma beta pivot (chart t)
  let lower := fun t ↦ sixNodeSignedEndpointTargetCurrentLowerRoot
    lam base gamma beta pivot inv (movingInv t)
  let upper := fun t ↦ sixNodeSignedEndpointTargetCurrentUpperRoot
    lam base gamma beta pivot inv (movingInv t)
  have hinv₀ : inv target₀ = 0 :=
    sixNodeSignedEndpointJointCoordinateInverse_left_inv
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
      (zero_mem_sixNodeSignedEndpointJointCoordinateHomeomorph_source
        (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext hsum hfixed hcoprime)
  have hmoving₀ : movingInv target₀ = target₀ :=
    sixNodeSignedEndpointMovingNormalCoordinateInverse_target0
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hmovingSmooth : ContDiffAt ℝ ⊤ movingInv target₀ :=
    contDiffAt_sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hinvSmoothRaw : ContDiffAt ℝ ⊤ inv target₀ :=
    contDiffAt_sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have hinvSmooth : ContDiffAt ℝ ⊤ inv (movingInv target₀) := by
    rw [hmoving₀]
    exact hinvSmoothRaw
  have hsourceSmooth : ContDiffAt ℝ ⊤ source target₀ :=
    hinvSmooth.comp target₀ hmovingSmooth
  have hsource₀ : source target₀ = 0 := by
    simp [source, hmoving₀, hinv₀]
  have hchartSmooth : ContDiffAt ℝ ⊤ chart target₀ := by
    have hreorder : ContDiff ℝ ⊤
        (fun s : SixNodeSignedEndpointParameterizedSource gamma beta ↦
          ((s.2, s.1) : SixNodeSignedEndpointWeightChartSpace gamma beta)) := by
      fun_prop
    exact hreorder.contDiffAt.comp target₀ hsourceSmooth
  have hchart₀ : chart target₀ =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    change ((source target₀).2, (source target₀).1) =
      sixNodeSignedEndpointWeightChartOrigin gamma beta
    rw [hsource₀]
    rfl
  have hWSmooth : ContDiffAt ℝ ⊤ W target₀ :=
    (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).contDiffAt.comp target₀ hchartSmooth
  have hW₀ : W target₀ = base := by
    change sixNodeSignedEndpointWeight base gamma beta pivot
      (chart target₀) = base
    rw [hchart₀]
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hlowerOuter := contDiffAt_sixNodeSignedEndpointTargetCurrentLowerRoot
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  have hupperOuter := contDiffAt_sixNodeSignedEndpointTargetCurrentUpperRoot
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  have hlowerSmooth : ContDiffAt ℝ ⊤ lower target₀ := by
    have houter : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointTargetCurrentLowerRoot
          lam base gamma beta pivot inv) (movingInv target₀) := by
      rw [hmoving₀]
      exact hlowerOuter
    exact houter.comp target₀ hmovingSmooth
  have hupperSmooth : ContDiffAt ℝ ⊤ upper target₀ := by
    have houter : ContDiffAt ℝ ⊤
        (sixNodeSignedEndpointTargetCurrentUpperRoot
          lam base gamma beta pivot inv) (movingInv target₀) := by
      rw [hmoving₀]
      exact hupperOuter
    exact houter.comp target₀ hmovingSmooth
  obtain ⟨hcoeffZero, hcoeffOne⟩ :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hlower₀ : lower target₀ = lam gamma := by
    change sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot (chart target₀) = lam gamma
    rw [hchart₀]
    exact sixNodeLowerRootOfCoefficients_eq hcoeffZero hcoeffOne horder
  have hupper₀ : upper target₀ = lam beta := by
    change sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot (chart target₀) = lam beta
    rw [hchart₀]
    exact sixNodeUpperRootOfCoefficients_eq hcoeffZero hcoeffOne horder
  exact ⟨hWSmooth, hlowerSmooth, hupperSmooth, hW₀, hlower₀, hupper₀⟩

end

end ProofProject
