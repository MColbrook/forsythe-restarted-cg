module

public import ProofProject.SixNodeSignedEndpointMovingNormalReturn
public import ProofProject.SixNodeSignedEndpointCrossAmplitudeSymmetry
public import ProofProject.LocalHomeomorphSymmetry

@[expose] public section


/-!
# Signed-amplitude reflections through the endpoint charts

Both coordinate changes leave the signed amplitudes as external parameters.
Their remaining coordinates depend only on the reconstructed weight and are
therefore unchanged by either sign reflection. This module gives that the
two local inverses inherit the same exact equivariance.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators

set_option maxHeartbeats 3000000

def sixNodeSignedEndpointSourceNegLower {gamma beta : Fin 6}
    (s : SixNodeSignedEndpointParameterizedSource gamma beta) :
    SixNodeSignedEndpointParameterizedSource gamma beta :=
  ((-s.1.1, s.1.2), s.2)

def sixNodeSignedEndpointSourceNegUpper {gamma beta : Fin 6}
    (s : SixNodeSignedEndpointParameterizedSource gamma beta) :
    SixNodeSignedEndpointParameterizedSource gamma beta :=
  ((s.1.1, -s.1.2), s.2)

def sixNodeSignedEndpointTargetNegLower
    (t : SixNodeSignedEndpointParameterizedTarget) :
    SixNodeSignedEndpointParameterizedTarget :=
  ((-t.1.1, t.1.2), t.2)

def sixNodeSignedEndpointTargetNegUpper
    (t : SixNodeSignedEndpointParameterizedTarget) :
    SixNodeSignedEndpointParameterizedTarget :=
  ((t.1.1, -t.1.2), t.2)

theorem continuous_sixNodeSignedEndpointSourceNegLower
    {gamma beta : Fin 6} :
    Continuous (@sixNodeSignedEndpointSourceNegLower gamma beta) := by
  unfold sixNodeSignedEndpointSourceNegLower
  fun_prop

theorem continuous_sixNodeSignedEndpointSourceNegUpper
    {gamma beta : Fin 6} :
    Continuous (@sixNodeSignedEndpointSourceNegUpper gamma beta) := by
  unfold sixNodeSignedEndpointSourceNegUpper
  fun_prop

theorem continuous_sixNodeSignedEndpointTargetNegLower :
    Continuous sixNodeSignedEndpointTargetNegLower := by
  unfold sixNodeSignedEndpointTargetNegLower
  fun_prop

theorem continuous_sixNodeSignedEndpointTargetNegUpper :
    Continuous sixNodeSignedEndpointTargetNegUpper := by
  unfold sixNodeSignedEndpointTargetNegUpper
  fun_prop

theorem sixNodeMovingAffineNormalCoordinateMap_neg_lower
    (a b : ℝ)
    (rho sigma : SixNodeSignedEndpointParameterizedTarget → ℝ)
    (t : SixNodeSignedEndpointParameterizedTarget)
    (hrho : rho (sixNodeSignedEndpointTargetNegLower t) = rho t)
    (hsigma : sigma (sixNodeSignedEndpointTargetNegLower t) = sigma t) :
    sixNodeMovingAffineNormalCoordinateMap a b rho sigma
        (sixNodeSignedEndpointTargetNegLower t) =
      sixNodeSignedEndpointTargetNegLower
        (sixNodeMovingAffineNormalCoordinateMap a b rho sigma t) := by
  have hrho' : rho ((-t.1.1, t.1.2), t.2) = rho t := by
    simpa [sixNodeSignedEndpointTargetNegLower] using hrho
  have hsigma' : sigma ((-t.1.1, t.1.2), t.2) = sigma t := by
    simpa [sixNodeSignedEndpointTargetNegLower] using hsigma
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  funext i
  fin_cases i <;>
    simp [sixNodeMovingAffineNormalCoordinateMap,
      sixNodeSignedEndpointTargetNegLower, hrho', hsigma']

theorem sixNodeMovingAffineNormalCoordinateMap_neg_upper
    (a b : ℝ)
    (rho sigma : SixNodeSignedEndpointParameterizedTarget → ℝ)
    (t : SixNodeSignedEndpointParameterizedTarget)
    (hrho : rho (sixNodeSignedEndpointTargetNegUpper t) = rho t)
    (hsigma : sigma (sixNodeSignedEndpointTargetNegUpper t) = sigma t) :
    sixNodeMovingAffineNormalCoordinateMap a b rho sigma
        (sixNodeSignedEndpointTargetNegUpper t) =
      sixNodeSignedEndpointTargetNegUpper
        (sixNodeMovingAffineNormalCoordinateMap a b rho sigma t) := by
  have hrho' : rho ((t.1.1, -t.1.2), t.2) = rho t := by
    simpa [sixNodeSignedEndpointTargetNegUpper] using hrho
  have hsigma' : sigma ((t.1.1, -t.1.2), t.2) = sigma t := by
    simpa [sixNodeSignedEndpointTargetNegUpper] using hsigma
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  funext i
  fin_cases i <;>
    simp [sixNodeMovingAffineNormalCoordinateMap,
      sixNodeSignedEndpointTargetNegUpper, hrho', hsigma']

@[simp] theorem sixNodeSignedEndpointSourceNegLower_zero
    {gamma beta : Fin 6} :
    sixNodeSignedEndpointSourceNegLower
      (0 : SixNodeSignedEndpointParameterizedSource gamma beta) = 0 := by
  simp [sixNodeSignedEndpointSourceNegLower]

@[simp] theorem sixNodeSignedEndpointSourceNegUpper_zero
    {gamma beta : Fin 6} :
    sixNodeSignedEndpointSourceNegUpper
      (0 : SixNodeSignedEndpointParameterizedSource gamma beta) = 0 := by
  simp [sixNodeSignedEndpointSourceNegUpper]

/-- The first endpoint chart globally intertwines lower-amplitude
reflection. -/
theorem sixNodeSignedEndpointJointCoordinateMap_neg_lower
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (s : SixNodeSignedEndpointParameterizedSource gamma beta) :
    sixNodeSignedEndpointJointCoordinateMap lam base gamma beta pivot
        (sixNodeSignedEndpointSourceNegLower s) =
      sixNodeSignedEndpointTargetNegLower
        (sixNodeSignedEndpointJointCoordinateMap
          lam base gamma beta pivot s) := by
  apply Prod.ext
  · rfl
  · simp only [sixNodeSignedEndpointJointCoordinateMap,
      sixNodeSignedEndpointSourceNegLower,
      sixNodeSignedEndpointTargetNegLower,
      sixNodeSignedEndpointParameterizedWeight]
    rw [sixNodeSignedEndpointWeight_neg_lower]

/-- The first endpoint chart globally intertwines upper-amplitude
reflection. -/
theorem sixNodeSignedEndpointJointCoordinateMap_neg_upper
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (s : SixNodeSignedEndpointParameterizedSource gamma beta) :
    sixNodeSignedEndpointJointCoordinateMap lam base gamma beta pivot
        (sixNodeSignedEndpointSourceNegUpper s) =
      sixNodeSignedEndpointTargetNegUpper
        (sixNodeSignedEndpointJointCoordinateMap
          lam base gamma beta pivot s) := by
  apply Prod.ext
  · rfl
  · simp only [sixNodeSignedEndpointJointCoordinateMap,
      sixNodeSignedEndpointSourceNegUpper,
      sixNodeSignedEndpointTargetNegUpper,
      sixNodeSignedEndpointParameterizedWeight]
    rw [sixNodeSignedEndpointWeight_neg_upper]

theorem sixNodeSignedEndpointCurrentRoots_sourceNegLower
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (s : SixNodeSignedEndpointParameterizedSource gamma beta) :
    (sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
        ((sixNodeSignedEndpointSourceNegLower s).2,
          (sixNodeSignedEndpointSourceNegLower s).1) =
      sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
        (s.2, s.1)) ∧
    (sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
        ((sixNodeSignedEndpointSourceNegLower s).2,
          (sixNodeSignedEndpointSourceNegLower s).1) =
      sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
        (s.2, s.1)) := by
  constructor <;>
    simp only [sixNodeSignedEndpointCurrentLowerRoot,
      sixNodeSignedEndpointCurrentUpperRoot,
      sixNodeSignedEndpointCurrentQuadraticCoefficients,
      sixNodeSignedEndpointSourceNegLower] <;>
    rw [sixNodeSignedEndpointWeight_neg_lower]

theorem sixNodeSignedEndpointCurrentRoots_sourceNegUpper
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (s : SixNodeSignedEndpointParameterizedSource gamma beta) :
    (sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
        ((sixNodeSignedEndpointSourceNegUpper s).2,
          (sixNodeSignedEndpointSourceNegUpper s).1) =
      sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
        (s.2, s.1)) ∧
    (sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
        ((sixNodeSignedEndpointSourceNegUpper s).2,
          (sixNodeSignedEndpointSourceNegUpper s).1) =
      sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
        (s.2, s.1)) := by
  constructor <;>
    simp only [sixNodeSignedEndpointCurrentLowerRoot,
      sixNodeSignedEndpointCurrentUpperRoot,
      sixNodeSignedEndpointCurrentQuadraticCoefficients,
      sixNodeSignedEndpointSourceNegUpper] <;>
    rw [sixNodeSignedEndpointWeight_neg_upper]

/-- The first local inverse inherits both signed-amplitude reflections. -/
theorem eventually_sixNodeSignedEndpointJointCoordinateInverse_neg_amplitudes
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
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
    ((fun t ↦ inv (sixNodeSignedEndpointTargetNegLower t)) =ᶠ[nhds target₀]
      (fun t ↦ sixNodeSignedEndpointSourceNegLower (inv t))) ∧
    ((fun t ↦ inv (sixNodeSignedEndpointTargetNegUpper t)) =ᶠ[nhds target₀]
      (fun t ↦ sixNodeSignedEndpointSourceNegUpper (inv t))) := by
  dsimp only
  let e := sixNodeSignedEndpointJointCoordinateHomeomorph
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  let target₀ := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  have hzero : (0 : SixNodeSignedEndpointParameterizedSource gamma beta) ∈
      e.source :=
    zero_mem_sixNodeSignedEndpointJointCoordinateHomeomorph_source
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have hinv₀ : inv target₀ = 0 :=
    sixNodeSignedEndpointJointCoordinateInverse_left_inv
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime hzero
  have hinvCont : ContinuousAt inv target₀ :=
    (contDiffAt_sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime).continuousAt
  have hinvT : Tendsto inv (nhds target₀) (nhds 0) := by
    simpa only [hinv₀] using hinvCont.tendsto
  have hlowerT : Tendsto (@sixNodeSignedEndpointSourceNegLower gamma beta)
      (nhds 0) (nhds 0) := by
    have h : Tendsto (@sixNodeSignedEndpointSourceNegLower gamma beta)
        (nhds (0 : SixNodeSignedEndpointParameterizedSource gamma beta))
        (nhds (sixNodeSignedEndpointSourceNegLower
          (0 : SixNodeSignedEndpointParameterizedSource gamma beta))) :=
      (@continuous_sixNodeSignedEndpointSourceNegLower gamma beta).continuousAt.tendsto
    simpa only [sixNodeSignedEndpointSourceNegLower_zero] using h
  have hupperT : Tendsto (@sixNodeSignedEndpointSourceNegUpper gamma beta)
      (nhds 0) (nhds 0) := by
    have h : Tendsto (@sixNodeSignedEndpointSourceNegUpper gamma beta)
        (nhds (0 : SixNodeSignedEndpointParameterizedSource gamma beta))
        (nhds (sixNodeSignedEndpointSourceNegUpper
          (0 : SixNodeSignedEndpointParameterizedSource gamma beta))) :=
      (@continuous_sixNodeSignedEndpointSourceNegUpper gamma beta).continuousAt.tendsto
    simpa only [sixNodeSignedEndpointSourceNegUpper_zero] using h
  have hmapLower :
      (fun s ↦ e (sixNodeSignedEndpointSourceNegLower s)) =ᶠ[nhds 0]
        (fun s ↦ sixNodeSignedEndpointTargetNegLower (e s)) := by
    filter_upwards [] with s
    exact sixNodeSignedEndpointJointCoordinateMap_neg_lower
      lam base gamma beta pivot s
  have hmapUpper :
      (fun s ↦ e (sixNodeSignedEndpointSourceNegUpper s)) =ᶠ[nhds 0]
        (fun s ↦ sixNodeSignedEndpointTargetNegUpper (e s)) := by
    filter_upwards [] with s
    exact sixNodeSignedEndpointJointCoordinateMap_neg_upper
      lam base gamma beta pivot s
  constructor
  · have hinvT' : Tendsto e.symm (nhds target₀) (nhds 0) := by
      change Tendsto inv (nhds target₀) (nhds 0)
      exact hinvT
    have h := eventually_openPartialHomeomorph_symm_commutes e hzero
        (t₀ := target₀) (sourceReflect := sixNodeSignedEndpointSourceNegLower)
        (targetReflect := sixNodeSignedEndpointTargetNegLower)
        (by rfl) hinvT' hlowerT hmapLower
    change (fun t ↦ e.symm (sixNodeSignedEndpointTargetNegLower t)) =ᶠ[
      nhds target₀] (fun t ↦ sixNodeSignedEndpointSourceNegLower (e.symm t))
    exact h
  · have hinvT' : Tendsto e.symm (nhds target₀) (nhds 0) := by
      change Tendsto inv (nhds target₀) (nhds 0)
      exact hinvT
    have h := eventually_openPartialHomeomorph_symm_commutes e hzero
        (t₀ := target₀) (sourceReflect := sixNodeSignedEndpointSourceNegUpper)
        (targetReflect := sixNodeSignedEndpointTargetNegUpper)
        (by rfl) hinvT' hupperT hmapUpper
    change (fun t ↦ e.symm (sixNodeSignedEndpointTargetNegUpper t)) =ᶠ[
      nhds target₀] (fun t ↦ sixNodeSignedEndpointSourceNegUpper (e.symm t))
    exact h

/-- The moving-root normal coordinate map inherits both reflections from
the first inverse chart. -/
theorem eventually_sixNodeSignedEndpointMovingNormalCoordinateMap_neg_amplitudes
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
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
    let M := sixNodeSignedEndpointMovingNormalCoordinateMap
      lam base gamma beta pivot inv
    ((fun t ↦ M (sixNodeSignedEndpointTargetNegLower t)) =ᶠ[nhds target₀]
      (fun t ↦ sixNodeSignedEndpointTargetNegLower (M t))) ∧
    ((fun t ↦ M (sixNodeSignedEndpointTargetNegUpper t)) =ᶠ[nhds target₀]
      (fun t ↦ sixNodeSignedEndpointTargetNegUpper (M t))) := by
  dsimp only
  let target₀ := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  let M := sixNodeSignedEndpointMovingNormalCoordinateMap
    lam base gamma beta pivot inv
  obtain ⟨hinvLower, hinvUpper⟩ :=
    eventually_sixNodeSignedEndpointJointCoordinateInverse_neg_amplitudes
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  constructor
  · filter_upwards [hinvLower] with t ht
    have ht' : inv (sixNodeSignedEndpointTargetNegLower t) =
        sixNodeSignedEndpointSourceNegLower (inv t) := by
      exact ht
    have hroots := sixNodeSignedEndpointCurrentRoots_sourceNegLower
      lam base gamma beta pivot (inv t)
    have hlower :
        sixNodeSignedEndpointTargetCurrentLowerRoot
            lam base gamma beta pivot inv
              (sixNodeSignedEndpointTargetNegLower t) =
          sixNodeSignedEndpointTargetCurrentLowerRoot
            lam base gamma beta pivot inv t := by
      unfold sixNodeSignedEndpointTargetCurrentLowerRoot
      rw [ht']
      exact hroots.1
    have hupper :
        sixNodeSignedEndpointTargetCurrentUpperRoot
            lam base gamma beta pivot inv
              (sixNodeSignedEndpointTargetNegLower t) =
          sixNodeSignedEndpointTargetCurrentUpperRoot
            lam base gamma beta pivot inv t := by
      unfold sixNodeSignedEndpointTargetCurrentUpperRoot
      rw [ht']
      exact hroots.2
    exact sixNodeMovingAffineNormalCoordinateMap_neg_lower
      (lam gamma) (lam beta)
      (sixNodeSignedEndpointTargetCurrentLowerRoot
        lam base gamma beta pivot inv)
      (sixNodeSignedEndpointTargetCurrentUpperRoot
        lam base gamma beta pivot inv) t hlower hupper
  · filter_upwards [hinvUpper] with t ht
    have ht' : inv (sixNodeSignedEndpointTargetNegUpper t) =
        sixNodeSignedEndpointSourceNegUpper (inv t) := by
      exact ht
    have hroots := sixNodeSignedEndpointCurrentRoots_sourceNegUpper
      lam base gamma beta pivot (inv t)
    have hlower :
        sixNodeSignedEndpointTargetCurrentLowerRoot
            lam base gamma beta pivot inv
              (sixNodeSignedEndpointTargetNegUpper t) =
          sixNodeSignedEndpointTargetCurrentLowerRoot
            lam base gamma beta pivot inv t := by
      unfold sixNodeSignedEndpointTargetCurrentLowerRoot
      rw [ht']
      exact hroots.1
    have hupper :
        sixNodeSignedEndpointTargetCurrentUpperRoot
            lam base gamma beta pivot inv
              (sixNodeSignedEndpointTargetNegUpper t) =
          sixNodeSignedEndpointTargetCurrentUpperRoot
            lam base gamma beta pivot inv t := by
      unfold sixNodeSignedEndpointTargetCurrentUpperRoot
      rw [ht']
      exact hroots.2
    exact sixNodeMovingAffineNormalCoordinateMap_neg_upper
      (lam gamma) (lam beta)
      (sixNodeSignedEndpointTargetCurrentLowerRoot
        lam base gamma beta pivot inv)
      (sixNodeSignedEndpointTargetCurrentUpperRoot
        lam base gamma beta pivot inv) t hlower hupper

/-- The second local inverse, and hence the full signed moving-normal source
reconstruction, inherits both amplitude reflections. -/
theorem eventually_sixNodeSignedEndpointMovingNormalCoordinateInverse_neg_amplitudes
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
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
    ((fun t ↦ movingInv (sixNodeSignedEndpointTargetNegLower t)) =ᶠ[
        nhds target₀]
      (fun t ↦ sixNodeSignedEndpointTargetNegLower (movingInv t))) ∧
    ((fun t ↦ movingInv (sixNodeSignedEndpointTargetNegUpper t)) =ᶠ[
        nhds target₀]
      (fun t ↦ sixNodeSignedEndpointTargetNegUpper (movingInv t))) := by
  dsimp only
  let target₀ := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  let M := sixNodeSignedEndpointMovingNormalCoordinateMap
    lam base gamma beta pivot inv
  let e := sixNodeSignedEndpointMovingNormalCoordinateHomeomorph
    (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
    hdetNext henergyNext hsum hfixed hcoprime
  let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
    hdetNext henergyNext hsum hfixed hcoprime
  have hsource : target₀ ∈ e.source :=
    sixNodeSignedEndpointMovingNormalCoordinateHomeomorph_target0_mem_source
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hmap₀ : M target₀ = target₀ :=
    sixNodeSignedEndpointMovingNormalCoordinateMap_target0
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have hinv₀ : movingInv target₀ = target₀ :=
    sixNodeSignedEndpointMovingNormalCoordinateInverse_target0
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hinvCont : ContinuousAt movingInv target₀ :=
    (contDiffAt_sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime).continuousAt
  have hinvT : Tendsto movingInv (nhds target₀) (nhds target₀) := by
    simpa only [hinv₀] using hinvCont.tendsto
  have htargetLower₀ : sixNodeSignedEndpointTargetNegLower target₀ =
      target₀ := by
    apply Prod.ext
    · change (-(0 : ℝ), (0 : ℝ)) = (0, 0)
      simp
    · rfl
  have htargetUpper₀ : sixNodeSignedEndpointTargetNegUpper target₀ =
      target₀ := by
    apply Prod.ext
    · change ((0 : ℝ), -(0 : ℝ)) = (0, 0)
      simp
    · rfl
  have hlowerT : Tendsto sixNodeSignedEndpointTargetNegLower
      (nhds target₀) (nhds target₀) := by
    have h : Tendsto sixNodeSignedEndpointTargetNegLower
        (nhds target₀)
        (nhds (sixNodeSignedEndpointTargetNegLower target₀)) :=
      continuous_sixNodeSignedEndpointTargetNegLower.continuousAt.tendsto
    simpa only [htargetLower₀] using h
  have hupperT : Tendsto sixNodeSignedEndpointTargetNegUpper
      (nhds target₀) (nhds target₀) := by
    have h : Tendsto sixNodeSignedEndpointTargetNegUpper
        (nhds target₀)
        (nhds (sixNodeSignedEndpointTargetNegUpper target₀)) :=
      continuous_sixNodeSignedEndpointTargetNegUpper.continuousAt.tendsto
    simpa only [htargetUpper₀] using h
  obtain ⟨hmapLower, hmapUpper⟩ :=
    eventually_sixNodeSignedEndpointMovingNormalCoordinateMap_neg_amplitudes
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have hinvT' : Tendsto e.symm (nhds target₀) (nhds target₀) := by
    change Tendsto movingInv (nhds target₀) (nhds target₀)
    exact hinvT
  constructor
  · have h := eventually_openPartialHomeomorph_symm_commutes e hsource
        (t₀ := target₀) (sourceReflect := sixNodeSignedEndpointTargetNegLower)
        (targetReflect := sixNodeSignedEndpointTargetNegLower)
        (by change M target₀ = target₀; exact hmap₀)
        hinvT' hlowerT hmapLower
    change (fun t ↦ e.symm (sixNodeSignedEndpointTargetNegLower t)) =ᶠ[
      nhds target₀] (fun t ↦ sixNodeSignedEndpointTargetNegLower (e.symm t))
    exact h
  · have h := eventually_openPartialHomeomorph_symm_commutes e hsource
        (t₀ := target₀) (sourceReflect := sixNodeSignedEndpointTargetNegUpper)
        (targetReflect := sixNodeSignedEndpointTargetNegUpper)
        (by change M target₀ = target₀; exact hmap₀)
        hinvT' hupperT hmapUpper
    change (fun t ↦ e.symm (sixNodeSignedEndpointTargetNegUpper t)) =ᶠ[
      nhds target₀] (fun t ↦ sixNodeSignedEndpointTargetNegUpper (e.symm t))
    exact h

/-- The composite reconstruction from moving-normal target coordinates all
the way back to the signed source chart is reflection-equivariant. -/
theorem eventually_sixNodeSignedEndpointMovingNormalSource_neg_amplitudes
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
    let source := fun t ↦ inv (movingInv t)
    ((fun t ↦ source (sixNodeSignedEndpointTargetNegLower t)) =ᶠ[
        nhds target₀]
      (fun t ↦ sixNodeSignedEndpointSourceNegLower (source t))) ∧
    ((fun t ↦ source (sixNodeSignedEndpointTargetNegUpper t)) =ᶠ[
        nhds target₀]
      (fun t ↦ sixNodeSignedEndpointSourceNegUpper (source t))) := by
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
  obtain ⟨hinvLower, hinvUpper⟩ :=
    eventually_sixNodeSignedEndpointJointCoordinateInverse_neg_amplitudes
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  obtain ⟨hmovingLower, hmovingUpper⟩ :=
    eventually_sixNodeSignedEndpointMovingNormalCoordinateInverse_neg_amplitudes
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hmoving₀ : movingInv target₀ = target₀ :=
    sixNodeSignedEndpointMovingNormalCoordinateInverse_target0
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hmovingCont : ContinuousAt movingInv target₀ :=
    (contDiffAt_sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime).continuousAt
  have hmovingT : Tendsto movingInv (nhds target₀) (nhds target₀) := by
    simpa only [hmoving₀] using hmovingCont.tendsto
  have hinvLower' := hmovingT.eventually hinvLower
  have hinvUpper' := hmovingT.eventually hinvUpper
  constructor
  · filter_upwards [hmovingLower, hinvLower'] with t hm hi
    have hm' : movingInv (sixNodeSignedEndpointTargetNegLower t) =
        sixNodeSignedEndpointTargetNegLower (movingInv t) := by
      exact hm
    have hi' : inv (sixNodeSignedEndpointTargetNegLower (movingInv t)) =
        sixNodeSignedEndpointSourceNegLower (inv (movingInv t)) := by
      exact hi
    change inv (movingInv (sixNodeSignedEndpointTargetNegLower t)) =
      sixNodeSignedEndpointSourceNegLower (inv (movingInv t))
    rw [hm', hi']
  · filter_upwards [hmovingUpper, hinvUpper'] with t hm hi
    have hm' : movingInv (sixNodeSignedEndpointTargetNegUpper t) =
        sixNodeSignedEndpointTargetNegUpper (movingInv t) := by
      exact hm
    have hi' : inv (sixNodeSignedEndpointTargetNegUpper (movingInv t)) =
        sixNodeSignedEndpointSourceNegUpper (inv (movingInv t)) := by
      exact hi
    change inv (movingInv (sixNodeSignedEndpointTargetNegUpper t)) =
      sixNodeSignedEndpointSourceNegUpper (inv (movingInv t))
    rw [hm', hi']

end

end ProofProject
