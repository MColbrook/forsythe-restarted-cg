module

public import ProofProject.SixNodeSignedEndpointNormalCoordinates

@[expose] public section


/-!
# Signed endpoint coordinates using the moving quadratic roots

The first parameterized inverse chart records the values of the actual
affine normal at the two fixed omitted spectral nodes.  This module makes
the second, harmless coordinate change: it replaces those fixed-node
values by evaluation at the two labelled roots of the current recovered
quadratic.  Signed amplitudes remain external parameters throughout.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators

set_option maxHeartbeats 3000000

/-! ## The elementary moving-evaluation derivative -/

/-- Barycentric evaluation of an affine polynomial, based at its first
prescribed value. -/
theorem sixNodeAffineFromRootValues_eval_eq_first_add
    {a b : ℝ} (hab : a ≠ b) (z : Fin 2 → ℝ) (r : ℝ) :
    (sixNodeAffineFromRootValues a b z).eval r =
      z 0 + (r - a) / (b - a) * (z 1 - z 0) := by
  unfold sixNodeAffineFromRootValues
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X]
  field_simp [hab, hab.symm]
  ring

/-- Symmetric barycentric evaluation based at the second prescribed
value. -/
theorem sixNodeAffineFromRootValues_eval_eq_second_add
    {a b : ℝ} (hab : a ≠ b) (z : Fin 2 → ℝ) (r : ℝ) :
    (sixNodeAffineFromRootValues a b z).eval r =
      z 1 + (r - b) / (b - a) * (z 1 - z 0) := by
  rw [sixNodeAffineFromRootValues_eval_eq_first_add hab]
  field_simp [hab, hab.symm]
  ring

/-- Replace the two fixed-node values in a parameterized target by the
values of their affine interpolant at two supplied moving roots. -/
def sixNodeMovingAffineNormalCoordinateMap
    (a b : ℝ)
    (rho sigma : SixNodeSignedEndpointParameterizedTarget → ℝ) :
    SixNodeSignedEndpointParameterizedTarget →
      SixNodeSignedEndpointParameterizedTarget :=
  fun t ↦ (t.1, (t.2.1,
    ![(sixNodeAffineFromRootValues a b t.2.2).eval (rho t),
      (sixNodeAffineFromRootValues a b t.2.2).eval (sigma t)]))

/-- Explicit form of the moving-evaluation coordinate map.  This version is
convenient for smoothness: it contains only ordinary arithmetic operations
on the ambient finite-dimensional vector space. -/
theorem sixNodeMovingAffineNormalCoordinateMap_eq_explicit
    {a b : ℝ} (hab : a ≠ b)
    (rho sigma : SixNodeSignedEndpointParameterizedTarget → ℝ) :
    sixNodeMovingAffineNormalCoordinateMap a b rho sigma =
      fun t ↦ (t.1, (t.2.1,
        ![t.2.2 0 + (rho t - a) / (b - a) * (t.2.2 1 - t.2.2 0),
          t.2.2 1 + (sigma t - b) / (b - a) *
            (t.2.2 1 - t.2.2 0)])) := by
  funext t
  simp only [sixNodeMovingAffineNormalCoordinateMap]
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  funext i
  fin_cases i
  · exact sixNodeAffineFromRootValues_eval_eq_first_add hab _ _
  · exact sixNodeAffineFromRootValues_eval_eq_second_add hab _ _

/-- At a zero-normal point where the two moving roots equal the fixed
nodes, the moving-evaluation coordinate change has identity derivative.
No derivative formula for either root is needed. -/
theorem hasFDerivAt_sixNodeMovingAffineNormalCoordinateMap_id
    {a b : ℝ} (hab : a ≠ b)
    {rho sigma : SixNodeSignedEndpointParameterizedTarget → ℝ}
    {t₀ : SixNodeSignedEndpointParameterizedTarget}
    (hrho : DifferentiableAt ℝ rho t₀)
    (hsigma : DifferentiableAt ℝ sigma t₀)
    (hrho₀ : rho t₀ = a) (hsigma₀ : sigma t₀ = b)
    (hnormal₀ : t₀.2.2 = 0) :
    HasFDerivAt
      (sixNodeMovingAffineNormalCoordinateMap a b rho sigma)
      (ContinuousLinearMap.id ℝ
        SixNodeSignedEndpointParameterizedTarget) t₀ := by
  let d : SixNodeSignedEndpointParameterizedTarget → ℝ :=
    fun t ↦ t.2.2 1 - t.2.2 0
  let cRho : SixNodeSignedEndpointParameterizedTarget → ℝ :=
    fun t ↦ (rho t - a) / (b - a)
  let cSigma : SixNodeSignedEndpointParameterizedTarget → ℝ :=
    fun t ↦ (sigma t - b) / (b - a)
  have hd : DifferentiableAt ℝ d t₀ := by
    dsimp [d]
    fun_prop
  have hcRho : DifferentiableAt ℝ cRho t₀ := by
    dsimp [cRho]
    fun_prop
  have hcSigma : DifferentiableAt ℝ cSigma t₀ := by
    dsimp [cSigma]
    fun_prop
  have hd₀ : d t₀ = 0 := by
    simp [d, hnormal₀]
  have hcRho₀ : cRho t₀ = 0 := by
    simp [cRho, hrho₀]
  have hcSigma₀ : cSigma t₀ = 0 := by
    simp [cSigma, hsigma₀]
  have hcrossRho : HasFDerivAt (cRho * d)
      (0 : SixNodeSignedEndpointParameterizedTarget →L[ℝ] ℝ) t₀ := by
    have h := hcRho.hasFDerivAt.mul hd.hasFDerivAt
    have hderiv : cRho t₀ • fderiv ℝ d t₀ +
        d t₀ • fderiv ℝ cRho t₀ =
          (0 : SixNodeSignedEndpointParameterizedTarget →L[ℝ] ℝ) := by
      rw [hcRho₀, hd₀]
      simp
    rw [hderiv] at h
    exact h
  have hcrossSigma : HasFDerivAt (cSigma * d)
      (0 : SixNodeSignedEndpointParameterizedTarget →L[ℝ] ℝ) t₀ := by
    have h := hcSigma.hasFDerivAt.mul hd.hasFDerivAt
    have hderiv : cSigma t₀ • fderiv ℝ d t₀ +
        d t₀ • fderiv ℝ cSigma t₀ =
          (0 : SixNodeSignedEndpointParameterizedTarget →L[ℝ] ℝ) := by
      rw [hcSigma₀, hd₀]
      simp
    rw [hderiv] at h
    exact h
  have hcross : HasFDerivAt
      (fun t : SixNodeSignedEndpointParameterizedTarget ↦
        ![(cRho * d) t, (cSigma * d) t])
      (0 : SixNodeSignedEndpointParameterizedTarget →L[ℝ] (Fin 2 → ℝ))
      t₀ := by
    rw [hasFDerivAt_pi']
    intro i
    fin_cases i
    · change HasFDerivAt (cRho * d) 0 t₀
      exact hcrossRho
    · change HasFDerivAt (cSigma * d) 0 t₀
      exact hcrossSigma
  have hzeroAmp : HasFDerivAt
      (fun _ : SixNodeSignedEndpointParameterizedTarget ↦ (0 : ℝ × ℝ))
      (0 : SixNodeSignedEndpointParameterizedTarget →L[ℝ] (ℝ × ℝ)) t₀ :=
    hasFDerivAt_const (𝕜 := ℝ) 0 t₀
  have hzeroEnergy : HasFDerivAt
      (fun _ : SixNodeSignedEndpointParameterizedTarget ↦ (0 : ℝ))
      (0 : SixNodeSignedEndpointParameterizedTarget →L[ℝ] ℝ) t₀ :=
    hasFDerivAt_const (𝕜 := ℝ) 0 t₀
  have hcorrectionRaw := hzeroAmp.prodMk (hzeroEnergy.prodMk hcross)
  have hzeroProd : ContinuousLinearMap.prod
      (0 : SixNodeSignedEndpointParameterizedTarget →L[ℝ] (ℝ × ℝ))
      (ContinuousLinearMap.prod
        (0 : SixNodeSignedEndpointParameterizedTarget →L[ℝ] ℝ)
        (0 : SixNodeSignedEndpointParameterizedTarget →L[ℝ]
          (Fin 2 → ℝ))) = 0 := by
    ext v <;> rfl
  rw [hzeroProd] at hcorrectionRaw
  have hwholeRaw := (hasFDerivAt_id t₀).add hcorrectionRaw
  simp only [add_zero] at hwholeRaw
  have hfun : sixNodeMovingAffineNormalCoordinateMap a b rho sigma =
      id + fun t : SixNodeSignedEndpointParameterizedTarget ↦
        ((0 : ℝ × ℝ), ((0 : ℝ),
          ![(cRho * d) t, (cSigma * d) t])) := by
    funext t
    simp only [Pi.add_apply, id_eq]
    apply Prod.ext
    · simp [sixNodeMovingAffineNormalCoordinateMap]
    apply Prod.ext
    · simp [sixNodeMovingAffineNormalCoordinateMap]
    funext i
    fin_cases i
    · change (sixNodeAffineFromRootValues a b t.2.2).eval (rho t) =
        t.2.2 0 + cRho t * d t
      rw [sixNodeAffineFromRootValues_eval_eq_first_add hab]
    · change (sixNodeAffineFromRootValues a b t.2.2).eval (sigma t) =
        t.2.2 1 + cSigma t * d t
      rw [sixNodeAffineFromRootValues_eval_eq_second_add hab]
  rw [hfun]
  exact hwholeRaw

/-! ## The moving-normal target chart -/

/-- Current lower root, reconstructed from a point in the first target
chart.  The supplied inverse is kept explicit so this definition can also
be reused while comparing overlapping local charts. -/
def sixNodeSignedEndpointTargetCurrentLowerRoot
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (inv : SixNodeSignedEndpointParameterizedTarget →
      SixNodeSignedEndpointParameterizedSource gamma beta)
    (t : SixNodeSignedEndpointParameterizedTarget) : ℝ :=
  sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
    ((inv t).2, (inv t).1)

/-- Current upper root in the first target chart. -/
def sixNodeSignedEndpointTargetCurrentUpperRoot
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (inv : SixNodeSignedEndpointParameterizedTarget →
      SixNodeSignedEndpointParameterizedSource gamma beta)
    (t : SixNodeSignedEndpointParameterizedTarget) : ℝ :=
  sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
    ((inv t).2, (inv t).1)

/-- Replace the fixed-node values of the actual affine normal by its values
at the two current labelled roots. -/
def sixNodeSignedEndpointMovingNormalCoordinateMap
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (inv : SixNodeSignedEndpointParameterizedTarget →
      SixNodeSignedEndpointParameterizedSource gamma beta) :
    SixNodeSignedEndpointParameterizedTarget →
      SixNodeSignedEndpointParameterizedTarget :=
  sixNodeMovingAffineNormalCoordinateMap (lam gamma) (lam beta)
    (sixNodeSignedEndpointTargetCurrentLowerRoot
      lam base gamma beta pivot inv)
    (sixNodeSignedEndpointTargetCurrentUpperRoot
      lam base gamma beta pivot inv)

/-- Smoothness of the current lower root in the first target chart. -/
theorem contDiffAt_sixNodeSignedEndpointTargetCurrentLowerRoot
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
    let target0 := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointTargetCurrentLowerRoot
        lam base gamma beta pivot inv) target0 := by
  dsimp only
  let target0 := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  have hinv0 : inv target0 = 0 := by
    exact sixNodeSignedEndpointJointCoordinateInverse_left_inv
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
      (zero_mem_sixNodeSignedEndpointJointCoordinateHomeomorph_source
        (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext hsum hfixed hcoprime)
  have hinv : ContDiffAt ℝ ⊤ inv target0 :=
    contDiffAt_sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  let reorder : SixNodeSignedEndpointParameterizedSource gamma beta →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun s ↦ (s.2, s.1)
  have hreorder : ContDiff ℝ ⊤ reorder := by
    fun_prop
  have hcomp : ContDiffAt ℝ ⊤ (fun t ↦ reorder (inv t)) target0 :=
    hreorder.contDiffAt.comp target0 hinv
  have houter := contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
    (gamma := gamma) (beta := beta) (pivot := pivot)
    hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hreorder0 : reorder (inv target0) =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    rw [hinv0]
    rfl
  have houter0 : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointCurrentLowerRoot
        lam base gamma beta pivot) (reorder (inv target0)) := by
    rw [hreorder0]
    exact houter
  exact houter0.comp target0 hcomp

/-- Smoothness of the current upper root in the first target chart. -/
theorem contDiffAt_sixNodeSignedEndpointTargetCurrentUpperRoot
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
    let target0 := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointTargetCurrentUpperRoot
        lam base gamma beta pivot inv) target0 := by
  dsimp only
  let target0 := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  have hinv0 : inv target0 = 0 := by
    exact sixNodeSignedEndpointJointCoordinateInverse_left_inv
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
      (zero_mem_sixNodeSignedEndpointJointCoordinateHomeomorph_source
        (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext hsum hfixed hcoprime)
  have hinv : ContDiffAt ℝ ⊤ inv target0 :=
    contDiffAt_sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  let reorder : SixNodeSignedEndpointParameterizedSource gamma beta →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
    fun s ↦ (s.2, s.1)
  have hreorder : ContDiff ℝ ⊤ reorder := by
    fun_prop
  have hcomp : ContDiffAt ℝ ⊤ (fun t ↦ reorder (inv t)) target0 :=
    hreorder.contDiffAt.comp target0 hinv
  have houter := contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
    (gamma := gamma) (beta := beta) (pivot := pivot)
    hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hreorder0 : reorder (inv target0) =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    rw [hinv0]
    rfl
  have houter0 : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointCurrentUpperRoot
        lam base gamma beta pivot) (reorder (inv target0)) := by
    rw [hreorder0]
    exact houter
  exact houter0.comp target0 hcomp

/-- At a regular fixed-sheet base point, the two fixed-node normal values
recorded by the first target chart vanish. -/
theorem sixNodeSignedEndpointJointCoordinateMap_zero_normal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    (sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0).2.2 = 0 := by
  have hU : sixNodeExplicitFactorNormal lam base = 0 :=
    (sixNode_explicit_fixedSheet_base_coordinates_of_regular
      hlam hdet henergy hdetNext henergyNext hfixed).2.2
  simp only [sixNodeSignedEndpointJointCoordinateMap,
    sixNodeSignedEndpointParameterizedWeight_zero]
  rw [sixNodeBoundaryFactorProjection_apply]
  funext j
  fin_cases j <;>
    simp [sixNodeExplicitFactorCoordinates,
      sixNodeExplicitFactorNormalCoefficients, hU]

/-- The second target coordinate change has identity derivative at the
two-face base point. -/
theorem hasFDerivAt_sixNodeSignedEndpointMovingNormalCoordinateMap_id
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
    let target0 := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
    HasFDerivAt
      (sixNodeSignedEndpointMovingNormalCoordinateMap
        lam base gamma beta pivot inv)
      (ContinuousLinearMap.id ℝ
        SixNodeSignedEndpointParameterizedTarget) target0 := by
  dsimp only
  let target0 := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  let rho := sixNodeSignedEndpointTargetCurrentLowerRoot
    lam base gamma beta pivot inv
  let sigma := sixNodeSignedEndpointTargetCurrentUpperRoot
    lam base gamma beta pivot inv
  have hinv0 : inv target0 = 0 := by
    exact sixNodeSignedEndpointJointCoordinateInverse_left_inv
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
      (zero_mem_sixNodeSignedEndpointJointCoordinateHomeomorph_source
        (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
        henergyNext hsum hfixed hcoprime)
  have hrho : ContDiffAt ℝ ⊤ rho target0 :=
    contDiffAt_sixNodeSignedEndpointTargetCurrentLowerRoot
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have hsigma : ContDiffAt ℝ ⊤ sigma target0 :=
    contDiffAt_sixNodeSignedEndpointTargetCurrentUpperRoot
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have horigin :=
    sixNodeSignedEndpointCurrentQuadraticCoefficients_origin
      (pivot := pivot) hlam hdet henergy hgb hbaseGamma hbaseBeta
  have hrho0 : rho target0 = lam gamma := by
    dsimp [rho, sixNodeSignedEndpointTargetCurrentLowerRoot]
    rw [hinv0]
    exact sixNodeLowerRootOfCoefficients_eq horigin.1 horigin.2 horder
  have hsigma0 : sigma target0 = lam beta := by
    dsimp [sigma, sixNodeSignedEndpointTargetCurrentUpperRoot]
    rw [hinv0]
    exact sixNodeUpperRootOfCoefficients_eq horigin.1 horigin.2 horder
  have hnormal0 : target0.2.2 = 0 := by
    exact sixNodeSignedEndpointJointCoordinateMap_zero_normal
      hlam hdet henergy hdetNext henergyNext hfixed
  exact hasFDerivAt_sixNodeMovingAffineNormalCoordinateMap_id
    (hlam.ne hgb) (hrho.differentiableAt (by simp))
      (hsigma.differentiableAt (by simp))
      hrho0 hsigma0 hnormal0

/-- The second target coordinate change is smooth at the two-face base. -/
theorem contDiffAt_sixNodeSignedEndpointMovingNormalCoordinateMap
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
    let target0 := sixNodeSignedEndpointJointCoordinateMap
      lam base gamma beta pivot 0
    let inv := sixNodeSignedEndpointJointCoordinateInverse
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointMovingNormalCoordinateMap
        lam base gamma beta pivot inv) target0 := by
  dsimp only
  let target0 := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  have hrho := contDiffAt_sixNodeSignedEndpointTargetCurrentLowerRoot
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  have hsigma := contDiffAt_sixNodeSignedEndpointTargetCurrentUpperRoot
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  dsimp [sixNodeSignedEndpointMovingNormalCoordinateMap]
  rw [sixNodeMovingAffineNormalCoordinateMap_eq_explicit (hlam.ne hgb)]
  have hz0 : ContDiffAt ℝ ⊤
      (fun t : SixNodeSignedEndpointParameterizedTarget ↦ t.2.2 0)
      target0 := by
    fun_prop
  have hz1 : ContDiffAt ℝ ⊤
      (fun t : SixNodeSignedEndpointParameterizedTarget ↦ t.2.2 1)
      target0 := by
    fun_prop
  have hfirst : ContDiffAt ℝ ⊤
      (fun t : SixNodeSignedEndpointParameterizedTarget ↦
        t.2.2 0 +
          (sixNodeSignedEndpointTargetCurrentLowerRoot
              lam base gamma beta pivot inv t - lam gamma) /
            (lam beta - lam gamma) * (t.2.2 1 - t.2.2 0)) target0 := by
    fun_prop
  have hsecond : ContDiffAt ℝ ⊤
      (fun t : SixNodeSignedEndpointParameterizedTarget ↦
        t.2.2 1 +
          (sixNodeSignedEndpointTargetCurrentUpperRoot
              lam base gamma beta pivot inv t - lam beta) /
            (lam beta - lam gamma) * (t.2.2 1 - t.2.2 0)) target0 := by
    fun_prop
  have hnormal : ContDiffAt ℝ ⊤
      (fun t : SixNodeSignedEndpointParameterizedTarget ↦
        ![t.2.2 0 +
            (sixNodeSignedEndpointTargetCurrentLowerRoot
                lam base gamma beta pivot inv t - lam gamma) /
              (lam beta - lam gamma) * (t.2.2 1 - t.2.2 0),
          t.2.2 1 +
            (sixNodeSignedEndpointTargetCurrentUpperRoot
                lam base gamma beta pivot inv t - lam beta) /
              (lam beta - lam gamma) * (t.2.2 1 - t.2.2 0)]) target0 := by
    rw [contDiffAt_pi]
    intro i
    fin_cases i
    · exact hfirst
    · exact hsecond
  have hamp : ContDiffAt ℝ ⊤
      (fun t : SixNodeSignedEndpointParameterizedTarget ↦ t.1) target0 := by
    fun_prop
  have henergyCoord : ContDiffAt ℝ ⊤
      (fun t : SixNodeSignedEndpointParameterizedTarget ↦ t.2.1)
      target0 := by
    fun_prop
  exact hamp.prodMk (henergyCoord.prodMk hnormal)

/-- Local inverse chart whose last two coordinates are the values of the
actual affine normal at the two current labelled roots. -/
noncomputable def sixNodeSignedEndpointMovingNormalCoordinateHomeomorph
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
    OpenPartialHomeomorph
      SixNodeSignedEndpointParameterizedTarget
      SixNodeSignedEndpointParameterizedTarget := by
  let target0 := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  let M := sixNodeSignedEndpointMovingNormalCoordinateMap
    lam base gamma beta pivot inv
  have hsmooth : ContDiffAt ℝ ⊤ M target0 :=
    contDiffAt_sixNodeSignedEndpointMovingNormalCoordinateMap
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have hderiv : HasFDerivAt M
      (ContinuousLinearMap.id ℝ
        SixNodeSignedEndpointParameterizedTarget) target0 :=
    hasFDerivAt_sixNodeSignedEndpointMovingNormalCoordinateMap_id
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  let e : SixNodeSignedEndpointParameterizedTarget ≃L[ℝ]
      SixNodeSignedEndpointParameterizedTarget :=
    ContinuousLinearEquiv.refl ℝ
      SixNodeSignedEndpointParameterizedTarget
  have hderivE : HasFDerivAt M
      (e : SixNodeSignedEndpointParameterizedTarget →L[ℝ]
        SixNodeSignedEndpointParameterizedTarget) target0 := by
    simpa [e] using hderiv
  exact hsmooth.toOpenPartialHomeomorph M hderivE (by simp)

end

end ProofProject
