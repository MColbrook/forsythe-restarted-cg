module

public import ProofProject.SixNodeSignedEndpointMovingNormalChart

@[expose] public section


/-!
# Signed endpoint return in moving-root normal coordinates

This module uses the second inverse-function chart to replace the two normal
values at fixed omitted spectral nodes by the values of the actual affine
normal at the two moving current roots. It also transports the exact outer
signed-amplitude square factors through that chart.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators

set_option maxHeartbeats 5000000

/-- If the stored affine normal is zero, changing its evaluation points does
nothing, independently of the moving root functions. -/
theorem sixNodeMovingAffineNormalCoordinateMap_eq_self_of_normal_zero
    {a b : ℝ}
    (rho sigma : SixNodeSignedEndpointParameterizedTarget → ℝ)
    {t : SixNodeSignedEndpointParameterizedTarget}
    (hnormal : t.2.2 = 0) :
    sixNodeMovingAffineNormalCoordinateMap a b rho sigma t = t := by
  unfold sixNodeMovingAffineNormalCoordinateMap
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  funext i
  fin_cases i <;>
    simp [hnormal, sixNodeAffineFromRootValues]

/-- The two-face image in the first target chart is fixed by the
moving-normal coordinate change. -/
theorem sixNodeSignedEndpointMovingNormalCoordinateMap_target0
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
    sixNodeSignedEndpointMovingNormalCoordinateMap
      lam base gamma beta pivot inv target0 = target0 := by
  dsimp only
  apply sixNodeMovingAffineNormalCoordinateMap_eq_self_of_normal_zero
  exact sixNodeSignedEndpointJointCoordinateMap_zero_normal
    hlam hdet henergy hdetNext henergyNext hfixed

/-- The first target base belongs to the source of the moving-normal local
homeomorphism. -/
theorem sixNodeSignedEndpointMovingNormalCoordinateHomeomorph_target0_mem_source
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
    sixNodeSignedEndpointJointCoordinateMap lam base gamma beta pivot 0 ∈
      (sixNodeSignedEndpointMovingNormalCoordinateHomeomorph
        (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hsum hfixed hcoprime).source := by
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
  let eLin : SixNodeSignedEndpointParameterizedTarget ≃L[ℝ]
      SixNodeSignedEndpointParameterizedTarget :=
    ContinuousLinearEquiv.refl ℝ
      SixNodeSignedEndpointParameterizedTarget
  have hderivE : HasFDerivAt M
      (eLin : SixNodeSignedEndpointParameterizedTarget →L[ℝ]
        SixNodeSignedEndpointParameterizedTarget) target0 := by
    simpa [eLin] using hderiv
  exact hsmooth.mem_toOpenPartialHomeomorph_source hderivE (by simp)

/-- Total-function presentation of the second local inverse. -/
noncomputable def sixNodeSignedEndpointMovingNormalCoordinateInverse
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
    SixNodeSignedEndpointParameterizedTarget →
      SixNodeSignedEndpointParameterizedTarget :=
  (sixNodeSignedEndpointMovingNormalCoordinateHomeomorph
    (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
    hdetNext henergyNext hsum hfixed hcoprime).symm

/-- The second inverse fixes the two-face base point. -/
theorem sixNodeSignedEndpointMovingNormalCoordinateInverse_target0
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
    sixNodeSignedEndpointMovingNormalCoordinateInverse
        (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hsum hfixed hcoprime
        (sixNodeSignedEndpointJointCoordinateMap
          lam base gamma beta pivot 0) =
      sixNodeSignedEndpointJointCoordinateMap
        lam base gamma beta pivot 0 := by
  let e := sixNodeSignedEndpointMovingNormalCoordinateHomeomorph
    (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
    hdetNext henergyNext hsum hfixed hcoprime
  let target0 := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  have hsource : target0 ∈ e.source :=
    sixNodeSignedEndpointMovingNormalCoordinateHomeomorph_target0_mem_source
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hleft := e.left_inv hsource
  have hmap : e target0 = target0 := by
    change sixNodeSignedEndpointMovingNormalCoordinateMap
      lam base gamma beta pivot
        (sixNodeSignedEndpointJointCoordinateInverse
          (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
          hdetNext henergyNext hsum hfixed hcoprime) target0 = target0
    exact sixNodeSignedEndpointMovingNormalCoordinateMap_target0
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  change e.symm target0 = target0
  calc
    e.symm target0 = e.symm (e target0) := congrArg e.symm hmap.symm
    _ = target0 := hleft

/-- The moving-normal inverse is smooth at the common base point. -/
theorem contDiffAt_sixNodeSignedEndpointMovingNormalCoordinateInverse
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
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointMovingNormalCoordinateInverse
        (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hsum hfixed hcoprime)
      (sixNodeSignedEndpointJointCoordinateMap
        lam base gamma beta pivot 0) := by
  let e := sixNodeSignedEndpointMovingNormalCoordinateHomeomorph
    (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
    hdetNext henergyNext hsum hfixed hcoprime
  let target0 := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  let M := sixNodeSignedEndpointMovingNormalCoordinateMap
    lam base gamma beta pivot inv
  have hsource : target0 ∈ e.source :=
    sixNodeSignedEndpointMovingNormalCoordinateHomeomorph_target0_mem_source
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hmap : e target0 = target0 := by
    change M target0 = target0
    exact sixNodeSignedEndpointMovingNormalCoordinateMap_target0
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have htarget : target0 ∈ e.target := by
    have h := e.map_source hsource
    rw [hmap] at h
    exact h
  have hinv0 : e.symm target0 = target0 := by
    change sixNodeSignedEndpointMovingNormalCoordinateInverse
        (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
        hdetNext henergyNext hsum hfixed hcoprime target0 = target0
    exact sixNodeSignedEndpointMovingNormalCoordinateInverse_target0
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hderiv : HasFDerivAt e
      (ContinuousLinearMap.id ℝ
        SixNodeSignedEndpointParameterizedTarget) (e.symm target0) := by
    rw [hinv0]
    change HasFDerivAt M
      (ContinuousLinearMap.id ℝ
        SixNodeSignedEndpointParameterizedTarget) target0
    exact hasFDerivAt_sixNodeSignedEndpointMovingNormalCoordinateMap_id
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hsmooth : ContDiffAt ℝ ⊤ e (e.symm target0) := by
    rw [hinv0]
    change ContDiffAt ℝ ⊤ M target0
    exact contDiffAt_sixNodeSignedEndpointMovingNormalCoordinateMap
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  let eLin : SixNodeSignedEndpointParameterizedTarget ≃L[ℝ]
      SixNodeSignedEndpointParameterizedTarget :=
    ContinuousLinearEquiv.refl ℝ
      SixNodeSignedEndpointParameterizedTarget
  have hderivE : HasFDerivAt e
      (eLin : SixNodeSignedEndpointParameterizedTarget →L[ℝ]
        SixNodeSignedEndpointParameterizedTarget) (e.symm target0) := by
    simpa [eLin] using hderiv
  change ContDiffAt ℝ ⊤ e.symm target0
  exact e.contDiffAt_symm htarget hderivE hsmooth

/-- On a neighborhood of the base, applying the moving-normal map to its
total local inverse returns the input exactly. -/
theorem eventually_sixNodeSignedEndpointMovingNormalCoordinate_right_inv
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
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
    ∀ᶠ t in nhds target0,
      sixNodeSignedEndpointMovingNormalCoordinateMap
        lam base gamma beta pivot inv (movingInv t) = t := by
  dsimp only
  let e := sixNodeSignedEndpointMovingNormalCoordinateHomeomorph
    (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
    hdetNext henergyNext hsum hfixed hcoprime
  let target0 := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  have hsource : target0 ∈ e.source :=
    sixNodeSignedEndpointMovingNormalCoordinateHomeomorph_target0_mem_source
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hmap : e target0 = target0 := by
    change sixNodeSignedEndpointMovingNormalCoordinateMap
      lam base gamma beta pivot
        (sixNodeSignedEndpointJointCoordinateInverse
          (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
          hdetNext henergyNext hsum hfixed hcoprime) target0 = target0
    exact sixNodeSignedEndpointMovingNormalCoordinateMap_target0
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have htarget : target0 ∈ e.target := by
    have h := e.map_source hsource
    rw [hmap] at h
    exact h
  have hevent : ∀ᶠ t in nhds target0, t ∈ e.target :=
    e.open_target.mem_nhds htarget
  filter_upwards [hevent] with t ht
  exact e.right_inv ht

/-- The second local inverse preserves the signed amplitudes on a
neighborhood of the base. -/
theorem eventually_sixNodeSignedEndpointMovingNormalCoordinateInverse_fst_eq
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
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
    ∀ᶠ t in nhds target0, (movingInv t).1 = t.1 := by
  dsimp only
  have hright :=
    eventually_sixNodeSignedEndpointMovingNormalCoordinate_right_inv
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  filter_upwards [hright] with t ht
  have hfst := congrArg Prod.fst ht
  exact hfst

/-- In the second target chart, the final two coordinates are exactly the
values of the actual current affine factor normal at the two labelled
current roots. -/
theorem eventually_sixNodeSignedEndpointMovingNormalInverse_currentFactorNormal_evals_eq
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
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
    ∀ᶠ t in nhds target0,
      (sixNodeSignedEndpointTargetCurrentFactorNormal
          lam base gamma beta pivot inv (movingInv t)).eval
            (sixNodeSignedEndpointTargetCurrentLowerRoot
              lam base gamma beta pivot inv (movingInv t)) = t.2.2 0 ∧
      (sixNodeSignedEndpointTargetCurrentFactorNormal
          lam base gamma beta pivot inv (movingInv t)).eval
            (sixNodeSignedEndpointTargetCurrentUpperRoot
              lam base gamma beta pivot inv (movingInv t)) = t.2.2 1 := by
  dsimp only
  let target0 := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
    hdetNext henergyNext hsum hfixed hcoprime
  have hinv0 : movingInv target0 = target0 :=
    sixNodeSignedEndpointMovingNormalCoordinateInverse_target0
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hinvCont : ContinuousAt movingInv target0 :=
    (contDiffAt_sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime).continuousAt
  have hinvT : Tendsto movingInv (nhds target0) (nhds target0) := by
    simpa only [hinv0] using hinvCont.tendsto
  have hnormalRaw :=
    eventually_sixNodeSignedEndpointTargetCurrentFactorNormal_eq_affine
      (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
      henergyNext hsum hfixed hcoprime
  have hnormal := hinvT.eventually hnormalRaw
  have hright :=
    eventually_sixNodeSignedEndpointMovingNormalCoordinate_right_inv
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  filter_upwards [hnormal, hright] with t hnormalT hrightT
  constructor
  · rw [hnormalT]
    have hcomponent := congrArg
      (fun q : SixNodeSignedEndpointParameterizedTarget ↦ q.2.2 0) hrightT
    simpa [sixNodeSignedEndpointMovingNormalCoordinateMap,
      sixNodeMovingAffineNormalCoordinateMap] using hcomponent
  · rw [hnormalT]
    have hcomponent := congrArg
      (fun q : SixNodeSignedEndpointParameterizedTarget ↦ q.2.2 1) hrightT
    simpa [sixNodeSignedEndpointMovingNormalCoordinateMap,
      sixNodeMovingAffineNormalCoordinateMap] using hcomponent

/-! ## Exact outer factors in moving-root normal coordinates -/

/-- After the second coordinate change, the lower-root increment
still has the exact factor `x²`, with a quotient continuous at the common
base point. -/
theorem exists_sixNodeSignedEndpointMovingNormalLowerRootIncrement_sq_factor
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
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
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
    ∃ q : SixNodeSignedEndpointParameterizedTarget → ℝ,
      ContinuousAt q target0 ∧
      ∀ᶠ t in nhds target0,
        sixNodeSignedEndpointLowerRootIncrement
            lam base gamma beta pivot
              ((inv (movingInv t)).2, (inv (movingInv t)).1) =
          t.1.1 ^ 2 * q t := by
  dsimp only
  let target0 := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
    hdetNext henergyNext hsum hfixed hcoprime
  obtain ⟨qRaw, hqRawCont, hqRaw⟩ :=
    exists_sixNodeSignedEndpointTargetLowerRootIncrement_sq_factor
      (pivot := pivot) hlam hgb hgp hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime horder
  let q : SixNodeSignedEndpointParameterizedTarget → ℝ :=
    fun t ↦ qRaw (movingInv t)
  have hinv0 : movingInv target0 = target0 :=
    sixNodeSignedEndpointMovingNormalCoordinateInverse_target0
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hinvCont : ContinuousAt movingInv target0 :=
    (contDiffAt_sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime).continuousAt
  have hqCont : ContinuousAt q target0 := by
    change ContinuousAt (fun t ↦ qRaw (movingInv t)) target0
    exact hqRawCont.comp_of_eq hinvCont hinv0
  refine ⟨q, hqCont, ?_⟩
  have hinvT : Tendsto movingInv (nhds target0) (nhds target0) := by
    simpa only [hinv0] using hinvCont.tendsto
  have hraw := hinvT.eventually hqRaw
  have hamp :=
    eventually_sixNodeSignedEndpointMovingNormalCoordinateInverse_fst_eq
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  filter_upwards [hraw, hamp] with t ht hampT
  rw [hampT] at ht
  simpa only [q] using ht

/-- Upper-root counterpart of the preceding exact moving-chart factor. -/
theorem exists_sixNodeSignedEndpointMovingNormalUpperRootIncrement_sq_factor
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hbp : beta ≠ pivot)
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
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
    ∃ q : SixNodeSignedEndpointParameterizedTarget → ℝ,
      ContinuousAt q target0 ∧
      ∀ᶠ t in nhds target0,
        sixNodeSignedEndpointUpperRootIncrement
            lam base gamma beta pivot
              ((inv (movingInv t)).2, (inv (movingInv t)).1) =
          t.1.2 ^ 2 * q t := by
  dsimp only
  let target0 := sixNodeSignedEndpointJointCoordinateMap
    lam base gamma beta pivot 0
  let inv := sixNodeSignedEndpointJointCoordinateInverse
    (pivot := pivot) hlam hgb hbaseGamma hbaseBeta hdet henergy hdetNext
    henergyNext hsum hfixed hcoprime
  let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
    (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
    hdetNext henergyNext hsum hfixed hcoprime
  obtain ⟨qRaw, hqRawCont, hqRaw⟩ :=
    exists_sixNodeSignedEndpointTargetUpperRootIncrement_sq_factor
      (pivot := pivot) hlam hgb hbp hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime horder
  let q : SixNodeSignedEndpointParameterizedTarget → ℝ :=
    fun t ↦ qRaw (movingInv t)
  have hinv0 : movingInv target0 = target0 :=
    sixNodeSignedEndpointMovingNormalCoordinateInverse_target0
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  have hinvCont : ContinuousAt movingInv target0 :=
    (contDiffAt_sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime).continuousAt
  have hqCont : ContinuousAt q target0 := by
    change ContinuousAt (fun t ↦ qRaw (movingInv t)) target0
    exact hqRawCont.comp_of_eq hinvCont hinv0
  refine ⟨q, hqCont, ?_⟩
  have hinvT : Tendsto movingInv (nhds target0) (nhds target0) := by
    simpa only [hinv0] using hinvCont.tendsto
  have hraw := hinvT.eventually hqRaw
  have hamp :=
    eventually_sixNodeSignedEndpointMovingNormalCoordinateInverse_fst_eq
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
  filter_upwards [hraw, hamp] with t ht hampT
  rw [hampT] at ht
  simpa only [q] using ht

/-- The two moving-normal outer quotients can be chosen
simultaneously. Pairing them here avoids making collision
promotion choose unrelated neighborhood germs twice. -/
theorem exists_sixNodeSignedEndpointMovingNormalRootIncrement_sq_factors
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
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
    let movingInv := sixNodeSignedEndpointMovingNormalCoordinateInverse
      (pivot := pivot) hlam hgb horder hbaseGamma hbaseBeta hdet henergy
      hdetNext henergyNext hsum hfixed hcoprime
    ∃ qRho qSigma : SixNodeSignedEndpointParameterizedTarget → ℝ,
      ContinuousAt qRho target0 ∧ ContinuousAt qSigma target0 ∧
      (∀ᶠ t in nhds target0,
        sixNodeSignedEndpointLowerRootIncrement
            lam base gamma beta pivot
              ((inv (movingInv t)).2, (inv (movingInv t)).1) =
          t.1.1 ^ 2 * qRho t) ∧
      ∀ᶠ t in nhds target0,
        sixNodeSignedEndpointUpperRootIncrement
            lam base gamma beta pivot
              ((inv (movingInv t)).2, (inv (movingInv t)).1) =
          t.1.2 ^ 2 * qSigma t := by
  dsimp only
  obtain ⟨qRho, hqRho, hRho⟩ :=
    exists_sixNodeSignedEndpointMovingNormalLowerRootIncrement_sq_factor
      (pivot := pivot) hlam hgb hgp horder hbaseGamma hbaseBeta hdet
      henergy hdetNext henergyNext hsum hfixed hcoprime
  obtain ⟨qSigma, hqSigma, hSigma⟩ :=
    exists_sixNodeSignedEndpointMovingNormalUpperRootIncrement_sq_factor
      (pivot := pivot) hlam hgb hbp horder hbaseGamma hbaseBeta hdet
      henergy hdetNext henergyNext hsum hfixed hcoprime
  exact ⟨qRho, qSigma, hqRho, hqSigma, hRho, hSigma⟩

end

end ProofProject
