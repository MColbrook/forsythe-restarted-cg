module

public import ProofProject.SixNodeSignedEndpointParameterizedChart
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnRankOneConormal

@[expose] public section


/-!
# A collision-safe cubic state chart at the signed two-face

The clean `(H,K,U)` chart loses rank when the two canonical cubics share a
quadratic factor. The incoming cubic itself does not: on the retained
three-dimensional tangent its lower three coefficients have injective
differential, without a coprimality hypothesis. This module gives that
fact as an local coordinate system and adjoins the two signed
endpoint amplitudes unchanged.

This is the actual five-dimensional state chart used before applying the
tied-Morse normal-crossing change of variables.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 3000000

/-- The three lower coefficients of the incoming canonical cubic, centered
at the two-face base point. -/
def sixNodeBoundaryRetainedCubicCoefficientMap
    (lam base : Fin 6 → ℝ) (gamma beta : Fin 6)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) : Fin 3 → ℝ :=
  fun j ↦
    (sixNodeCanonicalCubic lam
        (sixNodeBoundaryRetainedWeight base v)).coeff (j : ℕ) -
      (sixNodeCanonicalCubic lam base).coeff (j : ℕ)

@[simp]
theorem sixNodeBoundaryRetainedCubicCoefficientMap_zero
    (lam base : Fin 6 → ℝ) (gamma beta : Fin 6) :
    sixNodeBoundaryRetainedCubicCoefficientMap
        lam base gamma beta 0 = 0 := by
  funext j
  simp [sixNodeBoundaryRetainedCubicCoefficientMap]

/-- The displayed differential of the retained cubic-coefficient map. -/
noncomputable def sixNodeBoundaryRetainedCubicCoefficientFDeriv
    (lam base : Fin 6 → ℝ) (gamma beta : Fin 6) :
    sixNodeSignedEndpointRetainedTangent gamma beta →L[ℝ] (Fin 3 → ℝ) :=
  ContinuousLinearMap.pi fun j ↦
    (fderiv ℝ
      (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) base).comp
        (sixNodeSignedEndpointRetainedTangent gamma beta).subtypeL

@[simp]
theorem sixNodeBoundaryRetainedCubicCoefficientFDeriv_apply
    (lam base : Fin 6 → ℝ) (gamma beta : Fin 6)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta)
    (j : Fin 3) :
    sixNodeBoundaryRetainedCubicCoefficientFDeriv
        lam base gamma beta v j =
      (fderiv ℝ
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) base) v.1 :=
  rfl

/-- Exact first jet of the retained cubic-coefficient coordinate. -/
theorem hasFDerivAt_sixNodeBoundaryRetainedCubicCoefficientMap
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0) :
    HasFDerivAt
      (sixNodeBoundaryRetainedCubicCoefficientMap
        lam base gamma beta)
      (sixNodeBoundaryRetainedCubicCoefficientFDeriv
        lam base gamma beta) 0 := by
  rw [hasFDerivAt_pi']
  intro j
  have hweight : HasFDerivAt
      (sixNodeBoundaryRetainedWeight base)
      (sixNodeSignedEndpointRetainedTangent gamma beta).subtypeL 0 := by
    simpa [sixNodeBoundaryRetainedWeight] using
      (hasFDerivAt_const (x :=
        (0 : sixNodeSignedEndpointRetainedTangent gamma beta)) base).add
        (sixNodeSignedEndpointRetainedTangent gamma beta).subtypeL.hasFDerivAt
  have hout : HasFDerivAt
      (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ))
      (fderiv ℝ
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) base) base :=
    (contDiffAt_sixNodeCanonicalCubic_coeff hdet j).differentiableAt
      (by simp) |>.hasFDerivAt
  have houtAt : HasFDerivAt
      (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ))
      (fderiv ℝ
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) base)
      (sixNodeBoundaryRetainedWeight
        (gamma := gamma) (beta := beta) base 0) := by
    simpa using hout
  have hcomp := houtAt.comp 0 hweight
  have hsub := hcomp.sub_const
    ((sixNodeCanonicalCubic lam base).coeff (j : ℕ))
  convert hsub using 1 <;> rfl

/-- Smoothness of the retained cubic coordinate. -/
theorem contDiffAt_sixNodeBoundaryRetainedCubicCoefficientMap
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0) :
    ContDiffAt ℝ ⊤
      (sixNodeBoundaryRetainedCubicCoefficientMap
        lam base gamma beta) 0 := by
  rw [contDiffAt_pi]
  intro j
  have hweight : ContDiffAt ℝ ⊤
      (sixNodeBoundaryRetainedWeight base)
      (0 : sixNodeSignedEndpointRetainedTangent gamma beta) := by
    have hconst : ContDiffAt ℝ ⊤
        (fun _ : sixNodeSignedEndpointRetainedTangent gamma beta ↦ base) 0 :=
      contDiffAt_const
    have hsub : ContDiffAt ℝ ⊤
        (fun v : sixNodeSignedEndpointRetainedTangent gamma beta ↦
          (v.1 : Fin 6 → ℝ)) 0 :=
      (sixNodeSignedEndpointRetainedTangent gamma beta).subtypeL.contDiff.contDiffAt
    change ContDiffAt ℝ ⊤
      (fun v : sixNodeSignedEndpointRetainedTangent gamma beta ↦
        base + (v.1 : Fin 6 → ℝ)) 0
    exact hconst.add hsub
  have hout : ContDiffAt ℝ ⊤
      (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ))
      (sixNodeBoundaryRetainedWeight base
        (0 : sixNodeSignedEndpointRetainedTangent gamma beta)) := by
    simpa using contDiffAt_sixNodeCanonicalCubic_coeff hdet j
  exact (hout.comp 0 hweight).sub contDiffAt_const

/-- The retained cubic-coordinate differential is injective without any
coprimality hypothesis. -/
theorem sixNodeBoundaryRetainedCubicCoefficientFDeriv_injective
    {lam base : Fin 6 → ℝ} {gamma beta : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    Function.Injective
      (sixNodeBoundaryRetainedCubicCoefficientFDeriv
        lam base gamma beta) := by
  let L := sixNodeBoundaryRetainedCubicCoefficientFDeriv
    lam base gamma beta
  have hbaseInjective :=
    sixNodeBoundaryRetainedCubicVariationMap_injective
      hlam hgb hbaseGamma hbaseBeta hdet henergy hsum hfixed
  have hker (v : sixNodeSignedEndpointRetainedTangent gamma beta)
      (hv : L v = 0) : v = 0 := by
    have hcoeff (j : Fin 3) :
        (fderiv ℝ
          (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) base)
            v.1 = 0 := by
      have hj := congrFun hv j
      simpa [L] using hj
    have hp : sixNodeCubicDirectionalVariation
        (sixNodeCanonicalCubic lam) base v.1 = 0 := by
      have h0 : (fderiv ℝ
          (fun w ↦ (sixNodeCanonicalCubic lam w).coeff 0) base) v.1 = 0 := by
        simpa using hcoeff (0 : Fin 3)
      have h1 : (fderiv ℝ
          (fun w ↦ (sixNodeCanonicalCubic lam w).coeff 1) base) v.1 = 0 := by
        simpa using hcoeff (1 : Fin 3)
      have h2 : (fderiv ℝ
          (fun w ↦ (sixNodeCanonicalCubic lam w).coeff 2) base) v.1 = 0 := by
        simpa using hcoeff (2 : Fin 3)
      rw [sixNodeCubicDirectionalVariation, h0, h1, h2]
      simp
    have hmapzero :
        sixNodeBoundaryRetainedCubicVariationMap
          lam base gamma beta v = 0 := by
      apply Subtype.ext
      exact hp
    exact hbaseInjective (hmapzero.trans (map_zero _).symm)
  intro v z hvz
  have hz : L (v - z) = 0 := by
    rw [map_sub, hvz, sub_self]
  exact sub_eq_zero.mp (hker (v - z) hz)

/-- The retained cubic-coordinate differential as a continuous linear
equivalence.  Equality of dimensions is supplied by the explicit retained
tangent dimension theorem. -/
noncomputable def sixNodeBoundaryRetainedCubicCoefficientLinearEquiv
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    sixNodeSignedEndpointRetainedTangent gamma beta ≃L[ℝ] (Fin 3 → ℝ) := by
  let L := sixNodeBoundaryRetainedCubicCoefficientFDeriv
    lam base gamma beta
  have hinj : Function.Injective L :=
    sixNodeBoundaryRetainedCubicCoefficientFDeriv_injective
      hlam hgb hbaseGamma hbaseBeta hdet henergy hsum hfixed
  have hdim : Module.finrank ℝ
      (sixNodeSignedEndpointRetainedTangent gamma beta) =
        Module.finrank ℝ (Fin 3 → ℝ) := by
    rw [sixNodeSignedEndpointRetainedTangent_finrank hgb hgp hbp]
    simp
  have hsurj : Function.Surjective L := by
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) hdim).mp hinj
  exact (LinearEquiv.ofBijective L.toLinearMap ⟨hinj, hsurj⟩).toContinuousLinearEquiv

theorem sixNodeBoundaryRetainedCubicCoefficientLinearEquiv_coe
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    (sixNodeBoundaryRetainedCubicCoefficientLinearEquiv
      (pivot := pivot) hlam hgb hgp hbp hbaseGamma hbaseBeta hdet
        henergy hsum hfixed :
      sixNodeSignedEndpointRetainedTangent gamma beta →L[ℝ] (Fin 3 → ℝ)) =
      sixNodeBoundaryRetainedCubicCoefficientFDeriv
        lam base gamma beta := by
  rfl

/-! ## Adjoining the two signed amplitudes -/

/-- Collision-safe five-dimensional target: two unchanged signed
amplitudes and the three incoming-cubic coefficients. -/
abbrev SixNodeQuadraticGcdCubicStateTarget :=
  (ℝ × ℝ) × (Fin 3 → ℝ)

/-- The actual signed-endpoint source mapped to the collision-safe cubic
state coordinates. -/
def sixNodeQuadraticGcdCubicStateMap
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    SixNodeSignedEndpointParameterizedSource gamma beta →
      SixNodeQuadraticGcdCubicStateTarget :=
  fun p ↦ (p.1, fun j ↦
    (sixNodeCanonicalCubic lam
      (sixNodeSignedEndpointParameterizedWeight
        base gamma beta pivot p)).coeff (j : ℕ) -
      (sixNodeCanonicalCubic lam base).coeff (j : ℕ))

@[simp]
theorem sixNodeQuadraticGcdCubicStateMap_zero
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    sixNodeQuadraticGcdCubicStateMap
        lam base gamma beta pivot 0 = 0 := by
  apply Prod.ext
  · rfl
  · funext j
    simp [sixNodeQuadraticGcdCubicStateMap]

/-- Block-diagonal differential of the collision-safe cubic state chart. -/
noncomputable def sixNodeQuadraticGcdCubicStateLinearEquiv
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    SixNodeSignedEndpointParameterizedSource gamma beta ≃L[ℝ]
      SixNodeQuadraticGcdCubicStateTarget :=
  (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ)).prodCongr
    (sixNodeBoundaryRetainedCubicCoefficientLinearEquiv
      (pivot := pivot) hlam hgb hgp hbp hbaseGamma hbaseBeta hdet
        henergy hsum hfixed)

/-- Exact invertible first jet of the full signed cubic state map. -/
theorem hasFDerivAt_sixNodeQuadraticGcdCubicStateMap
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    HasFDerivAt
      (sixNodeQuadraticGcdCubicStateMap
        lam base gamma beta pivot)
      (sixNodeQuadraticGcdCubicStateLinearEquiv
        hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hsum hfixed :
          SixNodeSignedEndpointParameterizedSource gamma beta →L[ℝ]
            SixNodeQuadraticGcdCubicStateTarget) 0 := by
  let Source := SixNodeSignedEndpointParameterizedSource gamma beta
  have hweight :=
    hasFDerivAt_sixNodeSignedEndpointParameterizedWeight_zero
      base gamma beta pivot
  have hcoeff : HasFDerivAt
      (fun p : Source ↦ fun j : Fin 3 ↦
        (sixNodeCanonicalCubic lam
          (sixNodeSignedEndpointParameterizedWeight
            base gamma beta pivot p)).coeff (j : ℕ) -
          (sixNodeCanonicalCubic lam base).coeff (j : ℕ))
      ((sixNodeBoundaryRetainedCubicCoefficientFDeriv
        lam base gamma beta).comp
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ)
            (sixNodeSignedEndpointRetainedTangent gamma beta))) 0 := by
    rw [hasFDerivAt_pi']
    intro j
    have hout : HasFDerivAt
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ))
        (fderiv ℝ
          (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) base) base :=
      (contDiffAt_sixNodeCanonicalCubic_coeff hdet j).differentiableAt
        (by simp) |>.hasFDerivAt
    have houtAt : HasFDerivAt
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ))
        (fderiv ℝ
          (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) base)
        (sixNodeSignedEndpointParameterizedWeight
          base gamma beta pivot 0) := by
      simpa using hout
    have hcomp := (houtAt.comp 0 hweight).sub_const
      ((sixNodeCanonicalCubic lam base).coeff (j : ℕ))
    have heq :
        (ContinuousLinearMap.proj j).comp
            ((sixNodeBoundaryRetainedCubicCoefficientFDeriv
              lam base gamma beta).comp
                (ContinuousLinearMap.snd ℝ (ℝ × ℝ)
                  (sixNodeSignedEndpointRetainedTangent gamma beta))) =
          (fderiv ℝ
              (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) base).comp
            (sixNodeSignedEndpointParameterizedWeightFDeriv gamma beta) := by
      apply ContinuousLinearMap.ext
      intro v
      rfl
    rw [heq]
    simpa only [Function.comp_apply] using hcomp
  have hamp : HasFDerivAt (fun p : Source ↦ p.1)
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ)
        (sixNodeSignedEndpointRetainedTangent gamma beta)) 0 :=
    (ContinuousLinearMap.fst ℝ (ℝ × ℝ)
      (sixNodeSignedEndpointRetainedTangent gamma beta)).hasFDerivAt
  have hpair := hamp.prodMk hcoeff
  have hequiv :
      (sixNodeQuadraticGcdCubicStateLinearEquiv
        hlam hgb hgp hbp hbaseGamma hbaseBeta hdet henergy hsum hfixed :
          Source →L[ℝ] SixNodeQuadraticGcdCubicStateTarget) =
        (ContinuousLinearMap.fst ℝ (ℝ × ℝ)
            (sixNodeSignedEndpointRetainedTangent gamma beta)).prod
          ((sixNodeBoundaryRetainedCubicCoefficientFDeriv
            lam base gamma beta).comp
              (ContinuousLinearMap.snd ℝ (ℝ × ℝ)
                (sixNodeSignedEndpointRetainedTangent gamma beta))) := by
    apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · rfl
    · change
        (sixNodeBoundaryRetainedCubicCoefficientLinearEquiv
            (pivot := pivot) hlam hgb hgp hbp hbaseGamma hbaseBeta hdet
              henergy hsum hfixed :
          sixNodeSignedEndpointRetainedTangent gamma beta →L[ℝ] (Fin 3 → ℝ))
            p.2 =
          sixNodeBoundaryRetainedCubicCoefficientFDeriv
            lam base gamma beta p.2
      exact congrArg (fun L :
          sixNodeSignedEndpointRetainedTangent gamma beta →L[ℝ] (Fin 3 → ℝ) ↦
            L p.2)
        (sixNodeBoundaryRetainedCubicCoefficientLinearEquiv_coe
          (pivot := pivot) hlam hgb hgp hbp hbaseGamma hbaseBeta hdet
            henergy hsum hfixed)
  rw [hequiv]
  change HasFDerivAt
    (fun p : Source ↦ (p.1, fun j : Fin 3 ↦
      (sixNodeCanonicalCubic lam
        (sixNodeSignedEndpointParameterizedWeight
          base gamma beta pivot p)).coeff (j : ℕ) -
        (sixNodeCanonicalCubic lam base).coeff (j : ℕ)))
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ)
        (sixNodeSignedEndpointRetainedTangent gamma beta)).prod
      ((sixNodeBoundaryRetainedCubicCoefficientFDeriv
        lam base gamma beta).comp
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ)
            (sixNodeSignedEndpointRetainedTangent gamma beta)))) 0
  exact hpair

/-- The five-dimensional signed cubic state map is smooth to all orders at
the collision base. -/
theorem contDiffAt_sixNodeQuadraticGcdCubicStateMap
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0) :
    ContDiffAt ℝ ⊤
      (sixNodeQuadraticGcdCubicStateMap
        lam base gamma beta pivot) 0 := by
  have hweight : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointParameterizedWeight
        base gamma beta pivot) 0 :=
    (contDiff_sixNodeSignedEndpointParameterizedWeight
      base gamma beta pivot).contDiffAt
  have hcoeff : ContDiffAt ℝ ⊤
      (fun p : SixNodeSignedEndpointParameterizedSource gamma beta ↦
        fun j : Fin 3 ↦
          (sixNodeCanonicalCubic lam
            (sixNodeSignedEndpointParameterizedWeight
              base gamma beta pivot p)).coeff (j : ℕ) -
            (sixNodeCanonicalCubic lam base).coeff (j : ℕ)) 0 := by
    rw [contDiffAt_pi]
    intro j
    have hout : ContDiffAt ℝ ⊤
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ))
        (sixNodeSignedEndpointParameterizedWeight
          base gamma beta pivot 0) := by
      simpa using contDiffAt_sixNodeCanonicalCubic_coeff hdet j
    exact (hout.comp 0 hweight).sub contDiffAt_const
  exact (by fun_prop : ContDiffAt ℝ ⊤
      (fun p : SixNodeSignedEndpointParameterizedSource gamma beta ↦ p.1) 0).prodMk
    hcoeff

end

end ProofProject
