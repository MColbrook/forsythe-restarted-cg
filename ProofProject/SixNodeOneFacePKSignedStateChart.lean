module

public import ProofProject.SixNodeOneFacePKStateChart

@[expose] public section


/-!
# A signed `(P,K,x)` state chart at a one-face fixed sheet

The retained one-face tangent is four-dimensional.  The three lower
coefficients of the incoming cubic and the linear coefficient of the
recovered quadratic give collision-safe coordinates on that tangent.  The
signed missing amplitude is the fifth coordinate.  Although the missing
weight is quadratic in the amplitude, retaining the amplitude itself makes
the complete signed chart regular at the zero section.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 4000000

/-- The four retained `(P,K)` coordinates followed by the signed amplitude. -/
abbrev SixNodeOneFacePKSignedCoordinateSpace :=
  SixNodeOneFacePKCoordinateSpace × ℝ

/-- Centered `(P,K)` data and the signed amplitude in the one-face
weight chart. -/
def sixNodeOneFacePKSignedCoordinateMap
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) :
    SixNodeOneFacePKSignedCoordinateSpace :=
  ((((fun j : Fin 3 ↦
      (sixNodeCanonicalCubic lam
          (sixNodeOneFaceWeight base alpha pivot p)).coeff (j : ℕ) -
        (sixNodeCanonicalCubic lam base).coeff (j : ℕ))),
    (sixNodeExplicitRecoveredQuadratic lam
        (sixNodeOneFaceWeight base alpha pivot p)).coeff 1 -
      (sixNodeExplicitRecoveredQuadratic lam base).coeff 1), p.2)

@[simp]
theorem sixNodeOneFacePKSignedCoordinateMap_zero
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6) :
    sixNodeOneFacePKSignedCoordinateMap lam base alpha pivot
      (sixNodeOneFaceWeightChartOrigin alpha) = 0 := by
  rw [sixNodeOneFacePKSignedCoordinateMap,
    sixNodeOneFaceWeight_origin]
  ext <;> simp [sixNodeOneFaceWeightChartOrigin]

/-- The block-diagonal first jet: the retained `(P,K)` equivalence and the
identity on the signed amplitude. -/
noncomputable def sixNodeOneFacePKSignedCoordinateLinearEquiv
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    SixNodeOneFaceWeightChartSpace alpha ≃L[ℝ]
      SixNodeOneFacePKSignedCoordinateSpace :=
  (sixNodeOneFacePKCoordinateLinearEquiv_of_fixedSheet
    hlam hap hbaseAlpha hsum hdet henergy hfixed).prodCongr
      (ContinuousLinearEquiv.refl ℝ ℝ)

/-- Exact first jet of the centered signed `(P,K,x)` coordinate map. -/
theorem hasFDerivAt_sixNodeOneFacePKSignedCoordinateMap
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    HasFDerivAt
      (sixNodeOneFacePKSignedCoordinateMap lam base alpha pivot)
      (sixNodeOneFacePKSignedCoordinateLinearEquiv
        hlam hap hbaseAlpha hsum hdet henergy hfixed :
          SixNodeOneFaceWeightChartSpace alpha →L[ℝ]
            SixNodeOneFacePKSignedCoordinateSpace)
      (sixNodeOneFaceWeightChartOrigin alpha) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W := sixNodeOneFaceWeight base alpha pivot
  have hW := hasFDerivAt_sixNodeOneFaceWeight_origin base alpha pivot
  have hP : HasFDerivAt
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
        (fun j : Fin 3 ↦
          (sixNodeCanonicalCubic lam (W p)).coeff (j : ℕ) -
            (sixNodeCanonicalCubic lam base).coeff (j : ℕ)))
      (ContinuousLinearMap.pi fun (j : Fin 3) ↦
        (fderiv ℝ
          (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) base).comp
            (sixNodeOneFaceWeightFDeriv alpha)) origin := by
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
        (W origin) := by
      simpa [W, origin] using hout
    exact (houtAt.comp origin hW).sub_const
      ((sixNodeCanonicalCubic lam base).coeff (j : ℕ))
  have hK : HasFDerivAt
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
        (sixNodeExplicitRecoveredQuadratic lam (W p)).coeff 1 -
          (sixNodeExplicitRecoveredQuadratic lam base).coeff 1)
      ((fderiv ℝ
        (fun w ↦ (sixNodeExplicitRecoveredQuadratic lam w).coeff 1) base).comp
          (sixNodeOneFaceWeightFDeriv alpha)) origin := by
    have hout : HasFDerivAt
        (fun w ↦ (sixNodeExplicitRecoveredQuadratic lam w).coeff 1)
        (fderiv ℝ
          (fun w ↦ (sixNodeExplicitRecoveredQuadratic lam w).coeff 1) base)
        base :=
      (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
        hlam hdet henergy 1).differentiableAt (by simp) |>.hasFDerivAt
    have houtAt : HasFDerivAt
        (fun w ↦ (sixNodeExplicitRecoveredQuadratic lam w).coeff 1)
        (fderiv ℝ
          (fun w ↦ (sixNodeExplicitRecoveredQuadratic lam w).coeff 1) base)
        (W origin) := by
      simpa [W, origin] using hout
    exact (houtAt.comp origin hW).sub_const
      ((sixNodeExplicitRecoveredQuadratic lam base).coeff 1)
  have hx : HasFDerivAt
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2)
      (ContinuousLinearMap.snd ℝ
        (sixNodeOneFaceRetainedTangent alpha) ℝ) origin :=
    (ContinuousLinearMap.snd ℝ
      (sixNodeOneFaceRetainedTangent alpha) ℝ).hasFDerivAt
  have hpair := (hP.prodMk hK).prodMk hx
  have hlinear :
      (sixNodeOneFacePKSignedCoordinateLinearEquiv
        hlam hap hbaseAlpha hsum hdet henergy hfixed :
          SixNodeOneFaceWeightChartSpace alpha →L[ℝ]
            SixNodeOneFacePKSignedCoordinateSpace) =
        ((ContinuousLinearMap.pi fun (j : Fin 3) ↦
          (fderiv ℝ
            (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) base).comp
              (sixNodeOneFaceWeightFDeriv alpha)).prod
          ((fderiv ℝ
            (fun w ↦ (sixNodeExplicitRecoveredQuadratic lam w).coeff 1) base).comp
              (sixNodeOneFaceWeightFDeriv alpha))).prod
            (ContinuousLinearMap.snd ℝ
              (sixNodeOneFaceRetainedTangent alpha) ℝ) := by
    apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · apply Prod.ext
      · funext j
        rfl
      · rfl
    · rfl
  rw [hlinear]
  change HasFDerivAt
    (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
      (((fun j : Fin 3 ↦
          (sixNodeCanonicalCubic lam
              (sixNodeOneFaceWeight base alpha pivot p)).coeff (j : ℕ) -
            (sixNodeCanonicalCubic lam base).coeff (j : ℕ)),
        (sixNodeExplicitRecoveredQuadratic lam
            (sixNodeOneFaceWeight base alpha pivot p)).coeff 1 -
          (sixNodeExplicitRecoveredQuadratic lam base).coeff 1), p.2)) _ origin
  exact hpair

/-- The centered signed `(P,K,x)` map is smooth at the zero section. -/
theorem contDiffAt_sixNodeOneFacePKSignedCoordinateMap
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0) :
    ContDiffAt ℝ ⊤
      (sixNodeOneFacePKSignedCoordinateMap lam base alpha pivot)
      (sixNodeOneFaceWeightChartOrigin alpha) := by
  let origin := sixNodeOneFaceWeightChartOrigin alpha
  let W := sixNodeOneFaceWeight base alpha pivot
  have hW : ContDiffAt ℝ ⊤ W origin :=
    (contDiff_sixNodeOneFaceWeight base alpha pivot).contDiffAt
  have hP : ContDiffAt ℝ ⊤
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
        (fun j : Fin 3 ↦
          (sixNodeCanonicalCubic lam (W p)).coeff (j : ℕ) -
            (sixNodeCanonicalCubic lam base).coeff (j : ℕ))) origin := by
    rw [contDiffAt_pi]
    intro j
    have hout : ContDiffAt ℝ ⊤
        (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ))
        (W origin) := by
      simpa [W, origin] using
        (contDiffAt_sixNodeCanonicalCubic_coeff hdet j)
    exact (hout.comp origin hW).sub contDiffAt_const
  have hK : ContDiffAt ℝ ⊤
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦
        (sixNodeExplicitRecoveredQuadratic lam (W p)).coeff 1 -
          (sixNodeExplicitRecoveredQuadratic lam base).coeff 1) origin := by
    have hout : ContDiffAt ℝ ⊤
        (fun w ↦ (sixNodeExplicitRecoveredQuadratic lam w).coeff 1)
        (W origin) := by
      simpa [W, origin] using
        (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
          hlam hdet henergy 1)
    exact (hout.comp origin hW).sub contDiffAt_const
  have hx : ContDiffAt ℝ ⊤
      (fun p : SixNodeOneFaceWeightChartSpace alpha ↦ p.2) origin := by
    fun_prop
  exact (hP.prodMk hK).prodMk hx

/-- A total-function local inverse for the signed `(P,K,x)` chart. -/
noncomputable def sixNodeOneFacePKSignedCoordinateInverse
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    SixNodeOneFacePKSignedCoordinateSpace →
      SixNodeOneFaceWeightChartSpace alpha :=
  (contDiffAt_sixNodeOneFacePKSignedCoordinateMap hlam hdet henergy).localInverse
    (hasFDerivAt_sixNodeOneFacePKSignedCoordinateMap
      hlam hap hbaseAlpha hsum hdet henergy hfixed)
    (by simp)

@[simp]
theorem sixNodeOneFacePKSignedCoordinateInverse_zero
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    sixNodeOneFacePKSignedCoordinateInverse
      hlam hap hbaseAlpha hsum hdet henergy hfixed 0 =
        sixNodeOneFaceWeightChartOrigin alpha := by
  have h :=
    (contDiffAt_sixNodeOneFacePKSignedCoordinateMap hlam hdet henergy).localInverse_apply_image
      (hasFDerivAt_sixNodeOneFacePKSignedCoordinateMap
        hlam hap hbaseAlpha hsum hdet henergy hfixed) (by simp)
  simpa only [sixNodeOneFacePKSignedCoordinateInverse,
    sixNodeOneFacePKSignedCoordinateMap_zero] using h

/-- The chosen signed chart inverse retains twelve derivatives. -/
theorem contDiffAt_sixNodeOneFacePKSignedCoordinateInverse_twelve
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ 12
      (sixNodeOneFacePKSignedCoordinateInverse
        hlam hap hbaseAlpha hsum hdet henergy hfixed) 0 := by
  have h :=
    (contDiffAt_sixNodeOneFacePKSignedCoordinateMap hlam hdet henergy).to_localInverse
      (hasFDerivAt_sixNodeOneFacePKSignedCoordinateMap
        hlam hap hbaseAlpha hsum hdet henergy hfixed) (by simp)
  have h12 := h.of_le (by norm_num : (12 : WithTop ℕ∞) ≤ ⊤)
  simpa only [sixNodeOneFacePKSignedCoordinateInverse,
    sixNodeOneFacePKSignedCoordinateMap_zero] using h12

/-- Reading signed `(P,K,x)` coordinates after the chosen inverse recovers
the prescribed state near the coefficient origin. -/
theorem eventually_sixNodeOneFacePKSignedCoordinateMap_inverse
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    ∀ᶠ p : SixNodeOneFacePKSignedCoordinateSpace in nhds 0,
      sixNodeOneFacePKSignedCoordinateMap lam base alpha pivot
        (sixNodeOneFacePKSignedCoordinateInverse
          hlam hap hbaseAlpha hsum hdet henergy hfixed p) = p := by
  have hstrict :=
    (contDiffAt_sixNodeOneFacePKSignedCoordinateMap hlam hdet henergy).hasStrictFDerivAt'
      (hasFDerivAt_sixNodeOneFacePKSignedCoordinateMap
        hlam hap hbaseAlpha hsum hdet henergy hfixed) (by simp)
  have h := hstrict.eventually_right_inverse
  rw [sixNodeOneFacePKSignedCoordinateMap_zero] at h
  simpa only [sixNodeOneFacePKSignedCoordinateInverse,
    ContDiffAt.localInverse] using h

/-- The chosen signed inverse followed by the centered `(P,K,x)` map is the
identity near the one-face chart origin. -/
theorem eventually_sixNodeOneFacePKSignedCoordinateInverse_map
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    ∀ᶠ p : SixNodeOneFaceWeightChartSpace alpha in
        nhds (sixNodeOneFaceWeightChartOrigin alpha),
      sixNodeOneFacePKSignedCoordinateInverse
          hlam hap hbaseAlpha hsum hdet henergy hfixed
            (sixNodeOneFacePKSignedCoordinateMap
              lam base alpha pivot p) = p := by
  have hstrict :=
    (contDiffAt_sixNodeOneFacePKSignedCoordinateMap
      hlam hdet henergy).hasStrictFDerivAt'
      (hasFDerivAt_sixNodeOneFacePKSignedCoordinateMap
        hlam hap hbaseAlpha hsum hdet henergy hfixed) (by simp)
  simpa only [sixNodeOneFacePKSignedCoordinateInverse,
    ContDiffAt.localInverse] using hstrict.eventually_left_inverse

/-- Exact first jet of the chosen signed chart inverse. -/
theorem hasFDerivAt_sixNodeOneFacePKSignedCoordinateInverse
    {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6}
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    HasFDerivAt
      (sixNodeOneFacePKSignedCoordinateInverse
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      ((sixNodeOneFacePKSignedCoordinateLinearEquiv
        hlam hap hbaseAlpha hsum hdet henergy hfixed).symm :
          SixNodeOneFacePKSignedCoordinateSpace →L[ℝ]
            SixNodeOneFaceWeightChartSpace alpha) 0 := by
  have hstrict :=
    (contDiffAt_sixNodeOneFacePKSignedCoordinateMap hlam hdet henergy).hasStrictFDerivAt'
      (hasFDerivAt_sixNodeOneFacePKSignedCoordinateMap
        hlam hap hbaseAlpha hsum hdet henergy hfixed) (by simp)
  have hinv := hstrict.to_localInverse.hasFDerivAt
  change HasFDerivAt
    (hstrict.localInverse
      (sixNodeOneFacePKSignedCoordinateMap lam base alpha pivot)
      (sixNodeOneFacePKSignedCoordinateLinearEquiv
        hlam hap hbaseAlpha hsum hdet henergy hfixed)
      (sixNodeOneFaceWeightChartOrigin alpha))
    ((sixNodeOneFacePKSignedCoordinateLinearEquiv
      hlam hap hbaseAlpha hsum hdet henergy hfixed).symm :
        SixNodeOneFacePKSignedCoordinateSpace →L[ℝ]
          SixNodeOneFaceWeightChartSpace alpha) 0
  simpa only [sixNodeOneFacePKSignedCoordinateMap_zero] using hinv

end

end ProofProject
