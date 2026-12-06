module

public import ProofProject.SixNodeTwoFacePStateChart
public import ProofProject.SixNodeOneFaceMovingNormalJets

@[expose] public section


/-!
# A signed incoming-cubic state chart at a two-face fixed sheet

The retained tangent is three-dimensional and is coordinatized by the three
lower incoming-cubic coefficients. Appending the two signed missing
amplitudes gives a regular five-dimensional chart even though both omitted
weights are quadratic in those amplitudes.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 4000000

/-- The three centered cubic coefficients followed by the two signed
amplitudes. -/
abbrev SixNodeTwoFacePSignedCoordinateSpace :=
  (Fin 3 → ℝ) × (ℝ × ℝ)

/-- First derivative of the signed two-face weight reconstruction at its
zero section. -/
def sixNodeTwoFaceWeightFDeriv (gamma beta : Fin 6) :
    SixNodeSignedEndpointWeightChartSpace gamma beta →L[ℝ]
      (Fin 6 → ℝ) :=
  (sixNodeSignedEndpointRetainedTangent gamma beta).subtypeL.comp
    (ContinuousLinearMap.fst ℝ
      (sixNodeSignedEndpointRetainedTangent gamma beta) (ℝ × ℝ))

@[simp]
theorem sixNodeTwoFaceWeightFDeriv_apply
    (gamma beta : Fin 6)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) :
    sixNodeTwoFaceWeightFDeriv gamma beta p = p.1.1 :=
  rfl

/-- Exact first jet of the signed two-face reconstruction. -/
theorem hasFDerivAt_sixNodeSignedEndpointWeight_origin
    (base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    HasFDerivAt
      (sixNodeSignedEndpointWeight base gamma beta pivot)
      (sixNodeTwoFaceWeightFDeriv gamma beta)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  let Source := SixNodeSignedEndpointWeightChartSpace gamma beta
  let retainedCoord : Source →L[ℝ]
      sixNodeSignedEndpointRetainedTangent gamma beta :=
    ContinuousLinearMap.fst ℝ
      (sixNodeSignedEndpointRetainedTangent gamma beta) (ℝ × ℝ)
  let ampCoord : Source →L[ℝ] (ℝ × ℝ) :=
    ContinuousLinearMap.snd ℝ
      (sixNodeSignedEndpointRetainedTangent gamma beta) (ℝ × ℝ)
  let xCoord : Source →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp ampCoord
  let yCoord : Source →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ampCoord
  have hx : HasFDerivAt (fun p : Source ↦ p.2.1) xCoord 0 := by
    change HasFDerivAt (xCoord : Source → ℝ) xCoord 0
    exact xCoord.hasFDerivAt
  have hy : HasFDerivAt (fun p : Source ↦ p.2.2) yCoord 0 := by
    change HasFDerivAt (yCoord : Source → ℝ) yCoord 0
    exact yCoord.hasFDerivAt
  have hx2 : HasFDerivAt (fun p : Source ↦ p.2.1 ^ 2)
      (0 : Source →L[ℝ] ℝ) 0 := by
    simpa using hx.pow 2
  have hy2 : HasFDerivAt (fun p : Source ↦ p.2.2 ^ 2)
      (0 : Source →L[ℝ] ℝ) 0 := by
    simpa using hy.pow 2
  have hsumSq : HasFDerivAt
      (fun p : Source ↦ p.2.1 ^ 2 + p.2.2 ^ 2)
      (0 : Source →L[ℝ] ℝ) 0 := by
    have h := hx2.add hy2
    have hf :
        ((fun p : Source ↦ p.2.1 ^ 2) +
            (fun p : Source ↦ p.2.2 ^ 2)) =
          (fun p : Source ↦ p.2.1 ^ 2 + p.2.2 ^ 2) := by
      funext p
      rfl
    rw [hf] at h
    simpa using h
  have hsingleGamma : HasFDerivAt
      (fun p : Source ↦ Pi.single gamma (p.2.1 ^ 2))
      (0 : Source →L[ℝ] (Fin 6 → ℝ)) 0 := by
    simpa using
      (ContinuousLinearMap.single ℝ (fun _ : Fin 6 ↦ ℝ) gamma).hasFDerivAt.comp
        0 hx2
  have hsingleBeta : HasFDerivAt
      (fun p : Source ↦ Pi.single beta (p.2.2 ^ 2))
      (0 : Source →L[ℝ] (Fin 6 → ℝ)) 0 := by
    simpa using
      (ContinuousLinearMap.single ℝ (fun _ : Fin 6 ↦ ℝ) beta).hasFDerivAt.comp
        0 hy2
  have hsinglePivot : HasFDerivAt
      (fun p : Source ↦ Pi.single pivot (p.2.1 ^ 2 + p.2.2 ^ 2))
      (0 : Source →L[ℝ] (Fin 6 → ℝ)) 0 := by
    simpa using
      (ContinuousLinearMap.single ℝ (fun _ : Fin 6 ↦ ℝ) pivot).hasFDerivAt.comp
        0 hsumSq
  have hbase : HasFDerivAt (fun _ : Source ↦ base)
      (0 : Source →L[ℝ] (Fin 6 → ℝ)) 0 :=
    hasFDerivAt_const (E := Source) base 0
  have hv : HasFDerivAt
      (fun p : Source ↦ (p.1 : Fin 6 → ℝ))
      (sixNodeTwoFaceWeightFDeriv gamma beta) 0 := by
    exact (sixNodeSignedEndpointRetainedTangent gamma beta).subtypeL.hasFDerivAt.comp
      0 retainedCoord.hasFDerivAt
  change HasFDerivAt
    (fun p : Source ↦ base + (p.1 : Fin 6 → ℝ) +
      Pi.single gamma (p.2.1 ^ 2) + Pi.single beta (p.2.2 ^ 2) -
        Pi.single pivot (p.2.1 ^ 2 + p.2.2 ^ 2))
    (sixNodeTwoFaceWeightFDeriv gamma beta) 0
  simpa [sixNodeSignedEndpointWeightChartOrigin] using
    (((hbase.add hv).add hsingleGamma).add hsingleBeta).sub hsinglePivot

/-- Centered incoming-cubic data and the signed amplitudes. -/
def sixNodeTwoFacePSignedCoordinateMap
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) :
    SixNodeTwoFacePSignedCoordinateSpace :=
  ((fun j : Fin 3 ↦
      (sixNodeCanonicalCubic lam
          (sixNodeSignedEndpointWeight base gamma beta pivot p)).coeff
            (j : ℕ) -
        (sixNodeCanonicalCubic lam base).coeff (j : ℕ)), p.2)

@[simp]
theorem sixNodeTwoFacePSignedCoordinateMap_zero
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6) :
    sixNodeTwoFacePSignedCoordinateMap lam base gamma beta pivot
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) = 0 := by
  rw [sixNodeTwoFacePSignedCoordinateMap,
    sixNodeSignedEndpointWeight_origin]
  ext <;> simp [sixNodeSignedEndpointWeightChartOrigin]

/-- The block-diagonal first jet: the retained incoming-cubic equivalence
and the identity on the signed amplitudes. -/
noncomputable def sixNodeTwoFacePSignedCoordinateLinearEquiv
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    SixNodeSignedEndpointWeightChartSpace gamma beta ≃L[ℝ]
      SixNodeTwoFacePSignedCoordinateSpace :=
  (sixNodeTwoFacePCoordinateLinearEquiv_of_fixedSheet
    hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed).prodCongr
      (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))

/-- Exact first jet of the centered signed incoming-cubic coordinate map. -/
theorem hasFDerivAt_sixNodeTwoFacePSignedCoordinateMap
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    HasFDerivAt
      (sixNodeTwoFacePSignedCoordinateMap lam base gamma beta pivot)
      (sixNodeTwoFacePSignedCoordinateLinearEquiv
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed :
          SixNodeSignedEndpointWeightChartSpace gamma beta →L[ℝ]
            SixNodeTwoFacePSignedCoordinateSpace)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let W := sixNodeSignedEndpointWeight base gamma beta pivot
  have hW := hasFDerivAt_sixNodeSignedEndpointWeight_origin
    base gamma beta pivot
  have hP : HasFDerivAt
      (fun p : SixNodeSignedEndpointWeightChartSpace gamma beta ↦
        (fun j : Fin 3 ↦
          (sixNodeCanonicalCubic lam (W p)).coeff (j : ℕ) -
            (sixNodeCanonicalCubic lam base).coeff (j : ℕ)))
      (ContinuousLinearMap.pi fun (j : Fin 3) ↦
        (fderiv ℝ
          (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) base).comp
            (sixNodeTwoFaceWeightFDeriv gamma beta)) origin := by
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
  have hamp : HasFDerivAt
      (fun p : SixNodeSignedEndpointWeightChartSpace gamma beta ↦ p.2)
      (ContinuousLinearMap.snd ℝ
        (sixNodeSignedEndpointRetainedTangent gamma beta) (ℝ × ℝ)) origin :=
    (ContinuousLinearMap.snd ℝ
      (sixNodeSignedEndpointRetainedTangent gamma beta)
        (ℝ × ℝ)).hasFDerivAt
  have hpair := hP.prodMk hamp
  have hlinear :
      (sixNodeTwoFacePSignedCoordinateLinearEquiv
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed :
          SixNodeSignedEndpointWeightChartSpace gamma beta →L[ℝ]
            SixNodeTwoFacePSignedCoordinateSpace) =
        (ContinuousLinearMap.pi fun (j : Fin 3) ↦
          (fderiv ℝ
            (fun w ↦ (sixNodeCanonicalCubic lam w).coeff (j : ℕ)) base).comp
              (sixNodeTwoFaceWeightFDeriv gamma beta)).prod
            (ContinuousLinearMap.snd ℝ
              (sixNodeSignedEndpointRetainedTangent gamma beta)
                (ℝ × ℝ)) := by
    apply ContinuousLinearMap.ext
    intro p
    apply Prod.ext
    · funext j
      rfl
    · rfl
  rw [hlinear]
  exact hpair

/-- The centered signed incoming-cubic map is smooth at the zero section. -/
theorem contDiffAt_sixNodeTwoFacePSignedCoordinateMap
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0) :
    ContDiffAt ℝ ⊤
      (sixNodeTwoFacePSignedCoordinateMap lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let W := sixNodeSignedEndpointWeight base gamma beta pivot
  have hW : ContDiffAt ℝ ⊤ W origin :=
    (contDiff_sixNodeSignedEndpointWeight base gamma beta pivot).contDiffAt
  have hP : ContDiffAt ℝ ⊤
      (fun p : SixNodeSignedEndpointWeightChartSpace gamma beta ↦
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
  have hamp : ContDiffAt ℝ ⊤
      (fun p : SixNodeSignedEndpointWeightChartSpace gamma beta ↦ p.2)
      origin := by
    fun_prop
  exact hP.prodMk hamp

/-- A total-function local inverse for the signed incoming-cubic chart. -/
noncomputable def sixNodeTwoFacePSignedCoordinateInverse
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    SixNodeTwoFacePSignedCoordinateSpace →
      SixNodeSignedEndpointWeightChartSpace gamma beta :=
  (contDiffAt_sixNodeTwoFacePSignedCoordinateMap hdet).localInverse
    (hasFDerivAt_sixNodeTwoFacePSignedCoordinateMap
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
    (by simp)

@[simp]
theorem sixNodeTwoFacePSignedCoordinateInverse_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    sixNodeTwoFacePSignedCoordinateInverse
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed 0 =
        sixNodeSignedEndpointWeightChartOrigin gamma beta := by
  have h :=
    (contDiffAt_sixNodeTwoFacePSignedCoordinateMap hdet).localInverse_apply_image
      (hasFDerivAt_sixNodeTwoFacePSignedCoordinateMap
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
      (by simp)
  simpa only [sixNodeTwoFacePSignedCoordinateInverse,
    sixNodeTwoFacePSignedCoordinateMap_zero] using h

theorem contDiffAt_sixNodeTwoFacePSignedCoordinateInverse_twelve
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ 12
      (sixNodeTwoFacePSignedCoordinateInverse
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed) 0 := by
  have h :=
    (contDiffAt_sixNodeTwoFacePSignedCoordinateMap hdet).to_localInverse
      (hasFDerivAt_sixNodeTwoFacePSignedCoordinateMap
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
      (by simp)
  have h12 := h.of_le (by norm_num : (12 : WithTop ℕ∞) ≤ ⊤)
  simpa only [sixNodeTwoFacePSignedCoordinateInverse,
    sixNodeTwoFacePSignedCoordinateMap_zero] using h12

/-- The local inverse is in fact smooth to every finite order.  The
finite-order theorem above is retained for compatibility with the original
four-line consumers. -/
theorem contDiffAt_sixNodeTwoFacePSignedCoordinateInverse_top
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    ContDiffAt ℝ ⊤
      (sixNodeTwoFacePSignedCoordinateInverse
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed) 0 := by
  have h :=
    (contDiffAt_sixNodeTwoFacePSignedCoordinateMap hdet).to_localInverse
      (hasFDerivAt_sixNodeTwoFacePSignedCoordinateMap
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
      (by simp)
  simpa only [sixNodeTwoFacePSignedCoordinateInverse,
    sixNodeTwoFacePSignedCoordinateMap_zero] using h

theorem eventually_sixNodeTwoFacePSignedCoordinateMap_inverse
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    ∀ᶠ p : SixNodeTwoFacePSignedCoordinateSpace in nhds 0,
      sixNodeTwoFacePSignedCoordinateMap lam base gamma beta pivot
        (sixNodeTwoFacePSignedCoordinateInverse
          hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed p) =
        p := by
  have hstrict :=
    (contDiffAt_sixNodeTwoFacePSignedCoordinateMap hdet).hasStrictFDerivAt'
      (hasFDerivAt_sixNodeTwoFacePSignedCoordinateMap
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
      (by simp)
  have h := hstrict.eventually_right_inverse
  rw [sixNodeTwoFacePSignedCoordinateMap_zero] at h
  simpa only [sixNodeTwoFacePSignedCoordinateInverse,
    ContDiffAt.localInverse] using h

theorem eventually_sixNodeTwoFacePSignedCoordinateInverse_map
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    ∀ᶠ p : SixNodeSignedEndpointWeightChartSpace gamma beta in
        nhds (sixNodeSignedEndpointWeightChartOrigin gamma beta),
      sixNodeTwoFacePSignedCoordinateInverse
          hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed
            (sixNodeTwoFacePSignedCoordinateMap
              lam base gamma beta pivot p) = p := by
  have hstrict :=
    (contDiffAt_sixNodeTwoFacePSignedCoordinateMap hdet).hasStrictFDerivAt'
      (hasFDerivAt_sixNodeTwoFacePSignedCoordinateMap
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
      (by simp)
  simpa only [sixNodeTwoFacePSignedCoordinateInverse,
    ContDiffAt.localInverse] using hstrict.eventually_left_inverse

theorem hasFDerivAt_sixNodeTwoFacePSignedCoordinateInverse
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam) (hgb : gamma ≠ beta)
    (hgp : gamma ≠ pivot) (hbp : beta ≠ pivot)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          C (threeStepWeightEnergy lam base)) :
    HasFDerivAt
      (sixNodeTwoFacePSignedCoordinateInverse
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
      ((sixNodeTwoFacePSignedCoordinateLinearEquiv
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed).symm :
          SixNodeTwoFacePSignedCoordinateSpace →L[ℝ]
            SixNodeSignedEndpointWeightChartSpace gamma beta) 0 := by
  have hstrict :=
    (contDiffAt_sixNodeTwoFacePSignedCoordinateMap hdet).hasStrictFDerivAt'
      (hasFDerivAt_sixNodeTwoFacePSignedCoordinateMap
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
      (by simp)
  have hinv := hstrict.to_localInverse.hasFDerivAt
  change HasFDerivAt
    (hstrict.localInverse
      (sixNodeTwoFacePSignedCoordinateMap lam base gamma beta pivot)
      (sixNodeTwoFacePSignedCoordinateLinearEquiv
        hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta))
    ((sixNodeTwoFacePSignedCoordinateLinearEquiv
      hlam hgb hgp hbp hbaseGamma hbaseBeta hsum hdet henergy hfixed).symm :
        SixNodeTwoFacePSignedCoordinateSpace →L[ℝ]
          SixNodeSignedEndpointWeightChartSpace gamma beta) 0
  simpa only [sixNodeTwoFacePSignedCoordinateMap_zero] using hinv

end

end ProofProject
