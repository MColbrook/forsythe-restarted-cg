module

public import ProofProject.SixNodeFiveNodeFixedEndpointConormal

@[expose] public section


/-!
# Moving-return incidence on a six-to-five support face

This module composes the fixed-endpoint polynomial identity of six-node normal form with
the actual finite-external returned-core chart. The deleted support
coordinate remains identically zero, so its returned-core first variation
is a tangent to the adjacent five-node face.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Continuous-linear restriction to the face opposite `alpha`. -/
def sixNodeFaceRestrictionCLM (alpha : Fin 6) :
    (Fin 6 → ℝ) →L[ℝ] (Fin 5 → ℝ) :=
  ContinuousLinearMap.pi fun i ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ)
      (alpha.succAbove i)

@[simp] theorem sixNodeFaceRestrictionCLM_apply
    (alpha : Fin 6) (w : Fin 6 → ℝ) :
    sixNodeFaceRestrictionCLM alpha w = sixNodeFaceRestriction alpha w :=
  rfl

/-- On the algebraically regular locus, the derivative of evaluation of the
explicit affine factor normal is represented by its coefficientwise affine
directional-variation polynomial. -/
theorem fderiv_sixNodeExplicitFactorNormal_eval_apply_eq_variation
    {lam w z : Fin 6 → ℝ} {t : ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0) :
    (fderiv ℝ (fun v : Fin 6 → ℝ ↦
      (sixNodeExplicitFactorNormal lam v).eval t) w) z =
      (sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w z).eval t := by
  let U : (Fin 6 → ℝ) → Polynomial ℝ :=
    sixNodeExplicitFactorNormal lam
  let line := sixNodeAffineWeightLine w z
  have hregular :=
    eventually_sixNodeAffineWeightLine_regular_denominators
      (z := z) hdet henergy hdetNext henergyNext
  have hUaffine : ∀ᶠ s in nhds (0 : ℝ),
      (U (line s)).natDegree ≤ 1 := by
    filter_upwards [hregular] with s hs
    exact sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
      hlam hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  have hUdiff (j : Fin 2) : DifferentiableAt ℝ
      (fun v ↦ (U v).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j).differentiableAt (by simp)
  have hline := hasDerivAt_affinePolynomialFamily_eval_alongLine
    hUaffine hUdiff t
  have heval : DifferentiableAt ℝ
      (fun v : Fin 6 → ℝ ↦ (U v).eval t) w :=
    (contDiffAt_sixNodeExplicitFactorNormal_eval
      t hlam hdet henergy hdetNext).differentiableAt (by simp)
  have hchain :=
    DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
      (z := z) heval
  simpa [U, line] using hchain.unique hline

/-- The actual returned-core external first variation stays in a persistent
deleted-coordinate face. -/
theorem fderiv_sixNodeExternalReturnedCoreChart_deleted_eq_zero
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) {alpha : Fin 6}
    (hzero : w alpha = 0)
    (hregular : SixNodeExternalReturnedRegular lam eta w 0)
    (d : κ → ℝ) :
    ((fderiv ℝ (sixNodeExternalReturnedCoreChart lam eta w) 0) d) alpha = 0 := by
  let V := sixNodeExternalReturnedCoreChart lam eta w
  let ev : (Fin 6 → ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) alpha
  have hV : DifferentiableAt ℝ V 0 :=
    (contDiffAt_sixNodeExternalReturnedCoreChart lam eta w
      hregular.1 hregular.2.1).differentiableAt (by simp)
  have hcomp := fderiv_comp (𝕜 := ℝ) 0 ev.differentiableAt hV
  have hfun : ev ∘ V = fun _ : κ → ℝ ↦ 0 := by
    funext E
    change V E alpha = 0
    exact sixNodeExternalReturnedCoreChart_deleted_eq_zero eta E hzero
  have hev : fderiv ℝ ev (V 0) = ev := ev.hasFDerivAt.fderiv
  rw [hfun, fderiv_const_apply, hev] at hcomp
  have happ := congrArg (fun L : (κ → ℝ) →L[ℝ] ℝ ↦ L d) hcomp
  simpa [V, ev] using happ.symm

/-- A fixed sheet with five positive retained weights has nonzero next
energy even though the deleted sixth coordinate vanishes. -/
theorem threeStepWeightEnergy_next_ne_zero_of_face_positive_fixedSheet
    {lam w : Fin 6 → ℝ} {alpha : Fin 6}
    (hlam : Function.Injective lam)
    (hzero : w alpha = 0)
    (hfacePos : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0 := by
  let lam5 := sixNodeFaceSpectrum alpha lam
  let w5 := sixNodeFaceRestriction alpha w
  have hH5pos : 0 < threeStepWeightEnergy lam5 w5 :=
    fiveNode_threeStepWeightEnergy_pos_of_positive
      (sixNodeFaceSpectrum_injective hlam alpha) hfacePos
  have hHpos : 0 < threeStepWeightEnergy lam w := by
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzero]
    exact hH5pos
  have hPne (i : Fin 5) :
      (threeStepWeightPolynomial lam5 w5).eval (lam5 i) ≠ 0 := by
    intro hp
    have hi := sixNode_product_at_nodes_of_fixedSheet
      hfixed (alpha.succAbove i)
    have hpSix :
        (sixNodeCanonicalCubic lam w).eval
            (lam (alpha.succAbove i)) = 0 := by
      rw [← threeStepWeightPolynomial_eq_sixNodeCanonicalCubic]
      rw [threeStepWeightPolynomial_sixNode_eq_face_of_weight_eq_zero hzero]
      simpa [lam5, w5] using hp
    rw [hpSix, zero_mul] at hi
    exact hHpos.ne' hi.symm
  have hnextFacePos : ∀ i : Fin 5,
      0 < sixNodeFaceRestriction alpha (threeStepWeightMap lam w) i := by
    intro i
    change 0 < threeStepWeightMap lam w (alpha.succAbove i)
    rw [threeStepWeightMap_sixNode_face hzero]
    unfold threeStepWeightMap
    have heval : threeStepWeightEval lam5 w5 (lam5 i) ≠ 0 := by
      simpa only [threeStepWeightPolynomial_eval] using hPne i
    exact div_pos (mul_pos (hfacePos i) (sq_pos_of_ne_zero heval)) hH5pos
  have hnextZero : threeStepWeightMap lam w alpha = 0 :=
    threeStepWeightMap_sixNode_deleted hzero
  rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hnextZero]
  exact (fiveNode_threeStepWeightEnergy_pos_of_positive
    (sixNodeFaceSpectrum_injective hlam alpha) hnextFacePos).ne'

/-! ## completion lower and upper incidence -/

/-- Exact lower moving conormal incidence at a deleted upper-root node, on
the algebraically regular locus.  Unlike the positive-face wrapper below,
this version remains applicable when a second retained coordinate vanishes. -/
theorem sixNodeFiveNodeLowerMovingConormalIncidenceAt_of_face_regular
    {alpha : Fin 6} {lam w : Fin 6 → ℝ} (eta : κ → ℝ)
    {rho sigma : ℝ} (k : κ)
    (hlam : Function.Injective lam)
    (halpha : lam alpha = sigma)
    (hzero : w alpha = 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hproduct : ∀ i : Fin 5,
      (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w)).eval
            (sixNodeFaceSpectrum alpha lam i) *
        (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
          (threeStepUnnormalizedNextWeight
            (sixNodeFaceSpectrum alpha lam)
            (sixNodeFaceRestriction alpha w))).eval
              (sixNodeFaceSpectrum alpha lam i) =
        threeStepWeightEnergy lam w)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hregular : SixNodeExternalReturnedMovingRootRegular
      lam eta ((w, rho), 0)) :
    (fderiv ℝ
        (sixNodeExternalReturnedFaceConormal alpha lam eta w) 0)
          (Pi.single k 1) =
      (-(sixNodeCanonicalCubic lam
            (threeStepWeightMap lam w)).eval rho /
          threeStepWeightEnergy lam w) *
        (fderiv ℝ
          (sixNodeExternalReturnedMovingLowerNormalJoint lam eta)
            ((w, rho), 0)) (sixNodeExternalJointDirection k) := by
  have hH : threeStepWeightEnergy lam w ≠ 0 := hregular.1.2.1
  have hdet : (finiteMomentGram 3 lam w).det ≠ 0 := hregular.1.1
  have hcore := sixNodeExternalReturnedCoreChart_zero_of_faceProduct
    eta hzero hH hproduct
  have hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0 := by
    rw [← hcore]
    exact hregular.1.2.2.2.2.2.2
  let V := sixNodeExternalReturnedCoreChart lam eta w
  let d : κ → ℝ := Pi.single k 1
  let z : Fin 6 → ℝ := (fderiv ℝ V 0) d
  have hzalpha : z alpha = 0 := by
    exact fderiv_sixNodeExternalReturnedCoreChart_deleted_eq_zero
      eta hzero hregular.1.2.2 d
  have hfixedIncidence :=
    fderiv_fiveNodeCanonicalRegularNormal_face_eq_lowerFactorNormal_regularized
      (z := z) hlam halpha hzero hzalpha hdet hH hdetNext
        henergyNext hfixed hK
  have hV : DifferentiableAt ℝ V 0 :=
    (contDiffAt_sixNodeExternalReturnedCoreChart lam eta w
      hregular.1.2.2.1 hregular.1.2.2.2.1).differentiableAt (by simp)
  let R := sixNodeFaceRestrictionCLM alpha
  let A := fiveNodeCanonicalRegularNormal (sixNodeFaceSpectrum alpha lam)
  have hdetFace :
      (finiteMomentGram 3 (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w)).det ≠ 0 := by
    rw [← finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzero]
    exact hdet
  have heval : ∀ i : Fin 5,
      (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w)).eval
          (sixNodeFaceSpectrum alpha lam i) ≠ 0 := by
    intro i hp
    have hi := hproduct i
    rw [hp, zero_mul] at hi
    exact hH hi.symm
  have hA : DifferentiableAt ℝ A (R (V 0)) := by
    rw [show V 0 = w by exact hcore]
    simpa [R] using (contDiffAt_fiveNodeCanonicalRegularNormal
      hdetFace heval).differentiableAt (by simp)
  have hRV : DifferentiableAt ℝ (R ∘ V) 0 :=
    R.differentiableAt.comp 0 hV
  have hfaceChain := fderiv_comp (𝕜 := ℝ) 0 hA hRV
  have hfaceApply := congrArg (fun L : (κ → ℝ) →L[ℝ] ℝ ↦ L d) hfaceChain
  have hRderiv : fderiv ℝ (R ∘ V) 0 = R.comp (fderiv ℝ V 0) :=
    by
      have hc := fderiv_comp (𝕜 := ℝ) 0 R.differentiableAt hV
      have hRf : fderiv ℝ R (V 0) = R := R.hasFDerivAt.fderiv
      rw [hRf] at hc
      exact hc
  rw [hRderiv] at hfaceApply
  have hface :
      (fderiv ℝ
        (sixNodeExternalReturnedFaceConormal alpha lam eta w) 0) d =
        (fderiv ℝ A (sixNodeFaceRestriction alpha w))
          (sixNodeFaceRestriction alpha z) := by
    rw [show sixNodeExternalReturnedFaceConormal alpha lam eta w =
        A ∘ R ∘ V by
          funext E
          rfl]
    simpa [A, R, V, z, d, hcore] using hfaceApply
  have hfixedNormal :
      (fderiv ℝ
        (sixNodeExternalReturnedNormalJointEval lam eta)
          ((w, rho), 0)) (sixNodeExternalJointDirection k) =
        (sixNodeAffinePolynomialDirectionalVariation
          (sixNodeExplicitFactorNormal lam) w z).eval rho := by
    rw [fderiv_sixNodeExternalReturnedNormalJointEval_apply_external_eq_fixed
      eta w rho 0 hlam hregular.1 k]
    have houter :=
      fderiv_sixNodeExplicitFactorNormal_eval_apply_eq_variation
        (z := z) (t := rho) hlam hdet hH hdetNext henergyNext
    have houterDiff : DifferentiableAt ℝ
        (fun v : Fin 6 → ℝ ↦
          (sixNodeExplicitFactorNormal lam v).eval rho) w :=
      (contDiffAt_sixNodeExplicitFactorNormal_eval
        rho hlam hdet hH hdetNext).differentiableAt (by simp)
    have houterDiffV : DifferentiableAt ℝ
        (fun v : Fin 6 → ℝ ↦
          (sixNodeExplicitFactorNormal lam v).eval rho) (V 0) := by
      rw [show V 0 = w by simpa [V] using hcore]
      exact houterDiff
    have hchartChain := fderiv_comp (𝕜 := ℝ) 0 houterDiffV hV
    have happ := congrArg (fun L : (κ → ℝ) →L[ℝ] ℝ ↦ L d) hchartChain
    rw [show V 0 = w by simpa [V] using hcore] at happ
    simp only [ContinuousLinearMap.comp_apply] at happ
    rw [show (fderiv ℝ V 0) d = z by rfl, houter] at happ
    change (fderiv ℝ
      ((fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorNormal lam v).eval rho) ∘ V) 0) d = _
    exact happ
  have hfixedEndpoint :
      (fderiv ℝ
          (sixNodeExternalReturnedFaceConormal alpha lam eta w) 0)
            (Pi.single k 1) =
        (-(sixNodeCanonicalCubic lam
              (threeStepWeightMap lam w)).eval rho /
            threeStepWeightEnergy lam w) *
          (fderiv ℝ
            (sixNodeExternalReturnedNormalJointEval lam eta)
              ((w, rho), 0)) (sixNodeExternalJointDirection k) := by
    rw [hface, hfixedNormal]
    exact hfixedIncidence
  have hcoreJoint := sixNodeExternalReturnedCoreJointChart_zero_of_faceProduct
    eta rho hzero hH hproduct
  have hroot :=
    sixNodeExternalReturnedLowerRootJoint_zero_of_core_and_rootPair
      eta hcoreJoint hK hrs
  have hnormal :=
    sixNodeExplicitFactorNormal_eq_zero_of_fixedSheet_and_rootPair
      hfixed hK
  have hmove :=
    fderiv_sixNodeExternalReturnedMovingLowerNormalJoint_eq_fixed_of_base
      eta k hlam hregular hcoreJoint hroot hnormal
  rw [hmove]
  exact hfixedEndpoint

/-- Exact upper moving conormal incidence at a deleted lower-root node, on
the algebraically regular locus.  Unlike the positive-face wrapper below,
this version remains applicable when a second retained coordinate vanishes. -/
theorem sixNodeFiveNodeUpperMovingConormalIncidenceAt_of_face_regular
    {alpha : Fin 6} {lam w : Fin 6 → ℝ} (eta : κ → ℝ)
    {rho sigma : ℝ} (k : κ)
    (hlam : Function.Injective lam)
    (halpha : lam alpha = rho)
    (hzero : w alpha = 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0)
    (hproduct : ∀ i : Fin 5,
      (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w)).eval
            (sixNodeFaceSpectrum alpha lam i) *
        (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
          (threeStepUnnormalizedNextWeight
            (sixNodeFaceSpectrum alpha lam)
            (sixNodeFaceRestriction alpha w))).eval
              (sixNodeFaceSpectrum alpha lam i) =
        threeStepWeightEnergy lam w)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hregular : SixNodeExternalReturnedMovingRootRegular
      lam eta ((w, sigma), 0)) :
    (fderiv ℝ
        (sixNodeExternalReturnedFaceConormal alpha lam eta w) 0)
          (Pi.single k 1) =
      (-(sixNodeCanonicalCubic lam
            (threeStepWeightMap lam w)).eval sigma /
          threeStepWeightEnergy lam w) *
        (fderiv ℝ
          (sixNodeExternalReturnedMovingUpperNormalJoint lam eta)
            ((w, sigma), 0)) (sixNodeExternalJointDirection k) := by
  have hH : threeStepWeightEnergy lam w ≠ 0 := hregular.1.2.1
  have hdet : (finiteMomentGram 3 lam w).det ≠ 0 := hregular.1.1
  have hcore := sixNodeExternalReturnedCoreChart_zero_of_faceProduct
    eta hzero hH hproduct
  have hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0 := by
    rw [← hcore]
    exact hregular.1.2.2.2.2.2.2
  let V := sixNodeExternalReturnedCoreChart lam eta w
  let d : κ → ℝ := Pi.single k 1
  let z : Fin 6 → ℝ := (fderiv ℝ V 0) d
  have hzalpha : z alpha = 0 := by
    exact fderiv_sixNodeExternalReturnedCoreChart_deleted_eq_zero
      eta hzero hregular.1.2.2 d
  have hfixedIncidence :=
    fderiv_fiveNodeCanonicalRegularNormal_face_eq_upperFactorNormal_regularized
      (z := z) hlam halpha hzero hzalpha hdet hH hdetNext
        henergyNext hfixed hK
  have hV : DifferentiableAt ℝ V 0 :=
    (contDiffAt_sixNodeExternalReturnedCoreChart lam eta w
      hregular.1.2.2.1 hregular.1.2.2.2.1).differentiableAt (by simp)
  let R := sixNodeFaceRestrictionCLM alpha
  let A := fiveNodeCanonicalRegularNormal (sixNodeFaceSpectrum alpha lam)
  have hdetFace :
      (finiteMomentGram 3 (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w)).det ≠ 0 := by
    rw [← finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzero]
    exact hdet
  have heval : ∀ i : Fin 5,
      (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w)).eval
          (sixNodeFaceSpectrum alpha lam i) ≠ 0 := by
    intro i hp
    have hi := hproduct i
    rw [hp, zero_mul] at hi
    exact hH hi.symm
  have hA : DifferentiableAt ℝ A (R (V 0)) := by
    rw [show V 0 = w by exact hcore]
    simpa [R] using (contDiffAt_fiveNodeCanonicalRegularNormal
      hdetFace heval).differentiableAt (by simp)
  have hRV : DifferentiableAt ℝ (R ∘ V) 0 :=
    R.differentiableAt.comp 0 hV
  have hfaceChain := fderiv_comp (𝕜 := ℝ) 0 hA hRV
  have hfaceApply := congrArg (fun L : (κ → ℝ) →L[ℝ] ℝ ↦ L d) hfaceChain
  have hRderiv : fderiv ℝ (R ∘ V) 0 = R.comp (fderiv ℝ V 0) := by
    have hc := fderiv_comp (𝕜 := ℝ) 0 R.differentiableAt hV
    have hRf : fderiv ℝ R (V 0) = R := R.hasFDerivAt.fderiv
    rw [hRf] at hc
    exact hc
  rw [hRderiv] at hfaceApply
  have hface :
      (fderiv ℝ
        (sixNodeExternalReturnedFaceConormal alpha lam eta w) 0) d =
        (fderiv ℝ A (sixNodeFaceRestriction alpha w))
          (sixNodeFaceRestriction alpha z) := by
    rw [show sixNodeExternalReturnedFaceConormal alpha lam eta w =
        A ∘ R ∘ V by
          funext E
          rfl]
    simpa [A, R, V, z, d, hcore] using hfaceApply
  have hfixedNormal :
      (fderiv ℝ
        (sixNodeExternalReturnedNormalJointEval lam eta)
          ((w, sigma), 0)) (sixNodeExternalJointDirection k) =
        (sixNodeAffinePolynomialDirectionalVariation
          (sixNodeExplicitFactorNormal lam) w z).eval sigma := by
    rw [fderiv_sixNodeExternalReturnedNormalJointEval_apply_external_eq_fixed
      eta w sigma 0 hlam hregular.1 k]
    have houter :=
      fderiv_sixNodeExplicitFactorNormal_eval_apply_eq_variation
        (z := z) (t := sigma) hlam hdet hH hdetNext henergyNext
    have houterDiff : DifferentiableAt ℝ
        (fun v : Fin 6 → ℝ ↦
          (sixNodeExplicitFactorNormal lam v).eval sigma) w :=
      (contDiffAt_sixNodeExplicitFactorNormal_eval
        sigma hlam hdet hH hdetNext).differentiableAt (by simp)
    have houterDiffV : DifferentiableAt ℝ
        (fun v : Fin 6 → ℝ ↦
          (sixNodeExplicitFactorNormal lam v).eval sigma) (V 0) := by
      rw [show V 0 = w by simpa [V] using hcore]
      exact houterDiff
    have hchartChain := fderiv_comp (𝕜 := ℝ) 0 houterDiffV hV
    have happ := congrArg (fun L : (κ → ℝ) →L[ℝ] ℝ ↦ L d) hchartChain
    rw [show V 0 = w by simpa [V] using hcore] at happ
    simp only [ContinuousLinearMap.comp_apply] at happ
    rw [show (fderiv ℝ V 0) d = z by rfl, houter] at happ
    change (fderiv ℝ
      ((fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorNormal lam v).eval sigma) ∘ V) 0) d = _
    exact happ
  have hfixedEndpoint :
      (fderiv ℝ
          (sixNodeExternalReturnedFaceConormal alpha lam eta w) 0)
            (Pi.single k 1) =
        (-(sixNodeCanonicalCubic lam
              (threeStepWeightMap lam w)).eval sigma /
            threeStepWeightEnergy lam w) *
          (fderiv ℝ
            (sixNodeExternalReturnedNormalJointEval lam eta)
              ((w, sigma), 0)) (sixNodeExternalJointDirection k) := by
    rw [hface, hfixedNormal]
    exact hfixedIncidence
  have hcoreJoint := sixNodeExternalReturnedCoreJointChart_zero_of_faceProduct
    eta sigma hzero hH hproduct
  have hroot :=
    sixNodeExternalReturnedUpperRootJoint_zero_of_core_and_rootPair
      eta hcoreJoint hK hrs
  have hnormal :=
    sixNodeExplicitFactorNormal_eq_zero_of_fixedSheet_and_rootPair
      hfixed hK
  have hmove :=
    fderiv_sixNodeExternalReturnedMovingUpperNormalJoint_eq_fixed_of_base
      eta k hlam hregular hcoreJoint hroot hnormal
  rw [hmove]
  exact hfixedEndpoint

/-! ## Positive-face convenience wrappers -/

/-- The lower regular incidence specialized to a strictly positive retained
face.  Positivity supplies the only extra algebraic regularity denominator. -/
theorem sixNodeFiveNodeLowerMovingConormalIncidenceAt_of_face
    {alpha : Fin 6} {lam w : Fin 6 → ℝ} (eta : κ → ℝ)
    {rho sigma : ℝ} (k : κ)
    (hlam : Function.Injective lam)
    (halpha : lam alpha = sigma)
    (hzero : w alpha = 0)
    (hfacePos : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha w i)
    (hproduct : ∀ i : Fin 5,
      (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w)).eval
            (sixNodeFaceSpectrum alpha lam i) *
        (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
          (threeStepUnnormalizedNextWeight
            (sixNodeFaceSpectrum alpha lam)
            (sixNodeFaceRestriction alpha w))).eval
              (sixNodeFaceSpectrum alpha lam i) =
        threeStepWeightEnergy lam w)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hregular : SixNodeExternalReturnedMovingRootRegular
      lam eta ((w, rho), 0)) :
    (fderiv ℝ
        (sixNodeExternalReturnedFaceConormal alpha lam eta w) 0)
          (Pi.single k 1) =
      (-(sixNodeCanonicalCubic lam
            (threeStepWeightMap lam w)).eval rho /
          threeStepWeightEnergy lam w) *
        (fderiv ℝ
          (sixNodeExternalReturnedMovingLowerNormalJoint lam eta)
            ((w, rho), 0)) (sixNodeExternalJointDirection k) := by
  have henergyNext :=
    threeStepWeightEnergy_next_ne_zero_of_face_positive_fixedSheet
      hlam hzero hfacePos hfixed
  exact sixNodeFiveNodeLowerMovingConormalIncidenceAt_of_face_regular
    eta k hlam halpha hzero henergyNext hproduct hfixed hK hrs hregular

/-- The upper regular incidence specialized to a strictly positive retained
face.  Positivity supplies the only extra algebraic regularity denominator. -/
theorem sixNodeFiveNodeUpperMovingConormalIncidenceAt_of_face
    {alpha : Fin 6} {lam w : Fin 6 → ℝ} (eta : κ → ℝ)
    {rho sigma : ℝ} (k : κ)
    (hlam : Function.Injective lam)
    (halpha : lam alpha = rho)
    (hzero : w alpha = 0)
    (hfacePos : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha w i)
    (hproduct : ∀ i : Fin 5,
      (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w)).eval
            (sixNodeFaceSpectrum alpha lam i) *
        (threeStepWeightPolynomial (sixNodeFaceSpectrum alpha lam)
          (threeStepUnnormalizedNextWeight
            (sixNodeFaceSpectrum alpha lam)
            (sixNodeFaceRestriction alpha w))).eval
              (sixNodeFaceSpectrum alpha lam i) =
        threeStepWeightEnergy lam w)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hK : sixNodeExplicitRecoveredQuadratic lam w =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma)
    (hregular : SixNodeExternalReturnedMovingRootRegular
      lam eta ((w, sigma), 0)) :
    (fderiv ℝ
        (sixNodeExternalReturnedFaceConormal alpha lam eta w) 0)
          (Pi.single k 1) =
      (-(sixNodeCanonicalCubic lam
            (threeStepWeightMap lam w)).eval sigma /
          threeStepWeightEnergy lam w) *
        (fderiv ℝ
          (sixNodeExternalReturnedMovingUpperNormalJoint lam eta)
            ((w, sigma), 0)) (sixNodeExternalJointDirection k) := by
  have henergyNext :=
    threeStepWeightEnergy_next_ne_zero_of_face_positive_fixedSheet
      hlam hzero hfacePos hfixed
  exact sixNodeFiveNodeUpperMovingConormalIncidenceAt_of_face_regular
    eta k hlam halpha hzero henergyNext hproduct hfixed hK hrs hregular

end

end ProofProject
