module

public import ProofProject.FiveNodeCompletionTransverseUnforced
public import ProofProject.SixNodeExternalFiniteMassJointDerivatives
public import ProofProject.SixNodeFiveNodeFaceRecoveredQuadratic

@[expose] public section


/-!
# Same-face six-to-five transverse incidence

When a recovered root of the six-node chart lies on a zero-mass spectral
face, deleting that very root leaves the adjacent five-node chart.  The
six-node affine normal evaluated at the deleted node is then exactly the
collision-safe five-node missing-root normal.  This is the same-face
counterpart of the moment-conormal incidence used when the *other* root is
deleted.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Exact normal-value incidence on an arbitrary positive retained face.

The proof is permutation-free: both sides reduce to the top two
coefficients of the common cubic-product defect. -/
theorem sixNodeExplicitFactorNormal_face_eval_deleted_eq_continued
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {alpha : Fin 6} (hzero : w alpha = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha w i) :
    (sixNodeExplicitFactorNormal lam w).eval (lam alpha) =
      fiveNodeContinuedFactorNormalAtMissingRoot
        (sixNodeFaceSpectrum alpha lam) (lam alpha)
        (sixNodeFaceRestriction alpha w) := by
  let mu := sixNodeFaceSpectrum alpha lam
  let wf := sixNodeFaceRestriction alpha w
  let theta := fiveNodeCurrentRecoveryPivot mu wf
  let a := lam alpha
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let D := sixNodeNodalPolynomial lam
  let R := sixNodeCanonicalCubic lam w *
      sixNodeCanonicalCubic lam (threeStepWeightMap lam w) - D
  let R5 := fiveNodeVirtualCubicProductDefect mu a wf
  have hKFormula : K = (X - C theta) * (X - C a) := by
    simpa [K, mu, wf, theta, a] using
      sixNodeExplicitRecoveredQuadratic_eq_face_recoveryPivot_mul
        hlam hzero hw
  have hK : K.IsMonicOfDegree 2 := by
    rw [hKFormula]
    exact (Polynomial.isMonicOfDegree_X_sub_one _).mul
      (Polynomial.isMonicOfDegree_X_sub_one _)
  have hD : D = fiveNodeCompletedNodalPolynomial mu a := by
    rw [show D = (X - C (lam alpha)) *
        Lagrange.nodal Finset.univ mu by
      simpa [D, mu] using sixNodeNodalPolynomial_eq_face_mul alpha lam]
    rw [fiveNodeCompletedNodalPolynomial_eq_lagrange]
    simp only [a]
    ring
  have hmapZero : threeStepWeightMap lam w alpha = 0 :=
    threeStepWeightMap_sixNode_deleted hzero
  have hfaceMap : sixNodeFaceRestriction alpha
      (threeStepWeightMap lam w) = threeStepWeightMap mu wf := by
    funext i
    exact threeStepWeightMap_sixNode_face hzero i
  have hP : sixNodeCanonicalCubic lam w =
      threeStepWeightPolynomial mu wf := by
    rw [← threeStepWeightPolynomial_eq_sixNodeCanonicalCubic]
    exact threeStepWeightPolynomial_sixNode_eq_face_of_weight_eq_zero hzero
  have hQ : sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      threeStepWeightPolynomial mu (threeStepWeightMap mu wf) := by
    rw [← threeStepWeightPolynomial_eq_sixNodeCanonicalCubic]
    rw [threeStepWeightPolynomial_sixNode_eq_face_of_weight_eq_zero hmapZero]
    exact congrArg (threeStepWeightPolynomial mu) hfaceMap
  have hR : R = R5 := by
    simp only [R, R5, fiveNodeVirtualCubicProductDefect]
    rw [hP, hQ, hD]
  have hPmonic :
      (sixNodeCanonicalCubic lam w).IsMonicOfDegree 3 :=
    sixNodeCanonicalCubic_isMonicOfDegree lam w
  have hQmonic :
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam w)).IsMonicOfDegree 3 :=
    sixNodeCanonicalCubic_isMonicOfDegree lam (threeStepWeightMap lam w)
  have hDmonic : D.IsMonicOfDegree 6 := by
    simpa [D] using sixNodeNodalPolynomial_isMonicOfDegree lam
  have hRdegree : R.natDegree ≤ 5 := by
    have hPQ : (sixNodeCanonicalCubic lam w *
        sixNodeCanonicalCubic lam
          (threeStepWeightMap lam w)).IsMonicOfDegree 6 := by
      simpa using hPmonic.mul hQmonic
    have hlt : R.natDegree < 6 := by
      exact hPQ.natDegree_sub_lt (by omega) hDmonic
    omega
  have hnormal : sixNodeExplicitFactorNormal lam w =
      sixNodeMonicSexticAffineTopQuotient D (K * R) := by
    simpa [D, K, R] using
      (sixNodeExplicitFactorNormal_eq_affineFactorDefect
        (lam := lam) (w := w) hK)
  have heval := sixNodeMonicSexticAffineTopQuotient_mul_defect_eval
    (D := D) (K := K) (R := R) a hK hRdegree
  rw [hnormal, show lam alpha = a by rfl, heval]
  unfold fiveNodeContinuedFactorNormalAtMissingRoot
  dsimp only
  change R.coeff 4 + (a + K.coeff 1 - D.coeff 5) * R.coeff 5 =
    R5.coeff 4 + (-theta -
      (fiveNodeCompletedNodalPolynomial mu a).coeff 5) * R5.coeff 5
  rw [← hR, ← hD]
  have hKcoeff : K.coeff 1 = -(theta + a) := by
    rw [hKFormula]
    simp
  rw [hKcoeff]
  ring

/-! ## External-return germ and first-derivative incidence -/

/-- Near a positive retained face, the fixed-endpoint six-node returned
normal is the returned five-node continued missing-root normal.
Only positivity of the retained returned core is used, and it follows from
continuity at the positive zero-external base point. -/
theorem
    sixNodeExternalReturnedNormalChartEval_eventuallyEq_faceContinuedNormal
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (eta : κ → ℝ) {alpha : Fin 6}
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
    (hregular : FiveNodeExternalReturnedTransverseJointRegular
      (sixNodeFaceSpectrum alpha lam) eta
        (threeStepWeightEnergy lam w) (lam alpha)
        (sixNodeFaceRestriction alpha w, 0)) :
    sixNodeExternalReturnedNormalChartEval
        lam eta w (lam alpha) =ᶠ[nhds 0]
      fun E ↦ fiveNodeContinuedFactorNormalAtMissingRoot
        (sixNodeFaceSpectrum alpha lam) (lam alpha)
        (fiveNodeExternalReturnedCoreRescaled
          (sixNodeFaceSpectrum alpha lam) eta
          (sixNodeFaceRestriction alpha w)
          (threeStepWeightEnergy lam w) E) := by
  let mu := sixNodeFaceSpectrum alpha lam
  let wf := sixNodeFaceRestriction alpha w
  let H := threeStepWeightEnergy lam w
  let v : (κ → ℝ) → Fin 5 → ℝ :=
    fiveNodeExternalReturnedCoreRescaled mu eta wf H
  have hmu : Function.Injective mu :=
    sixNodeFaceSpectrum_injective hlam alpha
  have hHpos : 0 < H := by
    rw [show H = threeStepWeightEnergy mu wf by
      simpa [H, mu, wf] using
        threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzero]
    exact fiveNode_threeStepWeightEnergy_pos_of_positive hmu hfacePos
  have hv0 : v 0 = wf := by
    simpa [v, H, mu, wf] using
      (fiveNodeExternalReturnedCoreRescaled_zero_of_product
        (lam := mu) (w := wf) (eta := eta) hHpos.ne' hproduct)
  have hembed : ContDiffAt ℝ ⊤
      (fun E : κ → ℝ ↦ (wf, E)) 0 := by
    fun_prop
  have hvC : ContDiffAt ℝ ⊤ v 0 := by
    have hjoint :=
      contDiffAt_fiveNodeExternalReturnedCoreRescaledJoint
        mu eta H hregular.1
    have hcomp := hjoint.comp 0 hembed
    have heq :
        fiveNodeExternalReturnedCoreRescaledJoint mu eta H ∘
            (fun E : κ → ℝ ↦ (wf, E)) = v := by
      rfl
    rw [heq] at hcomp
    exact hcomp
  have hvTendsto : Tendsto v (nhds 0) (nhds wf) := by
    simpa [hv0] using hvC.continuousAt.tendsto
  have hvPos : ∀ᶠ E in nhds (0 : κ → ℝ), ∀ i, 0 < v E i := by
    rw [Filter.eventually_all]
    intro i
    have hi : Tendsto (fun E ↦ v E i) (nhds 0) (nhds (wf i)) := by
      simpa only [Function.comp_def] using
        (continuousAt_apply i wf).tendsto.comp hvTendsto
    exact hi.eventually (eventually_gt_nhds (hfacePos i))
  filter_upwards [hvPos] with E hE
  let v6 := sixNodeExternalReturnedCoreChart lam eta w E
  have hv6zero : v6 alpha = 0 := by
    exact sixNodeExternalReturnedCoreChart_deleted_eq_zero eta E hzero
  have hface : sixNodeFaceRestriction alpha v6 = v E := by
    funext i
    exact sixNodeExternalReturnedCoreChart_face_eq_fiveNodeRescaled
      eta E hzero i
  calc
    sixNodeExternalReturnedNormalChartEval lam eta w (lam alpha) E =
        (sixNodeExplicitFactorNormal lam v6).eval (lam alpha) := rfl
    _ = fiveNodeContinuedFactorNormalAtMissingRoot
          (sixNodeFaceSpectrum alpha lam) (lam alpha)
          (sixNodeFaceRestriction alpha v6) :=
      sixNodeExplicitFactorNormal_face_eval_deleted_eq_continued
        hlam hv6zero (by
          intro i
          rw [hface]
          exact hE i)
    _ = fiveNodeContinuedFactorNormalAtMissingRoot mu (lam alpha)
          (v E) := by rw [hface]

/-- Lower same-face first derivative.  If the deleted root lies to the
left of the retained five-node pivot, the six-node fixed-endpoint response
is the negative root gap times the five-node adapted response. -/
theorem fderiv_sixNodeExternalReturnedNormalJointEval_sameLowerFace_eq
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (eta : κ → ℝ) (k : κ) {alpha : Fin 6} {theta : ℝ}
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
    (htheta : fiveNodeCurrentRecoveryPivot
      (sixNodeFaceSpectrum alpha lam)
      (sixNodeFaceRestriction alpha w) = theta)
    (haTheta : lam alpha < theta)
    (hnormal : sixNodeExplicitFactorNormal lam w = 0)
    (hfiveRegular : FiveNodeExternalReturnedTransverseJointRegular
      (sixNodeFaceSpectrum alpha lam) eta
        (threeStepWeightEnergy lam w) (lam alpha)
        (sixNodeFaceRestriction alpha w, 0))
    (hsixRegular : SixNodeExternalReturnedJointRegular
      lam eta ((w, lam alpha), 0)) :
    (fderiv ℝ (sixNodeExternalReturnedNormalJointEval lam eta)
        ((w, lam alpha), 0)) (sixNodeExternalJointDirection k) =
      (lam alpha - theta) *
        (fderiv ℝ
          (fiveNodeExternalReturnedContinuedTransverseQJoint
            (sixNodeFaceSpectrum alpha lam) eta
            (threeStepWeightEnergy lam w) (lam alpha))
          (sixNodeFaceRestriction alpha w, 0))
            (fiveNodeExternalJointDirection k) := by
  let mu := sixNodeFaceSpectrum alpha lam
  let wf := sixNodeFaceRestriction alpha w
  let H := threeStepWeightEnergy lam w
  let a := lam alpha
  let v : (κ → ℝ) → Fin 5 → ℝ :=
    fiveNodeExternalReturnedCoreRescaled mu eta wf H
  let N : (κ → ℝ) → ℝ :=
    sixNodeExternalReturnedNormalChartEval lam eta w a
  let q : (κ → ℝ) → ℝ := fun E ↦
    fiveNodeContinuedTransverseQ mu a (v E)
  let g : (κ → ℝ) → ℝ := fun E ↦
    a - fiveNodeCurrentRecoveryPivot mu (v E)
  have hv0 : v 0 = wf := by
    have hHpos : 0 < H := by
      have hmu : Function.Injective mu :=
        sixNodeFaceSpectrum_injective hlam alpha
      rw [show H = threeStepWeightEnergy mu wf by
        simpa [H, mu, wf] using
          threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzero]
      exact fiveNode_threeStepWeightEnergy_pos_of_positive hmu hfacePos
    simpa [v, H, mu, wf] using
      (fiveNodeExternalReturnedCoreRescaled_zero_of_product
        (lam := mu) (w := wf) (eta := eta) hHpos.ne' hproduct)
  have hnormalGerm : N =ᶠ[nhds 0]
      fun E ↦ fiveNodeContinuedFactorNormalAtMissingRoot mu a (v E) := by
    simpa [N, q, v, mu, wf, H, a] using
      sixNodeExternalReturnedNormalChartEval_eventuallyEq_faceContinuedNormal
        hlam eta hzero hfacePos hproduct hfiveRegular
  have hvDiff : DifferentiableAt ℝ v 0 := by
    have hembed : ContDiffAt ℝ ⊤
        (fun E : κ → ℝ ↦ (wf, E)) 0 := by fun_prop
    have hjoint :=
      contDiffAt_fiveNodeExternalReturnedCoreRescaledJoint
        mu eta H hfiveRegular.1
    have hcomp := hjoint.comp 0 hembed
    have heq :
        fiveNodeExternalReturnedCoreRescaledJoint mu eta H ∘
            (fun E : κ → ℝ ↦ (wf, E)) = v := by
      rfl
    rw [heq] at hcomp
    exact hcomp.differentiableAt (by simp)
  have hpivotDiff : DifferentiableAt ℝ
      (fun E ↦ fiveNodeCurrentRecoveryPivot mu (v E)) 0 := by
    have hdetV : (finiteMomentGram 3 mu (v 0)).det ≠ 0 := by
      have h := hfiveRegular.1.2.2.1
      change (finiteMomentGram 3 mu (v 0)).det ≠ 0 at h
      exact h
    have henergyV : threeStepWeightEnergy mu (v 0) ≠ 0 := by
      have h := hfiveRegular.2.1
      change threeStepWeightEnergy mu (v 0) ≠ 0 at h
      exact h
    have houter := contDiffAt_fiveNodeCurrentRecoveryPivot
      (sixNodeFaceSpectrum_injective hlam alpha)
      hdetV henergyV
    exact houter.differentiableAt (by simp) |>.comp 0 hvDiff
  have hgDiff : DifferentiableAt ℝ g 0 := by
    dsimp [g]
    fun_prop
  have hqDiff : DifferentiableAt ℝ q 0 := by
    simpa [q, v, mu, wf, H, a] using
      (contDiffAt_fiveNodeExternalReturnedContinuedTransverseQ_of_jointRegular
        (sixNodeFaceSpectrum_injective hlam alpha) eta wf H a
          hfiveRegular).differentiableAt (by simp)
  have hg0 : g 0 = a - theta := by
    simp only [g, hv0, htheta, a, mu, wf]
  have hq0 : q 0 = 0 := by
    have hcontinued : fiveNodeContinuedFactorNormalAtMissingRoot mu a wf = 0 := by
      rw [← sixNodeExplicitFactorNormal_face_eval_deleted_eq_continued
        hlam hzero hfacePos, hnormal]
      simp
    simp [q, v, hv0, fiveNodeContinuedTransverseQ,
      fiveNodeContinuedTransverseE, hcontinued]
  have hgapNeg : ∀ᶠ E in nhds (0 : κ → ℝ), g E < 0 := by
    have hgCont : ContinuousAt g 0 := hgDiff.continuousAt
    exact hgCont.tendsto.eventually
      (eventually_lt_nhds (by rw [hg0]; exact sub_neg.mpr haTheta))
  have hlocal : N =ᶠ[nhds 0] fun E ↦ g E * q E := by
    filter_upwards [hnormalGerm, hgapNeg] with E hN hg
    rw [hN]
    simp only [q, g, fiveNodeContinuedTransverseQ,
      fiveNodeContinuedTransverseE, Real.sign_of_neg hg]
    have hgne : g E ≠ 0 := ne_of_lt hg
    let U := fiveNodeContinuedFactorNormalAtMissingRoot mu a (v E)
    change U = g E * (-1 * (-U / g E))
    field_simp [hgne]
  have hderiv : fderiv ℝ N 0 = fderiv ℝ (fun E ↦ g E * q E) 0 :=
    hlocal.fderiv_eq
  have hprod : fderiv ℝ (fun E ↦ g E * q E) 0 =
      g 0 • fderiv ℝ q 0 + q 0 • fderiv ℝ g 0 :=
    fderiv_fun_mul hgDiff hqDiff
  have happ := congrArg
    (fun L : (κ → ℝ) →L[ℝ] ℝ ↦ L (Pi.single k 1)) hderiv
  rw [hprod, hq0, zero_smul, add_zero] at happ
  change (fderiv ℝ N 0) (Pi.single k 1) =
    g 0 * (fderiv ℝ q 0) (Pi.single k 1) at happ
  rw [hg0] at happ
  rw [fderiv_sixNodeExternalReturnedNormalJointEval_apply_external_eq_fixed
    eta w a 0 hlam hsixRegular k]
  rw [fderiv_fiveNodeExternalReturnedContinuedTransverseQJoint_apply_external_eq_fixed
    (sixNodeFaceSpectrum_injective hlam alpha) eta H a wf 0
      hfiveRegular k]
  simpa [N, q, a, H, mu, wf] using happ

/-- Reflected upper same-face first derivative. -/
theorem fderiv_sixNodeExternalReturnedNormalJointEval_sameUpperFace_eq
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (eta : κ → ℝ) (k : κ) {alpha : Fin 6} {theta : ℝ}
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
    (htheta : fiveNodeCurrentRecoveryPivot
      (sixNodeFaceSpectrum alpha lam)
      (sixNodeFaceRestriction alpha w) = theta)
    (hThetaA : theta < lam alpha)
    (hnormal : sixNodeExplicitFactorNormal lam w = 0)
    (hfiveRegular : FiveNodeExternalReturnedTransverseJointRegular
      (sixNodeFaceSpectrum alpha lam) eta
        (threeStepWeightEnergy lam w) (lam alpha)
        (sixNodeFaceRestriction alpha w, 0))
    (hsixRegular : SixNodeExternalReturnedJointRegular
      lam eta ((w, lam alpha), 0)) :
    (fderiv ℝ (sixNodeExternalReturnedNormalJointEval lam eta)
        ((w, lam alpha), 0)) (sixNodeExternalJointDirection k) =
      -(lam alpha - theta) *
        (fderiv ℝ
          (fiveNodeExternalReturnedContinuedTransverseQJoint
            (sixNodeFaceSpectrum alpha lam) eta
            (threeStepWeightEnergy lam w) (lam alpha))
          (sixNodeFaceRestriction alpha w, 0))
            (fiveNodeExternalJointDirection k) := by
  let mu := sixNodeFaceSpectrum alpha lam
  let wf := sixNodeFaceRestriction alpha w
  let H := threeStepWeightEnergy lam w
  let a := lam alpha
  let v : (κ → ℝ) → Fin 5 → ℝ :=
    fiveNodeExternalReturnedCoreRescaled mu eta wf H
  let N : (κ → ℝ) → ℝ :=
    sixNodeExternalReturnedNormalChartEval lam eta w a
  let q : (κ → ℝ) → ℝ := fun E ↦
    fiveNodeContinuedTransverseQ mu a (v E)
  let g : (κ → ℝ) → ℝ := fun E ↦
    a - fiveNodeCurrentRecoveryPivot mu (v E)
  have hHpos : 0 < H := by
    have hmu : Function.Injective mu :=
      sixNodeFaceSpectrum_injective hlam alpha
    rw [show H = threeStepWeightEnergy mu wf by
      simpa [H, mu, wf] using
        threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzero]
    exact fiveNode_threeStepWeightEnergy_pos_of_positive hmu hfacePos
  have hv0 : v 0 = wf := by
    simpa [v, H, mu, wf] using
      (fiveNodeExternalReturnedCoreRescaled_zero_of_product
        (lam := mu) (w := wf) (eta := eta) hHpos.ne' hproduct)
  have hnormalGerm : N =ᶠ[nhds 0]
      fun E ↦ fiveNodeContinuedFactorNormalAtMissingRoot mu a (v E) := by
    simpa [N, q, v, mu, wf, H, a] using
      sixNodeExternalReturnedNormalChartEval_eventuallyEq_faceContinuedNormal
        hlam eta hzero hfacePos hproduct hfiveRegular
  have hvDiff : DifferentiableAt ℝ v 0 := by
    have hembed : ContDiffAt ℝ ⊤
        (fun E : κ → ℝ ↦ (wf, E)) 0 := by fun_prop
    have hjoint :=
      contDiffAt_fiveNodeExternalReturnedCoreRescaledJoint
        mu eta H hfiveRegular.1
    have hcomp := hjoint.comp 0 hembed
    have heq :
        fiveNodeExternalReturnedCoreRescaledJoint mu eta H ∘
            (fun E : κ → ℝ ↦ (wf, E)) = v := by
      rfl
    rw [heq] at hcomp
    exact hcomp.differentiableAt (by simp)
  have hpivotDiff : DifferentiableAt ℝ
      (fun E ↦ fiveNodeCurrentRecoveryPivot mu (v E)) 0 := by
    have hdetV : (finiteMomentGram 3 mu (v 0)).det ≠ 0 := by
      have h := hfiveRegular.1.2.2.1
      change (finiteMomentGram 3 mu (v 0)).det ≠ 0 at h
      exact h
    have henergyV : threeStepWeightEnergy mu (v 0) ≠ 0 := by
      have h := hfiveRegular.2.1
      change threeStepWeightEnergy mu (v 0) ≠ 0 at h
      exact h
    have houter := contDiffAt_fiveNodeCurrentRecoveryPivot
      (sixNodeFaceSpectrum_injective hlam alpha)
      hdetV henergyV
    exact houter.differentiableAt (by simp) |>.comp 0 hvDiff
  have hgDiff : DifferentiableAt ℝ g 0 := by
    dsimp [g]
    fun_prop
  have hqDiff : DifferentiableAt ℝ q 0 := by
    simpa [q, v, mu, wf, H, a] using
      (contDiffAt_fiveNodeExternalReturnedContinuedTransverseQ_of_jointRegular
        (sixNodeFaceSpectrum_injective hlam alpha) eta wf H a
          hfiveRegular).differentiableAt (by simp)
  have hg0 : g 0 = a - theta := by
    simp only [g, hv0, htheta, a, mu, wf]
  have hq0 : q 0 = 0 := by
    have hcontinued : fiveNodeContinuedFactorNormalAtMissingRoot mu a wf = 0 := by
      rw [← sixNodeExplicitFactorNormal_face_eval_deleted_eq_continued
        hlam hzero hfacePos, hnormal]
      simp
    simp [q, v, hv0, fiveNodeContinuedTransverseQ,
      fiveNodeContinuedTransverseE, hcontinued]
  have hgapPos : ∀ᶠ E in nhds (0 : κ → ℝ), 0 < g E := by
    have hgCont : ContinuousAt g 0 := hgDiff.continuousAt
    exact hgCont.tendsto.eventually
      (eventually_gt_nhds (by rw [hg0]; exact sub_pos.mpr hThetaA))
  have hlocal : N =ᶠ[nhds 0] fun E ↦ -(g E) * q E := by
    filter_upwards [hnormalGerm, hgapPos] with E hN hg
    rw [hN]
    simp only [q, g, fiveNodeContinuedTransverseQ,
      fiveNodeContinuedTransverseE, Real.sign_of_pos hg, one_mul]
    have hgne : g E ≠ 0 := ne_of_gt hg
    let U := fiveNodeContinuedFactorNormalAtMissingRoot mu a (v E)
    change U = -(g E) * (-U / g E)
    field_simp [hgne]
  have hnegGDiff : DifferentiableAt ℝ (fun E ↦ -(g E)) 0 := hgDiff.neg
  have hderiv : fderiv ℝ N 0 =
      fderiv ℝ (fun E ↦ -(g E) * q E) 0 := hlocal.fderiv_eq
  have hprod : fderiv ℝ (fun E ↦ -(g E) * q E) 0 =
      (-(g 0)) • fderiv ℝ q 0 + q 0 • fderiv ℝ (fun E ↦ -(g E)) 0 :=
    fderiv_fun_mul hnegGDiff hqDiff
  have happ := congrArg
    (fun L : (κ → ℝ) →L[ℝ] ℝ ↦ L (Pi.single k 1)) hderiv
  rw [hprod, hq0, zero_smul, add_zero] at happ
  change (fderiv ℝ N 0) (Pi.single k 1) =
    -(g 0) * (fderiv ℝ q 0) (Pi.single k 1) at happ
  rw [hg0] at happ
  rw [fderiv_sixNodeExternalReturnedNormalJointEval_apply_external_eq_fixed
    eta w a 0 hlam hsixRegular k]
  rw [fderiv_fiveNodeExternalReturnedContinuedTransverseQJoint_apply_external_eq_fixed
    (sixNodeFaceSpectrum_injective hlam alpha) eta H a wf 0
      hfiveRegular k]
  simpa [N, q, a, H, mu, wf] using happ

end

end ProofProject
