module

public import ProofProject.FiveNodePartnerMomentNormalFactorization
public import ProofProject.FiveNodeVirtualFactorChart
public import ProofProject.FiveNodeCompletionTransverseCoordinates
public import ProofProject.SixNodeBoundaryFactorCoordinates

@[expose] public section


/-!
# Exact five-node face values of the virtual six-node factor normal

The virtual embedding of a five-node weight commutes exactly with one
canonical weight update.  Evaluating the six-node factor identity at the
moving five-node root then identifies the incoming affine normal with the
five-node pivot displacement.  These are the concrete horizontal-face
identities used in the collision argument.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 3000000

/-- The zero-weight virtual embedding commutes with the canonical squared
weight update. -/
theorem threeStepWeightMap_fiveNodeVirtualWeight
    (mu w : Fin 5 → ℝ) (alpha : ℝ) :
    threeStepWeightMap (fiveNodeVirtualSpectrum mu alpha)
        (fiveNodeVirtualWeight w) =
      fiveNodeVirtualWeight (threeStepWeightMap mu w) := by
  funext i
  cases i using Fin.lastCases with
  | last =>
      rw [fiveNodeVirtualWeight_last]
      exact threeStepWeightMap_sixNode_deleted
        (lam := fiveNodeVirtualSpectrum mu alpha)
        (fiveNodeVirtualWeight_last w)
  | cast i =>
      have hface := threeStepWeightMap_sixNode_face
        (lam := fiveNodeVirtualSpectrum mu alpha)
        (fiveNodeVirtualWeight_last w) i
      rw [sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum,
        sixNodeFaceRestriction_last_fiveNodeVirtualWeight] at hface
      simpa only [Fin.succAbove_last,
        fiveNodeVirtualWeight_castSucc] using hface

/-- On the virtual five-node face, the affine factor normal at the current
moving root is the next energy times the one-step pivot displacement divided
by the five-node nodal polynomial. -/
theorem fiveNodeVirtualFactorNormal_eval_currentPivot_eq
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (halpha : ∀ i, alpha ≠ mu i)
    (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0)
    (hthetaAlpha : fiveNodePivot mu w ≠ alpha) :
    (fiveNodeVirtualFactorNormal mu alpha w).eval
        (fiveNodePivot mu w) =
      threeStepWeightEnergy mu (threeStepWeightMap mu w) *
          fiveNodePivotDisplacement mu w /
        (Lagrange.nodal Finset.univ mu).eval (fiveNodePivot mu w) := by
  let lam6 := fiveNodeVirtualSpectrum mu alpha
  let w6 := fiveNodeVirtualWeight w
  let v := threeStepWeightMap mu w
  let theta := fiveNodePivot mu w
  let theta₁ := fiveNodePivot mu v
  let D₅ := Lagrange.nodal Finset.univ mu
  have hlam6 : Function.Injective lam6 :=
    fiveNodeVirtualSpectrum_injective hmu halpha
  have hH : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv : ∀ i, 0 < v i := by
    intro i
    exact threeStepWeightMap_pos (hw i) (heval i) hH
  have hH₁ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hdet6 : (finiteMomentGram 3 lam6 w6).det ≠ 0 := by
    rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3
      (fiveNodeVirtualWeight_last w)]
    rw [show sixNodeFaceSpectrum (Fin.last 5) lam6 = mu by
      exact sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum mu alpha,
      show sixNodeFaceRestriction (Fin.last 5) w6 = w by
        exact sixNodeFaceRestriction_last_fiveNodeVirtualWeight w]
    exact
      finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have henergy6 : threeStepWeightEnergy lam6 w6 ≠ 0 := by
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last w)]
    rw [show sixNodeFaceSpectrum (Fin.last 5) lam6 = mu by
      exact sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum mu alpha,
      show sixNodeFaceRestriction (Fin.last 5) w6 = w by
        exact sixNodeFaceRestriction_last_fiveNodeVirtualWeight w]
    exact hH.ne'
  have hmap : threeStepWeightMap lam6 w6 = fiveNodeVirtualWeight v := by
    simpa [lam6, w6, v] using
      threeStepWeightMap_fiveNodeVirtualWeight mu w alpha
  have hdetNext6 :
      (finiteMomentGram 3 lam6 (threeStepWeightMap lam6 w6)).det ≠ 0 := by
    rw [hmap, finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3
      (fiveNodeVirtualWeight_last v)]
    rw [show sixNodeFaceSpectrum (Fin.last 5) lam6 = mu by
      exact sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum mu alpha,
      show sixNodeFaceRestriction (Fin.last 5)
          (fiveNodeVirtualWeight v) = v by
        exact sixNodeFaceRestriction_last_fiveNodeVirtualWeight v]
    exact
      finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have henergyNext6 :
      threeStepWeightEnergy lam6 (threeStepWeightMap lam6 w6) ≠ 0 := by
    rw [hmap, threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last v)]
    rw [show sixNodeFaceSpectrum (Fin.last 5) lam6 = mu by
      exact sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum mu alpha,
      show sixNodeFaceRestriction (Fin.last 5)
          (fiveNodeVirtualWeight v) = v by
        exact sixNodeFaceRestriction_last_fiveNodeVirtualWeight v]
    exact hH₁.ne'
  have hfactor := sixNode_explicit_factor_identity_of_regular
    hlam6 hdet6 henergy6 hdetNext6 henergyNext6
  have hK₀ : sixNodeExplicitRecoveredQuadratic lam6 w6 =
      (X - C theta) * (X - C alpha) := by
    simpa [lam6, w6, theta,
      fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw] using
      sixNodeExplicitRecoveredQuadratic_fiveNodeVirtualWeight
        hmu halpha hw
  have hK₁ : sixNodeExplicitRecoveredQuadratic lam6
      (threeStepWeightMap lam6 w6) =
      (X - C theta₁) * (X - C alpha) := by
    rw [hmap]
    simpa [lam6, v, theta₁,
      fiveNodeCurrentRecoveryPivot_eq_pivot hmu hv] using
      sixNodeExplicitRecoveredQuadratic_fiveNodeVirtualWeight
        hmu halpha hv
  have hD₆ : sixNodeNodalPolynomial lam6 = D₅ * (X - C alpha) := by
    simpa [lam6, D₅] using
      sixNodeNodalPolynomial_fiveNodeVirtualSpectrum mu alpha
  have hevalFactor := congrArg (fun R : ℝ[X] ↦ R.eval theta) hfactor
  rw [hK₀, hK₁, hD₆] at hevalFactor
  simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C] at hevalFactor
  have htheta₁ : theta₁ = theta + fiveNodePivotDisplacement mu w := by
    simpa [theta₁, theta, v] using
      fiveNodePivot_threeStepWeightMap hmu hw heval
  have henergyMap :
      threeStepWeightEnergy lam6 (threeStepWeightMap lam6 w6) =
        threeStepWeightEnergy mu v := by
    rw [hmap, threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero
      (fiveNodeVirtualWeight_last v)]
    rw [show sixNodeFaceSpectrum (Fin.last 5) lam6 = mu by
      exact sixNodeFaceSpectrum_last_fiveNodeVirtualSpectrum mu alpha,
      show sixNodeFaceRestriction (Fin.last 5)
          (fiveNodeVirtualWeight v) = v by
        exact sixNodeFaceRestriction_last_fiveNodeVirtualWeight v]
  have hthetaGap : ∀ i, mu i - theta ≠ 0 := by
    intro i hzero
    have hprofile := fiveNode_threeStepWeightMap_reciprocal_profile hmu hw i
    change v i = _ at hprofile
    rw [hzero] at hprofile
    norm_num at hprofile
    exact (hv i).ne' hprofile
  have hD₅theta : D₅.eval theta ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact (sub_ne_zero.mp (hthetaGap i)).symm
  have hgapAlpha : theta - alpha ≠ 0 :=
    sub_ne_zero.mpr hthetaAlpha
  change (fiveNodeVirtualFactorNormal mu alpha w).eval theta = _
  change _ = threeStepWeightEnergy mu v *
      fiveNodePivotDisplacement mu w / D₅.eval theta
  rw [henergyMap] at hevalFactor
  rw [htheta₁] at hevalFactor
  have hcancel : (theta - alpha) *
      (D₅.eval theta *
          (sixNodeExplicitFactorNormal lam6 w6).eval theta -
        threeStepWeightEnergy mu v * fiveNodePivotDisplacement mu w) = 0 := by
    simpa only [sub_self, zero_mul, zero_add, add_zero] using
      (show (theta - alpha) *
          (D₅.eval theta *
              (sixNodeExplicitFactorNormal lam6 w6).eval theta -
            threeStepWeightEnergy mu v * fiveNodePivotDisplacement mu w) = 0 by
        linear_combination -hevalFactor)
  have hcore : D₅.eval theta *
      (sixNodeExplicitFactorNormal lam6 w6).eval theta =
        threeStepWeightEnergy mu v * fiveNodePivotDisplacement mu w := by
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcancel).resolve_left hgapAlpha)
  apply (eq_div_iff hD₅theta).2
  simpa [fiveNodeVirtualFactorNormal, lam6, w6, mul_comm] using hcore

/-- The intermediate virtual normal on a five-node face is an exact scalar
multiple of the incoming virtual normal.  The displayed coefficient is
regular away from the ordinary pivot-node and pivot-missing-root collisions;
in particular, the conclusion is the concrete face factorization rather
than an abstract ideal-membership assertion. -/
theorem fiveNodeVirtualFactorNormal_map_eval_pivot_eq_mul
    {mu w : Fin 5 → ℝ} (hmu : Function.Injective mu)
    {alpha : ℝ} (halpha : ∀ i, alpha ≠ mu i)
    (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval mu w (mu i) ≠ 0)
    (hevalMap : ∀ i,
      threeStepWeightEval mu (threeStepWeightMap mu w) (mu i) ≠ 0)
    (hthetaAlpha : fiveNodePivot mu w ≠ alpha)
    (htheta₁Alpha :
      fiveNodePivot mu (threeStepWeightMap mu w) ≠ alpha) :
    let v := threeStepWeightMap mu w
    let theta := fiveNodePivot mu w
    let theta₁ := fiveNodePivot mu v
    let D := Lagrange.nodal Finset.univ mu
    (fiveNodeVirtualFactorNormal mu alpha v).eval theta₁ =
      (fiveNodeVirtualFactorNormal mu alpha w).eval theta *
        (-(threeStepWeightEnergy mu (threeStepWeightMap mu v) *
              (threeStepWeightPolynomial mu w).eval theta₁ *
              D.eval theta) /
          (threeStepWeightEnergy mu v *
            fiveNodeMomentCurvature mu v theta₁ *
              D.eval theta₁ ^ 2)) := by
  dsimp only
  let v := threeStepWeightMap mu w
  let v₂ := threeStepWeightMap mu v
  let theta := fiveNodePivot mu w
  let theta₁ := fiveNodePivot mu v
  let D := Lagrange.nodal Finset.univ mu
  let H₁ := threeStepWeightEnergy mu v
  let H₂ := threeStepWeightEnergy mu v₂
  let B₁ := fiveNodeMomentCurvature mu v theta₁
  let delta := fiveNodePivotDisplacement mu w
  have hH₀ : 0 < threeStepWeightEnergy mu w :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv : ∀ i, 0 < v i := by
    intro i
    exact threeStepWeightMap_pos (hw i) (heval i) hH₀
  have hH₁ : 0 < H₁ := by
    simpa [H₁] using fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hv₂ : ∀ i, 0 < v₂ i := by
    intro i
    exact threeStepWeightMap_pos (hv i) (hevalMap i) hH₁
  have hH₂ : 0 < H₂ := by
    simpa [H₂] using
      fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv₂
  have hgap₀ : ∀ i, mu i - theta ≠ 0 := by
    intro i hzero
    have hprofile := fiveNode_threeStepWeightMap_reciprocal_profile hmu hw i
    change v i = _ at hprofile
    rw [hzero] at hprofile
    norm_num at hprofile
    exact (hv i).ne' hprofile
  have hgap₁ : ∀ i, mu i - theta₁ ≠ 0 := by
    intro i hzero
    have hprofile := fiveNode_threeStepWeightMap_reciprocal_profile hmu hv i
    change v₂ i = _ at hprofile
    rw [hzero] at hprofile
    norm_num at hprofile
    exact (hv₂ i).ne' hprofile
  have hD₀ : D.eval theta ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact (sub_ne_zero.mp (hgap₀ i)).symm
  have hD₁ : D.eval theta₁ ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact (sub_ne_zero.mp (hgap₁ i)).symm
  have hB₁ : 0 < B₁ := by
    have hterm (i : Fin 5) :
        0 < v i / (mu i - theta₁) ^ 2 :=
      div_pos (hv i) (sq_pos_of_ne_zero (hgap₁ i))
    dsimp [B₁, fiveNodeMomentCurvature]
    exact (hterm 0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hterm i).le) (Finset.mem_univ 0))
  have hU₀ :
      (fiveNodeVirtualFactorNormal mu alpha w).eval theta =
        H₁ * delta / D.eval theta := by
    simpa [v, theta, H₁, delta] using
      fiveNodeVirtualFactorNormal_eval_currentPivot_eq
        hmu halpha hw heval hthetaAlpha
  have hU₁ :
      (fiveNodeVirtualFactorNormal mu alpha v).eval theta₁ =
        H₂ * fiveNodePivotDisplacement mu v / D.eval theta₁ := by
    simpa [v, v₂, theta₁, H₂] using
      fiveNodeVirtualFactorNormal_eval_currentPivot_eq
        hmu halpha hv hevalMap htheta₁Alpha
  have hA₁ : fiveNodeMomentNormal mu v theta₁ =
      -delta * (threeStepWeightPolynomial mu w).eval theta₁ /
        D.eval theta₁ := by
    simpa [v, theta₁, delta, D] using
      fiveNodeMomentNormal_threeStepWeightMap_eq_pivotDisplacement_mul
        hmu hw heval (fun i ↦ (sub_ne_zero.mp (hgap₁ i)).symm)
  have hdelta₁ : fiveNodePivotDisplacement mu v =
      -delta * (threeStepWeightPolynomial mu w).eval theta₁ /
        (D.eval theta₁ * B₁) := by
    dsimp [fiveNodePivotDisplacement]
    rw [show fiveNodePivot mu v = theta₁ by rfl, hA₁]
    dsimp only [B₁]
    field_simp [hD₁, hB₁.ne'] <;> ring
  change (fiveNodeVirtualFactorNormal mu alpha v).eval theta₁ =
    (fiveNodeVirtualFactorNormal mu alpha w).eval theta *
      (-(H₂ * (threeStepWeightPolynomial mu w).eval theta₁ *
            D.eval theta) /
        (H₁ * B₁ * D.eval theta₁ ^ 2))
  rw [hU₁, hU₀, hdelta₁]
  field_simp [hD₀, hD₁, hH₁.ne', hB₁.ne'] <;> ring

end

end ProofProject
