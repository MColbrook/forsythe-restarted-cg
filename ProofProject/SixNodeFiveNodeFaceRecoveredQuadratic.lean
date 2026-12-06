module

public import ProofProject.FiveNodeVirtualFactorChart
public import ProofProject.FiveNodePartnerMomentNormalFactorization
public import ProofProject.SixNodeFiveNodeFixedEndpointConormal

@[expose] public section


/-!
# The recovered quadratic on an arbitrary deleted six-node face

The virtual-face calculation was originally stated only when the missing
coordinate is `Fin.last 5`.  The signed endpoint charts delete an arbitrary
coordinate.  This file proves the same concrete polynomial identity directly,
without introducing a permutation action or an abstract local-ring interface.
-/

namespace ProofProject

noncomputable section

open Polynomial

set_option maxHeartbeats 3000000

/-- If one six-node weight is zero and the other five weights are positive,
the explicitly recovered quadratic is the product of the endpoint-safe
five-node moving factor and the deleted spectral factor. -/
theorem sixNodeExplicitRecoveredQuadratic_eq_face_recoveryPivot_mul
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {alpha : Fin 6} (hzero : w alpha = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha w i) :
    sixNodeExplicitRecoveredQuadratic lam w =
      (X - C (fiveNodeCurrentRecoveryPivot
        (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w))) *
        (X - C (lam alpha)) := by
  let mu := sixNodeFaceSpectrum alpha lam
  let wf := sixNodeFaceRestriction alpha w
  let theta := fiveNodeCurrentRecoveryPivot mu wf
  let H := threeStepWeightEnergy mu wf
  have hmu : Function.Injective mu :=
    sixNodeFaceSpectrum_injective hlam alpha
  have hdet : (finiteMomentGram 3 mu wf).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have horth : ∀ j : Fin 3,
      ∑ i : Fin 5, wf i *
          generalMonicEval 3 (generalMonicCoefficients 3 mu wf) (mu i) *
            mu i ^ (j : ℕ) = 0 :=
    generalMonicCoefficients_orthogonal 3 mu wf hdet
  have hH : 0 < H := by
    simpa [H] using fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have htheta : theta = fiveNodePivot mu wf :=
    fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw
  have hrecovery (i : Fin 5) :
      wf i * threeStepWeightEval mu wf (mu i) =
        H * fiveNodeNodalWeight mu i * (mu i - theta) := by
    have hrec := fiveNode_cubic_recovery_pivot hmu hw horth hH i
    change wf i * threeStepWeightEval mu wf (mu i) =
      threeStepWeightEnergy mu wf * fiveNodeNodalWeight mu i *
        (mu i - fiveNodePivot mu wf) at hrec
    rw [← htheta] at hrec
    exact hrec
  let target : ℝ[X] := (X - C theta) * (X - C (lam alpha))
  have hvalue (j : Fin 3) :
      sixNodeRecoveredNodalValue lam w (sixNodeRecoveryIndex j) =
        target.eval ((lam ∘ sixNodeRecoveryIndex) j) := by
    simp only [Function.comp_apply]
    let k : Fin 6 := sixNodeRecoveryIndex j
    by_cases hka : k = alpha
    · rw [show sixNodeRecoveryIndex j = alpha by exact hka]
      change sixNodeRecoveredNodalValue lam w alpha =
        target.eval (lam alpha)
      simp [sixNodeRecoveredNodalValue, hzero, target]
    · obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hka
      have hc : fiveNodeNodalWeight mu i ≠ 0 :=
        fiveNode_nodalWeight_ne_zero hmu i
      have hc6 : sixNodeNodalWeight lam (alpha.succAbove i) ≠ 0 :=
        sixNode_nodalWeight_ne_zero hlam (alpha.succAbove i)
      have hgap : mu i - lam alpha ≠ 0 := by
        apply sub_ne_zero.mpr
        exact hlam.ne (Fin.succAbove_ne alpha i)
      have hrecover := hrecovery i
      rw [show sixNodeRecoveryIndex j = alpha.succAbove i by exact hi.symm]
      rw [sixNodeRecoveredNodalValue]
      unfold threeStepWeightEval
      rw [generalMonicCoefficients_sixNode_eq_face_of_weight_eq_zero 3 hzero,
        threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzero]
      change
        wf i * generalMonicEval 3 (generalMonicCoefficients 3 mu wf) (mu i) /
            (H * sixNodeNodalWeight lam (alpha.succAbove i)) =
          target.eval (mu i)
      unfold threeStepWeightEval at hrecover
      rw [hrecover]
      rw [fiveNodeNodalWeight_face_eq_gap_mul_sixNodeNodalWeight
        hlam alpha i] at hc ⊢
      field_simp [hH.ne', hc, hc6, hgap]
      simp [target]
      rw [show lam (alpha.succAbove i) = mu i by rfl]
      ring
  unfold sixNodeExplicitRecoveredQuadratic
  change Lagrange.interpolate Finset.univ
      (lam ∘ sixNodeRecoveryIndex)
      (fun j ↦ sixNodeRecoveredNodalValue lam w
        (sixNodeRecoveryIndex j)) = _
  rw [show (fun j ↦ sixNodeRecoveredNodalValue lam w
      (sixNodeRecoveryIndex j)) =
      fun j ↦ target.eval ((lam ∘ sixNodeRecoveryIndex) j) by
    funext j
    exact hvalue j]
  have hnodes : Set.InjOn
      (lam ∘ sixNodeRecoveryIndex)
      (Finset.univ : Finset (Fin 3)) := by
    exact (hlam.comp sixNodeRecoveryIndex_injective).injOn
  have hdegree : target.degree <
      ((Finset.univ : Finset (Fin 3)).card : WithBot ℕ) := by
    dsimp only [target]
    rw [degree_mul, degree_X_sub_C, degree_X_sub_C]
    norm_num
  exact (Lagrange.eq_interpolate hnodes hdegree).symm

/-- On an arbitrary deleted face, evaluating the six-node affine factor
normal at the retained five-node moving pivot gives the exact one-step pivot
displacement.  This is the permutation-free form of the virtual-face normal
identity. -/
theorem sixNodeExplicitFactorNormal_face_eval_pivot_eq
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {alpha : Fin 6} (hzero : w alpha = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha w i)
    (heval : ∀ i : Fin 5,
      threeStepWeightEval (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w)
        (sixNodeFaceSpectrum alpha lam i) ≠ 0)
    (hthetaAlpha : fiveNodePivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) ≠ lam alpha) :
    (sixNodeExplicitFactorNormal lam w).eval
        (fiveNodePivot (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w)) =
      threeStepWeightEnergy (sixNodeFaceSpectrum alpha lam)
          (threeStepWeightMap (sixNodeFaceSpectrum alpha lam)
            (sixNodeFaceRestriction alpha w)) *
        fiveNodePivotDisplacement (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w) /
        (Lagrange.nodal Finset.univ
          (sixNodeFaceSpectrum alpha lam)).eval
            (fiveNodePivot (sixNodeFaceSpectrum alpha lam)
              (sixNodeFaceRestriction alpha w)) := by
  let mu := sixNodeFaceSpectrum alpha lam
  let wf := sixNodeFaceRestriction alpha w
  let v := threeStepWeightMap mu wf
  let theta := fiveNodePivot mu wf
  let theta₁ := fiveNodePivot mu v
  let D₅ := Lagrange.nodal Finset.univ mu
  have hmu : Function.Injective mu :=
    sixNodeFaceSpectrum_injective hlam alpha
  have hH : 0 < threeStepWeightEnergy mu wf :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hw
  have hv : ∀ i, 0 < v i := by
    intro i
    exact threeStepWeightMap_pos (hw i) (heval i) hH
  have hH₁ : 0 < threeStepWeightEnergy mu v :=
    fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv
  have hfaceMap :
      sixNodeFaceRestriction alpha (threeStepWeightMap lam w) = v := by
    funext i
    exact threeStepWeightMap_sixNode_face hzero i
  have hzeroMap : threeStepWeightMap lam w alpha = 0 :=
    threeStepWeightMap_sixNode_deleted hzero
  have hposMapFace : ∀ i : Fin 5,
      0 < sixNodeFaceRestriction alpha (threeStepWeightMap lam w) i := by
    intro i
    rw [hfaceMap]
    exact hv i
  have hdet6 : (finiteMomentGram 3 lam w).det ≠ 0 := by
    rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzero]
    exact finiteMomentGram_three_det_ne_zero_of_positive_five hmu hw
  have henergy6 : threeStepWeightEnergy lam w ≠ 0 := by
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzero]
    exact hH.ne'
  have hdetNext6 :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0 := by
    rw [finiteMomentGram_sixNode_eq_face_of_weight_eq_zero 3 hzeroMap,
      hfaceMap]
    exact finiteMomentGram_three_det_ne_zero_of_positive_five hmu hv
  have henergyNext6 :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) ≠ 0 := by
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzeroMap,
      hfaceMap]
    exact hH₁.ne'
  have hfactor := sixNode_explicit_factor_identity_of_regular
    hlam hdet6 henergy6 hdetNext6 henergyNext6
  have hK₀ : sixNodeExplicitRecoveredQuadratic lam w =
      (X - C theta) * (X - C (lam alpha)) := by
    simpa [mu, wf, theta,
      fiveNodeCurrentRecoveryPivot_eq_pivot hmu hw] using
      sixNodeExplicitRecoveredQuadratic_eq_face_recoveryPivot_mul
        hlam hzero hw
  have hK₁ : sixNodeExplicitRecoveredQuadratic lam
      (threeStepWeightMap lam w) =
      (X - C theta₁) * (X - C (lam alpha)) := by
    have hraw :=
      sixNodeExplicitRecoveredQuadratic_eq_face_recoveryPivot_mul
        hlam hzeroMap hposMapFace
    rw [hfaceMap] at hraw
    simpa [mu, v, theta₁,
      fiveNodeCurrentRecoveryPivot_eq_pivot hmu hv] using hraw
  have hD₆ : sixNodeNodalPolynomial lam = D₅ * (X - C (lam alpha)) := by
    rw [sixNodeNodalPolynomial_eq_face_mul alpha lam]
    simp only [D₅, mu]
    ring
  have hevalFactor := congrArg (fun R : ℝ[X] ↦ R.eval theta) hfactor
  rw [hK₀, hK₁, hD₆] at hevalFactor
  simp only [eval_mul, eval_add, eval_sub, eval_X, eval_C] at hevalFactor
  have htheta₁ : theta₁ = theta + fiveNodePivotDisplacement mu wf := by
    simpa [theta₁, theta, v] using
      fiveNodePivot_threeStepWeightMap hmu hw heval
  have henergyMap :
      threeStepWeightEnergy lam (threeStepWeightMap lam w) =
        threeStepWeightEnergy mu v := by
    rw [threeStepWeightEnergy_sixNode_eq_face_of_weight_eq_zero hzeroMap,
      hfaceMap]
  have hthetaGap : ∀ i, mu i - theta ≠ 0 := by
    intro i hzeroTheta
    have hprofile := fiveNode_threeStepWeightMap_reciprocal_profile hmu hw i
    change v i = _ at hprofile
    rw [hzeroTheta] at hprofile
    norm_num at hprofile
    exact (hv i).ne' hprofile
  have hD₅theta : D₅.eval theta ≠ 0 := by
    apply Lagrange.eval_nodal_not_at_node
    intro i _
    exact (sub_ne_zero.mp (hthetaGap i)).symm
  have hgapAlpha : theta - lam alpha ≠ 0 :=
    sub_ne_zero.mpr hthetaAlpha
  change (sixNodeExplicitFactorNormal lam w).eval theta = _
  change _ = threeStepWeightEnergy mu v *
      fiveNodePivotDisplacement mu wf / D₅.eval theta
  rw [henergyMap] at hevalFactor
  rw [htheta₁] at hevalFactor
  have hcancel : (theta - lam alpha) *
      (D₅.eval theta *
          (sixNodeExplicitFactorNormal lam w).eval theta -
        threeStepWeightEnergy mu v *
          fiveNodePivotDisplacement mu wf) = 0 := by
    simpa only [sub_self, zero_mul, zero_add, add_zero] using
      (show (theta - lam alpha) *
          (D₅.eval theta *
              (sixNodeExplicitFactorNormal lam w).eval theta -
            threeStepWeightEnergy mu v *
              fiveNodePivotDisplacement mu wf) = 0 by
        linear_combination -hevalFactor)
  have hcore : D₅.eval theta *
      (sixNodeExplicitFactorNormal lam w).eval theta =
        threeStepWeightEnergy mu v *
          fiveNodePivotDisplacement mu wf := by
    exact sub_eq_zero.mp
      ((mul_eq_zero.mp hcancel).resolve_left hgapAlpha)
  apply (eq_div_iff hD₅theta).2
  simpa [mul_comm] using hcore

/-- The intermediate affine normal on an arbitrary deleted face is an exact
scalar multiple of the incoming affine normal. -/
theorem sixNodeExplicitFactorNormal_face_map_eval_pivot_eq_mul
    {lam w : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {alpha : Fin 6} (hzero : w alpha = 0)
    (hw : ∀ i : Fin 5, 0 < sixNodeFaceRestriction alpha w i)
    (heval : ∀ i : Fin 5,
      threeStepWeightEval (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w)
        (sixNodeFaceSpectrum alpha lam i) ≠ 0)
    (hevalMap : ∀ i : Fin 5,
      threeStepWeightEval (sixNodeFaceSpectrum alpha lam)
        (threeStepWeightMap (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w))
        (sixNodeFaceSpectrum alpha lam i) ≠ 0)
    (hthetaAlpha : fiveNodePivot (sixNodeFaceSpectrum alpha lam)
        (sixNodeFaceRestriction alpha w) ≠ lam alpha)
    (htheta₁Alpha : fiveNodePivot (sixNodeFaceSpectrum alpha lam)
        (threeStepWeightMap (sixNodeFaceSpectrum alpha lam)
          (sixNodeFaceRestriction alpha w)) ≠ lam alpha) :
    let mu := sixNodeFaceSpectrum alpha lam
    let wf := sixNodeFaceRestriction alpha w
    let v := threeStepWeightMap mu wf
    let theta := fiveNodePivot mu wf
    let theta₁ := fiveNodePivot mu v
    let D := Lagrange.nodal Finset.univ mu
    (sixNodeExplicitFactorNormal lam (threeStepWeightMap lam w)).eval theta₁ =
      (sixNodeExplicitFactorNormal lam w).eval theta *
        (-(threeStepWeightEnergy mu (threeStepWeightMap mu v) *
              (threeStepWeightPolynomial mu wf).eval theta₁ *
              D.eval theta) /
          (threeStepWeightEnergy mu v *
            fiveNodeMomentCurvature mu v theta₁ *
              D.eval theta₁ ^ 2)) := by
  dsimp only
  let mu := sixNodeFaceSpectrum alpha lam
  let wf := sixNodeFaceRestriction alpha w
  let v := threeStepWeightMap mu wf
  let v₂ := threeStepWeightMap mu v
  let theta := fiveNodePivot mu wf
  let theta₁ := fiveNodePivot mu v
  let D := Lagrange.nodal Finset.univ mu
  let H₁ := threeStepWeightEnergy mu v
  let H₂ := threeStepWeightEnergy mu v₂
  let B₁ := fiveNodeMomentCurvature mu v theta₁
  let delta := fiveNodePivotDisplacement mu wf
  have hmu : Function.Injective mu :=
    sixNodeFaceSpectrum_injective hlam alpha
  have hH₀ : 0 < threeStepWeightEnergy mu wf :=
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
    simpa [H₂] using fiveNode_threeStepWeightEnergy_pos_of_positive hmu hv₂
  have hfaceMap :
      sixNodeFaceRestriction alpha (threeStepWeightMap lam w) = v := by
    funext i
    exact threeStepWeightMap_sixNode_face hzero i
  have hzeroMap : threeStepWeightMap lam w alpha = 0 :=
    threeStepWeightMap_sixNode_deleted hzero
  have hgap₀ : ∀ i, mu i - theta ≠ 0 := by
    intro i hzeroTheta
    have hprofile := fiveNode_threeStepWeightMap_reciprocal_profile hmu hw i
    change v i = _ at hprofile
    rw [hzeroTheta] at hprofile
    norm_num at hprofile
    exact (hv i).ne' hprofile
  have hgap₁ : ∀ i, mu i - theta₁ ≠ 0 := by
    intro i hzeroTheta
    have hprofile := fiveNode_threeStepWeightMap_reciprocal_profile hmu hv i
    change v₂ i = _ at hprofile
    rw [hzeroTheta] at hprofile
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
    have hterm (i : Fin 5) : 0 < v i / (mu i - theta₁) ^ 2 :=
      div_pos (hv i) (sq_pos_of_ne_zero (hgap₁ i))
    dsimp [B₁, fiveNodeMomentCurvature]
    exact (hterm 0).trans_le
      (Finset.single_le_sum (fun i _ ↦ (hterm i).le) (Finset.mem_univ 0))
  have hU₀ :
      (sixNodeExplicitFactorNormal lam w).eval theta =
        H₁ * delta / D.eval theta := by
    simpa [mu, wf, v, theta, H₁, delta, D] using
      sixNodeExplicitFactorNormal_face_eval_pivot_eq
        hlam hzero hw heval hthetaAlpha
  have hposMapFace : ∀ i : Fin 5,
      0 < sixNodeFaceRestriction alpha (threeStepWeightMap lam w) i := by
    intro i
    rw [hfaceMap]
    exact hv i
  have hU₁ :
      (sixNodeExplicitFactorNormal lam (threeStepWeightMap lam w)).eval
          theta₁ =
        H₂ * fiveNodePivotDisplacement mu v / D.eval theta₁ := by
    have hraw := sixNodeExplicitFactorNormal_face_eval_pivot_eq
      hlam hzeroMap hposMapFace (by
        intro i
        rw [hfaceMap]
        exact hevalMap i) (by
          rw [hfaceMap]
          exact htheta₁Alpha)
    rw [hfaceMap] at hraw
    simpa [mu, v, v₂, theta₁, H₂, D] using hraw
  have hA₁ : fiveNodeMomentNormal mu v theta₁ =
      -delta * (threeStepWeightPolynomial mu wf).eval theta₁ /
        D.eval theta₁ := by
    simpa [v, theta₁, delta, D] using
      fiveNodeMomentNormal_threeStepWeightMap_eq_pivotDisplacement_mul
        hmu hw heval (fun i ↦ (sub_ne_zero.mp (hgap₁ i)).symm)
  have hdelta₁ : fiveNodePivotDisplacement mu v =
      -delta * (threeStepWeightPolynomial mu wf).eval theta₁ /
        (D.eval theta₁ * B₁) := by
    dsimp [fiveNodePivotDisplacement]
    rw [show fiveNodePivot mu v = theta₁ by rfl, hA₁]
    dsimp only [B₁]
    field_simp [hD₁, hB₁.ne'] <;> ring
  change (sixNodeExplicitFactorNormal lam
      (threeStepWeightMap lam w)).eval theta₁ =
    (sixNodeExplicitFactorNormal lam w).eval theta *
      (-(H₂ * (threeStepWeightPolynomial mu wf).eval theta₁ *
            D.eval theta) /
        (H₁ * B₁ * D.eval theta₁ ^ 2))
  rw [hU₁, hU₀, hdelta₁]
  field_simp [hD₀, hD₁, hH₁.ne', hB₁.ne'] <;> ring

end

end ProofProject
