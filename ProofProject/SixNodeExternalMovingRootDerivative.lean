module

public import ProofProject.SixNodeExternalMovingRootFiniteMassBarrier

@[expose] public section


/-!
# First derivative of the six-node returned normal at a moving root

The endpoint response computed in was first packaged with an
independent endpoint coordinate. The actual two-block orbit evaluates the
returned affine normal at a root of the returned recovered quadratic. This
module proves that, at a fixed sheet and in an external-mass direction, the
two first derivatives agree. The extra root-motion term vanishes because
the returned affine normal itself is the zero polynomial on the fixed sheet.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 500000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ## A small chain-rule lemma -/

/-- If the derivative of an outer map kills the second-coordinate tangent,
then replacing one differentiable scalar coordinate by another with the same
base value and zero derivative in the selected direction does not change the
directional derivative of the composite. -/
theorem fderiv_comp_prod_eq_of_second_tangent_zero
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : E → F} {r t : E → ℝ} {G : F × ℝ → ℝ}
    {x d : E}
    (hV : DifferentiableAt ℝ V x)
    (hr : DifferentiableAt ℝ r x)
    (ht : DifferentiableAt ℝ t x)
    (hrt : r x = t x)
    (hdt : (fderiv ℝ t x) d = 0)
    (hG : DifferentiableAt ℝ G (V x, r x))
    (hGvertical : ∀ a : ℝ,
      (fderiv ℝ G (V x, r x)) (0, a) = 0) :
    (fderiv ℝ (G ∘ fun q ↦ (V q, r q)) x) d =
      (fderiv ℝ (G ∘ fun q ↦ (V q, t q)) x) d := by
  have hGt : DifferentiableAt ℝ G (V x, t x) := by
    rwa [← hrt]
  have hcompR :
      fderiv ℝ (G ∘ fun q : E ↦ (V q, r q)) x =
        (fderiv ℝ G (V x, r x)).comp
          (fderiv ℝ (fun q : E ↦ (V q, r q)) x) :=
    fderiv_comp x hG (hV.prodMk hr)
  have hcompT :
      fderiv ℝ (G ∘ fun q : E ↦ (V q, t q)) x =
        (fderiv ℝ G (V x, t x)).comp
          (fderiv ℝ (fun q : E ↦ (V q, t q)) x) :=
    fderiv_comp x hGt (hV.prodMk ht)
  rw [hcompR, hcompT, hV.fderiv_prodMk hr, hV.fderiv_prodMk ht]
  simp only [ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.prod_apply]
  rw [← hrt, hdt]
  let L := fderiv ℝ G (V x, r x)
  let v := (fderiv ℝ V x) d
  let a := (fderiv ℝ r x) d
  change L (v, a) = L (v, 0)
  calc
    L (v, a) = L ((v, 0) + (0, a)) := by
      congr 1
      ext <;> simp
    _ = L (v, 0) + L (0, a) := map_add L _ _
    _ = L (v, 0) := by rw [hGvertical a, add_zero]

/-! ## The vertical derivative of the affine-normal chart -/

/-- If the affine normal is the zero polynomial at a core weight, then its
joint evaluation has zero derivative in every pure endpoint direction. -/
theorem fderiv_sixNodeExplicitFactorNormalJointEval_vertical_eq_zero
    {lam w : Fin 6 → ℝ} {t : ℝ}
    (hG : DifferentiableAt ℝ
      (sixNodeExplicitFactorNormalJointEval lam) (w, t))
    (hnormal : sixNodeExplicitFactorNormal lam w = 0)
    (a : ℝ) :
    (fderiv ℝ (sixNodeExplicitFactorNormalJointEval lam) (w, t))
        (0, a) = 0 := by
  let curve : ℝ → (Fin 6 → ℝ) × ℝ := fun s ↦ (w, t + s * a)
  have ht : HasDerivAt (fun s : ℝ ↦ t + s * a) a 0 := by
    simpa only [id_eq, one_mul] using
      ((hasDerivAt_id (𝕜 := ℝ) 0).mul_const a).const_add t
  have hcurve : HasDerivAt curve (0, a) 0 := by
    exact (hasDerivAt_const (x := (0 : ℝ)) w).prodMk ht
  have hchain : HasDerivAt
      (sixNodeExplicitFactorNormalJointEval lam ∘ curve)
      ((fderiv ℝ (sixNodeExplicitFactorNormalJointEval lam) (w, t))
        (0, a)) 0 := by
    exact hG.hasFDerivAt.comp_hasDerivAt_of_eq 0 hcurve (by simp [curve])
  have heq : sixNodeExplicitFactorNormalJointEval lam ∘ curve =
      fun _ : ℝ ↦ 0 := by
    funext s
    change (sixNodeExplicitFactorNormal lam w).eval (t + s * a) = 0
    rw [hnormal]
    simp
  have hconst : HasDerivAt
      (sixNodeExplicitFactorNormalJointEval lam ∘ curve) 0 0 := by
    rw [heq]
    exact hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))
  exact hchain.unique hconst

/-- A pure external-mass tangent has zero endpoint component. -/
theorem fderiv_sixNodeExternal_endpoint_apply_jointDirection
    (w : Fin 6 → ℝ) (t : ℝ) (E : κ → ℝ) (k : κ) :
    (fderiv ℝ (fun q : SixNodeExternalReturnPoint κ ↦ q.1.2)
      ((w, t), E)) (sixNodeExternalJointDirection k) = 0 := by
  have hproj : HasFDerivAt
      (fun q : SixNodeExternalReturnPoint κ ↦ q.1.2)
      ((ContinuousLinearMap.snd ℝ (Fin 6 → ℝ) ℝ).comp
        (ContinuousLinearMap.fst ℝ SixNodeExternalReturnBase (κ → ℝ)))
      ((w, t), E) := by
    exact hasFDerivAt_fst.snd
  rw [hproj.fderiv]
  simp [sixNodeExternalJointDirection, sixNodeExternalJointInclusion]

/-! ## Moving-root versus independent-endpoint response -/

/-- At a positive fixed sheet, the lower moving-root response in one
external coordinate is exactly the fixed-endpoint response. -/
theorem fderiv_sixNodeExternalReturnedMovingLowerNormalJoint_zero_external_eq
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (k : κ)
    {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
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
    (fderiv ℝ (sixNodeExternalReturnedMovingLowerNormalJoint lam eta)
        ((w, rho), 0)) (sixNodeExternalJointDirection k) =
      (fderiv ℝ (sixNodeExternalReturnedNormalJointEval lam eta)
        ((w, rho), 0)) (sixNodeExternalJointDirection k) := by
  let x : SixNodeExternalReturnPoint κ := ((w, rho), 0)
  let d : SixNodeExternalReturnPoint κ := sixNodeExternalJointDirection k
  let V := sixNodeExternalReturnedCoreJointChart lam eta
  let r := sixNodeExternalReturnedLowerRootJoint lam eta
  let t : SixNodeExternalReturnPoint κ → ℝ := fun q ↦ q.1.2
  let G := sixNodeExplicitFactorNormalJointEval lam
  have hV : DifferentiableAt ℝ V x :=
    (contDiffAt_sixNodeExternalReturnedCoreJointChart lam eta hregular.1)
      |>.differentiableAt (by simp)
  have hr : DifferentiableAt ℝ r x :=
    (contDiffAt_sixNodeExternalReturnedLowerRootJoint eta hlam hregular)
      |>.differentiableAt (by simp)
  have ht : DifferentiableAt ℝ t x := by
    dsimp [t]
    fun_prop
  have hVx : V x = w := by
    simpa [V, x] using
      sixNodeExternalReturnedCoreJointChart_zero_of_fixedSheet
        eta k rho hlam hw hfixed
  have hrx : r x = rho := by
    simpa [r, x] using
      sixNodeExternalReturnedLowerRootJoint_zero_of_fixedSheet
        eta k hlam hw hfixed hK hrs
  have hdet : (finiteMomentGram 3 lam w).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hH : threeStepWeightEnergy lam w ≠ 0 :=
    (sixNode_threeStepWeightEnergy_pos_of_positive hlam hw).ne'
  have hnextPos : ∀ i, 0 < threeStepWeightMap lam w i :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hlam hw hfixed
  have hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hnextPos
  have hGbase : DifferentiableAt ℝ G (w, rho) :=
    (contDiffAt_sixNodeExplicitFactorNormal_jointEval
      (p := (w, rho)) (lam := lam) hlam hdet hH hdetNext)
      |>.differentiableAt (by simp)
  have hG : DifferentiableAt ℝ G (V x, r x) := by
    rw [hVx, hrx]
    exact hGbase
  have hnormal : sixNodeExplicitFactorNormal lam w = 0 :=
    (sixNode_explicit_fixedSheet_base_coordinates hlam hw hfixed).2.2
  have hvertical : ∀ a : ℝ,
      (fderiv ℝ G (V x, r x)) (0, a) = 0 := by
    intro a
    rw [hVx, hrx]
    exact fderiv_sixNodeExplicitFactorNormalJointEval_vertical_eq_zero
      hGbase hnormal a
  have hdt : (fderiv ℝ t x) d = 0 := by
    simpa only [t, x, d] using
      fderiv_sixNodeExternal_endpoint_apply_jointDirection w rho 0 k
  have hresponse := fderiv_comp_prod_eq_of_second_tangent_zero
    hV hr ht hrx hdt hG hvertical
  have hmoveFn :
      sixNodeExternalReturnedMovingLowerNormalJoint lam eta =
        G ∘ (fun q : SixNodeExternalReturnPoint κ ↦ (V q, r q)) := by
    simpa only [G, V, r] using
      sixNodeExternalReturnedMovingLowerNormalJoint_eq_comp lam eta
  have hfixedFn :
      sixNodeExternalReturnedNormalJointEval lam eta =
        G ∘ (fun q : SixNodeExternalReturnPoint κ ↦ (V q, t q)) := by
    simpa only [G, V, t] using
      sixNodeExternalReturnedNormalJointEval_eq_comp lam eta
  rw [hmoveFn, hfixedFn]
  simpa only [x, d] using hresponse

/-- The analogous equality for the upper moved root. -/
theorem fderiv_sixNodeExternalReturnedMovingUpperNormalJoint_zero_external_eq
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (k : κ)
    {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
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
    (fderiv ℝ (sixNodeExternalReturnedMovingUpperNormalJoint lam eta)
        ((w, sigma), 0)) (sixNodeExternalJointDirection k) =
      (fderiv ℝ (sixNodeExternalReturnedNormalJointEval lam eta)
        ((w, sigma), 0)) (sixNodeExternalJointDirection k) := by
  let x : SixNodeExternalReturnPoint κ := ((w, sigma), 0)
  let d : SixNodeExternalReturnPoint κ := sixNodeExternalJointDirection k
  let V := sixNodeExternalReturnedCoreJointChart lam eta
  let r := sixNodeExternalReturnedUpperRootJoint lam eta
  let t : SixNodeExternalReturnPoint κ → ℝ := fun q ↦ q.1.2
  let G := sixNodeExplicitFactorNormalJointEval lam
  have hV : DifferentiableAt ℝ V x :=
    (contDiffAt_sixNodeExternalReturnedCoreJointChart lam eta hregular.1)
      |>.differentiableAt (by simp)
  have hr : DifferentiableAt ℝ r x :=
    (contDiffAt_sixNodeExternalReturnedUpperRootJoint eta hlam hregular)
      |>.differentiableAt (by simp)
  have ht : DifferentiableAt ℝ t x := by
    dsimp [t]
    fun_prop
  have hVx : V x = w := by
    simpa [V, x] using
      sixNodeExternalReturnedCoreJointChart_zero_of_fixedSheet
        eta k sigma hlam hw hfixed
  have hrx : r x = sigma := by
    simpa [r, x] using
      sixNodeExternalReturnedUpperRootJoint_zero_of_fixedSheet
        eta k hlam hw hfixed hK hrs
  have hdet : (finiteMomentGram 3 lam w).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hH : threeStepWeightEnergy lam w ≠ 0 :=
    (sixNode_threeStepWeightEnergy_pos_of_positive hlam hw).ne'
  have hnextPos : ∀ i, 0 < threeStepWeightMap lam w i :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
      hlam hw hfixed
  have hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hnextPos
  have hGbase : DifferentiableAt ℝ G (w, sigma) :=
    (contDiffAt_sixNodeExplicitFactorNormal_jointEval
      (p := (w, sigma)) (lam := lam) hlam hdet hH hdetNext)
      |>.differentiableAt (by simp)
  have hG : DifferentiableAt ℝ G (V x, r x) := by
    rw [hVx, hrx]
    exact hGbase
  have hnormal : sixNodeExplicitFactorNormal lam w = 0 :=
    (sixNode_explicit_fixedSheet_base_coordinates hlam hw hfixed).2.2
  have hvertical : ∀ a : ℝ,
      (fderiv ℝ G (V x, r x)) (0, a) = 0 := by
    intro a
    rw [hVx, hrx]
    exact fderiv_sixNodeExplicitFactorNormalJointEval_vertical_eq_zero
      hGbase hnormal a
  have hdt : (fderiv ℝ t x) d = 0 := by
    simpa only [t, x, d] using
      fderiv_sixNodeExternal_endpoint_apply_jointDirection w sigma 0 k
  have hresponse := fderiv_comp_prod_eq_of_second_tangent_zero
    hV hr ht hrx hdt hG hvertical
  have hmoveFn :
      sixNodeExternalReturnedMovingUpperNormalJoint lam eta =
        G ∘ (fun q : SixNodeExternalReturnPoint κ ↦ (V q, r q)) := by
    simpa only [G, V, r] using
      sixNodeExternalReturnedMovingUpperNormalJoint_eq_comp lam eta
  have hfixedFn :
      sixNodeExternalReturnedNormalJointEval lam eta =
        G ∘ (fun q : SixNodeExternalReturnPoint κ ↦ (V q, t q)) := by
    simpa only [G, V, t] using
      sixNodeExternalReturnedNormalJointEval_eq_comp lam eta
  rw [hmoveFn, hfixedFn]
  simpa only [x, d] using hresponse

end

end ProofProject
