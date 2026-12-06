module

public import ProofProject.FiveNodeCompletionExternalBarrier
public import ProofProject.SixNodeExternalFiniteMassSmoothBarrier

@[expose] public section


/-!
# Joint smooth finite-external continuation for the five-node normal

The exact one-coordinate Uvarov calculation lives at zero external mass.
This module supplies the joint `C¹` continuation in the moving five-node
core and all finite external squared masses.  Compactness can therefore turn
the strict zero-mass response signs into one common quantitative tube.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Moving five-node core together with all external squared masses. -/
abbrev FiveNodeExternalReturnPoint (κ : Type*) :=
  (Fin 5 → ℝ) × (κ → ℝ)

/-- The rescaled returned reciprocal normal as a joint function. -/
def fiveNodeExternalReturnedRescaledRegularNormalJoint
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) (C0 : ℝ)
    (p : FiveNodeExternalReturnPoint κ) : ℝ :=
  fiveNodeExternalReturnedRescaledRegularNormal
    lam eta p.1 C0 p.2

/-- The returned rescaled core as a joint function. -/
def fiveNodeExternalReturnedCoreRescaledJoint
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) (C0 : ℝ)
    (p : FiveNodeExternalReturnPoint κ) : Fin 5 → ℝ :=
  fiveNodeExternalReturnedCoreRescaled lam eta p.1 C0 p.2

/-- Linear inclusion of external variations into the joint space. -/
def fiveNodeExternalJointInclusion :
    (κ → ℝ) →L[ℝ] FiveNodeExternalReturnPoint κ :=
  (0 : (κ → ℝ) →L[ℝ] (Fin 5 → ℝ)).prod
    (ContinuousLinearMap.id ℝ (κ → ℝ))

/-- External-coordinate direction in the joint parameter space. -/
def fiveNodeExternalJointDirection (k : κ) :
    FiveNodeExternalReturnPoint κ :=
  fiveNodeExternalJointInclusion (Pi.single k 1)

/-- Exactly the four regularity clauses needed for joint smoothness: two
ambient cubic moment systems and the determinant/evaluation denominators of
the returned canonical regular normal. -/
def FiveNodeExternalReturnedJointRegular
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) (C0 : ℝ)
    (p : FiveNodeExternalReturnPoint κ) : Prop :=
  let lamA := fiveNodeExternalAmbientSpectrum lam eta
  let wA := fiveNodeExternalAmbientWeight p.1 p.2
  let rawA := threeStepUnnormalizedNextWeight lamA wA
  let v := fiveNodeExternalReturnedCoreRescaled lam eta p.1 C0 p.2
  (finiteMomentGram 3 lamA wA).det ≠ 0 ∧
    (finiteMomentGram 3 lamA rawA).det ≠ 0 ∧
    (finiteMomentGram 3 lam v).det ≠ 0 ∧
    ∀ i, (threeStepWeightPolynomial lam v).eval (lam i) ≠ 0

/-- The probability-preserving ambient insertion is jointly polynomial in
the moving core and external masses. -/
theorem contDiff_fiveNodeExternalAmbientWeight_joint :
    ContDiff ℝ ⊤
      (fun p : FiveNodeExternalReturnPoint κ ↦
        fiveNodeExternalAmbientWeight p.1 p.2) := by
  rw [contDiff_pi]
  intro x
  cases x with
  | inl i =>
      simp only [fiveNodeExternalAmbientWeight]
      fun_prop
  | inr k =>
      simp only [fiveNodeExternalAmbientWeight]
      fun_prop

/-- Joint smoothness of the rescaled unnormalized returned core. -/
theorem contDiffAt_fiveNodeExternalReturnedCoreRescaledJoint
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) (C0 : ℝ)
    {p : FiveNodeExternalReturnPoint κ}
    (hregular : FiveNodeExternalReturnedJointRegular lam eta C0 p) :
    ContDiffAt ℝ ⊤
      (fiveNodeExternalReturnedCoreRescaledJoint lam eta C0) p := by
  let lamA := fiveNodeExternalAmbientSpectrum lam eta
  let weightA : FiveNodeExternalReturnPoint κ →
      Sum (Fin 5) κ → ℝ := fun q ↦
    fiveNodeExternalAmbientWeight q.1 q.2
  let shapeA : (Sum (Fin 5) κ → ℝ) → Sum (Fin 5) κ → ℝ :=
    threeStepUnnormalizedReturnShape lamA
  have hweight : ContDiffAt ℝ ⊤ weightA p :=
    contDiff_fiveNodeExternalAmbientWeight_joint.contDiffAt
  have hshape : ContDiffAt ℝ ⊤ shapeA (weightA p) :=
    contDiffAt_threeStepUnnormalizedReturnShape lamA
      hregular.1 hregular.2.1
  have hreturned : ContDiffAt ℝ ⊤ (shapeA ∘ weightA) p :=
    hshape.comp p hweight
  rw [contDiffAt_pi]
  intro i
  have hi : ContDiffAt ℝ ⊤
      (fun q : FiveNodeExternalReturnPoint κ ↦
        shapeA (weightA q) (Sum.inl i)) p := by
    simpa only [Function.comp_apply, Function.comp_def] using
      (contDiffAt_apply ℝ (fun _ ↦ ℝ) (Sum.inl i) (shapeA (weightA p))).comp p
        hreturned
  change ContDiffAt ℝ ⊤
    (fun q : FiveNodeExternalReturnPoint κ ↦
      (C0 ^ 2)⁻¹ * shapeA (weightA q) (Sum.inl i)) p
  exact contDiffAt_const.mul hi

/-- Joint smoothness of the actual rescaled returned regular normal. -/
theorem contDiffAt_fiveNodeExternalReturnedRescaledRegularNormalJoint
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) (C0 : ℝ)
    {p : FiveNodeExternalReturnPoint κ}
    (hregular : FiveNodeExternalReturnedJointRegular lam eta C0 p) :
    ContDiffAt ℝ ⊤
      (fiveNodeExternalReturnedRescaledRegularNormalJoint
        lam eta C0) p := by
  let v := fiveNodeExternalReturnedCoreRescaled lam eta p.1 C0 p.2
  have hchart : ContDiffAt ℝ ⊤
      (fiveNodeExternalReturnedCoreRescaledJoint lam eta C0) p :=
    contDiffAt_fiveNodeExternalReturnedCoreRescaledJoint
      lam eta C0 hregular
  change ContDiffAt ℝ ⊤
    (fiveNodeCanonicalRegularNormal lam ∘
      fiveNodeExternalReturnedCoreRescaledJoint lam eta C0) p
  exact (contDiffAt_fiveNodeCanonicalRegularNormal
    hregular.2.2.1 hregular.2.2.2).comp p hchart

/-- Fixed-core smoothness used directly by the coordinate box theorem. -/
theorem contDiffAt_fiveNodeExternalReturnedRescaledRegularNormal_of_jointRegular
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) (w : Fin 5 → ℝ)
    (C0 : ℝ) {E : κ → ℝ}
    (hregular : FiveNodeExternalReturnedJointRegular
      lam eta C0 (w, E)) :
    ContDiffAt ℝ ⊤
      (fiveNodeExternalReturnedRescaledRegularNormal lam eta w C0) E := by
  let inclusion : (κ → ℝ) → FiveNodeExternalReturnPoint κ :=
    fun Z ↦ (w, Z)
  have hinclusion : ContDiffAt ℝ ⊤ inclusion E := by fun_prop
  change ContDiffAt ℝ ⊤
    (fiveNodeExternalReturnedRescaledRegularNormalJoint lam eta C0 ∘
      inclusion) E
  exact (contDiffAt_fiveNodeExternalReturnedRescaledRegularNormalJoint
    lam eta C0 hregular).comp E hinclusion

/-- Every joint external-coordinate partial is continuous on a common open
regular set. -/
theorem continuousOn_fiveNodeExternalReturnedRescaledRegularNormalJoint_fderiv_apply
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) (C0 : ℝ)
    {U : Set (FiveNodeExternalReturnPoint κ)}
    (hregular : ∀ p ∈ U,
      FiveNodeExternalReturnedJointRegular lam eta C0 p) (k : κ) :
    ContinuousOn
      (fun p ↦
        (fderiv ℝ
          (fiveNodeExternalReturnedRescaledRegularNormalJoint
            lam eta C0) p) (fiveNodeExternalJointDirection k)) U := by
  intro p hp
  have hC :=
    contDiffAt_fiveNodeExternalReturnedRescaledRegularNormalJoint
      lam eta C0 (hregular p hp)
  exact (hC.continuousAt_fderiv (by simp)).clm_apply
    (by fun_prop : ContinuousAt
      (fun _ : FiveNodeExternalReturnPoint κ ↦
        fiveNodeExternalJointDirection k) p)
    |>.continuousWithinAt

/-- At arbitrary finite external background, a joint external partial is
exactly the corresponding partial of the fixed-core slice. -/
theorem fderiv_fiveNodeExternalReturnedRescaledRegularNormalJoint_apply_external_eq_fixed
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) (C0 : ℝ)
    (w : Fin 5 → ℝ) (E : κ → ℝ)
    (hregular : FiveNodeExternalReturnedJointRegular
      lam eta C0 (w, E)) (k : κ) :
    (fderiv ℝ
      (fiveNodeExternalReturnedRescaledRegularNormalJoint lam eta C0)
        (w, E)) (fiveNodeExternalJointDirection k) =
      (fderiv ℝ
        (fiveNodeExternalReturnedRescaledRegularNormal lam eta w C0) E)
          (Pi.single k 1) := by
  let embed : (κ → ℝ) → FiveNodeExternalReturnPoint κ :=
    fun Z ↦ (w, id Z)
  have hembed : HasFDerivAt embed fiveNodeExternalJointInclusion E := by
    simpa only [embed, fiveNodeExternalJointInclusion] using
      ((hasFDerivAt_const (x := E) w).prodMk (hasFDerivAt_id E))
  have hjoint : DifferentiableAt ℝ
      (fiveNodeExternalReturnedRescaledRegularNormalJoint lam eta C0)
        (w, E) :=
    (contDiffAt_fiveNodeExternalReturnedRescaledRegularNormalJoint
      lam eta C0 hregular).differentiableAt (by simp)
  have hchain : HasFDerivAt
      (fiveNodeExternalReturnedRescaledRegularNormalJoint lam eta C0 ∘
        embed)
      ((fderiv ℝ
        (fiveNodeExternalReturnedRescaledRegularNormalJoint lam eta C0)
          (w, E)).comp fiveNodeExternalJointInclusion) E :=
    hjoint.hasFDerivAt.comp E hembed
  have hfixed : DifferentiableAt ℝ
      (fiveNodeExternalReturnedRescaledRegularNormal lam eta w C0) E :=
    (contDiffAt_fiveNodeExternalReturnedRescaledRegularNormal_of_jointRegular
      lam eta w C0 hregular).differentiableAt (by simp)
  have heq :
      fiveNodeExternalReturnedRescaledRegularNormal lam eta w C0 =
        fiveNodeExternalReturnedRescaledRegularNormalJoint lam eta C0 ∘
          embed := by
    rfl
  have hchainFixed : HasFDerivAt
      (fiveNodeExternalReturnedRescaledRegularNormal lam eta w C0)
      ((fderiv ℝ
        (fiveNodeExternalReturnedRescaledRegularNormalJoint lam eta C0)
          (w, E)).comp fiveNodeExternalJointInclusion) E := by
    rw [heq]
    exact hchain
  have hlinear := hchainFixed.unique hfixed.hasFDerivAt
  have happ := congrArg (fun L : (κ → ℝ) →L[ℝ] ℝ ↦
    L (Pi.single k 1)) hlinear
  simpa only [ContinuousLinearMap.comp_apply,
    fiveNodeExternalJointDirection] using happ

/-- At a zero-external-mass fixed point, the joint external partial is the
actual Uvarov coefficient. -/
theorem fderiv_fiveNodeExternalReturnedRescaledRegularNormalJoint_zero_apply_external
    {lam w : Fin 5 → ℝ} (eta : κ → ℝ) (C0 : ℝ) (k : κ)
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hC0 : C0 ≠ 0)
    (hdetQ : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (heval : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) ≠ 0)
    (hsum : ∑ i : Fin 5, fiveNodeNodalWeight lam i /
        (threeStepWeightPolynomial lam w).eval (lam i) = 0)
    (hproduct : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hregularZero : FiveNodeExternalReturnedJointRegular
      lam eta C0 (w, 0)) :
    (fderiv ℝ
      (fiveNodeExternalReturnedRescaledRegularNormalJoint lam eta C0)
        (w, 0)) (fiveNodeExternalJointDirection k) =
      fiveNodeActualExternalReturnedNormalCoefficient lam eta w C0 k := by
  let F := fiveNodeExternalReturnedRescaledRegularNormalJoint lam eta C0
  have hF : DifferentiableAt ℝ F (w, 0) :=
    (contDiffAt_fiveNodeExternalReturnedRescaledRegularNormalJoint
      lam eta C0 hregularZero).differentiableAt (by simp)
  let line : ℝ → FiveNodeExternalReturnPoint κ := fun s ↦
    (w, fiveNodeExternalSingleMass k s)
  have hline : HasDerivAt line (fiveNodeExternalJointDirection k) 0 := by
    change HasDerivAt line (0, Pi.single k 1) 0
    have hleft : HasDerivAt (fun _ : ℝ ↦ w) 0 0 :=
      hasDerivAt_const (x := (0 : ℝ)) w
    have hright : HasDerivAt (fiveNodeExternalSingleMass k)
        (Pi.single k 1) 0 := by
      apply hasDerivAt_pi.2
      intro j
      by_cases hj : j = k
      · subst j
        simpa [fiveNodeExternalSingleMass, Pi.single_apply] using
          hasDerivAt_id' (0 : ℝ)
      · simpa [fiveNodeExternalSingleMass, Pi.single_apply, hj] using
          (hasDerivAt_const (x := (0 : ℝ)) (0 : ℝ))
    simpa [line] using hleft.prodMk hright
  have hchain : HasDerivAt (F ∘ line)
      ((fderiv ℝ F (w, 0)) (fiveNodeExternalJointDirection k)) 0 :=
    hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by
      apply Prod.ext
      · rfl
      · funext j
        simp [line, fiveNodeExternalSingleMass])
  have huvarov :=
    hasDerivAt_fiveNodeExternalReturnedRescaledRegularNormal_singleMass_coefficient
      (lam := lam) (w := w) (eta := eta) (C0 := C0) k
      hlam hw hC0 hdetQ heval hsum hproduct
  have hfun : F ∘ line = fun s ↦
      fiveNodeExternalReturnedRescaledRegularNormal
        lam eta w C0 (fiveNodeExternalSingleMass k s) := by
    rfl
  rw [hfun] at hchain
  exact hchain.unique huvarov

end

end ProofProject
