module

public import ProofProject.SixNodeSignedEndpointNestedPackDerivatives
public import ProofProject.SmoothNestedHadamardFaceEven

@[expose] public section


/-!
# Reflected regular collision jets from quotient geometry

The two endpoint orientations are instances of the same face-and-reflection
Hadamard theorem. This module transports that theorem into the moving-normal collision chart. Thus collision promotion needs
only four geometric statements about each outer quotient: corner vanishing,
the opposite-normal first jet, deleted-support-face vanishing, and signed
amplitude evenness.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 3000000

/-! ## Lower orientation -/

/-- Lower collision side jet obtained from the four exact quotient-level
geometric properties. -/
theorem exists_sixNodeSignedEndpointLowerCollisionSideJet_of_face_even
    {q : SixNodeSignedEndpointParameterizedTarget → ℝ}
    {target₀ : SixNodeSignedEndpointParameterizedTarget}
    (hamplitude₀ : target₀.1 = 0)
    (hnormal₀ : target₀.2.2 = 0)
    (hq : ContDiffAt ℝ 4 q target₀)
    (hcorner : ∀ᶠ ry in nhds
        (sixNodeSignedEndpointNestedCollisionBase target₀, 0),
      q (sixNodeSignedEndpointLowerNestedPack ((ry, 0), 0)) = 0)
    (hoppositeLinear : ∀ᶠ ry in nhds
        (sixNodeSignedEndpointNestedCollisionBase target₀, 0),
      fderiv ℝ
        (fun p : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
          q (sixNodeSignedEndpointLowerNestedPack (p, 0)))
        (ry, 0) (0, 1) = 0)
    (hoppositeFace : ∀ᶠ rs in nhds
        (sixNodeSignedEndpointNestedCollisionBase target₀, 0),
      q (sixNodeSignedEndpointLowerNestedPack
        (((rs.1, 0), rs.2), 0)) = 0)
    (hamplitudeEven :
      (fun p : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
        q (sixNodeSignedEndpointLowerNestedPack
          (((p.1.1, -p.1.2), p.2), 0))) =ᶠ[
            nhds ((sixNodeSignedEndpointNestedCollisionBase target₀, 0), 0)]
      (fun p : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
        q (sixNodeSignedEndpointLowerNestedPack
          (((p.1.1, p.1.2), p.2), 0)))) :
    ∃ jet : SixNodeSignedEndpointCollisionSideJet
        q sixNodeSignedEndpointLowerCollisionPack
          (sixNodeSignedEndpointCollisionPassiveBase target₀) 0 1,
      jet.principal =
        (fderiv ℝ q target₀)
          (((0, 0), (0, ![1, 0])) :
            SixNodeSignedEndpointParameterizedTarget) := by
  let r₀ := sixNodeSignedEndpointNestedCollisionBase target₀
  let nestedBase : SixNodeSignedEndpointNestedCollisionPoint :=
    (((r₀, 0), 0), 0)
  let p₀ := sixNodeSignedEndpointCollisionPassiveBase target₀
  let f : SixNodeSignedEndpointNestedCollisionPoint → ℝ :=
    fun p ↦ q (sixNodeSignedEndpointLowerNestedPack p)
  have hpack : ContDiff ℝ 4 sixNodeSignedEndpointLowerNestedPack := by
    have hamp : ContDiff ℝ 4
        (fun p : SixNodeSignedEndpointNestedCollisionPoint ↦
          (p.1.1.1.1, p.1.1.2)) := by
      fun_prop
    have henergy : ContDiff ℝ 4
        (fun p : SixNodeSignedEndpointNestedCollisionPoint ↦
          p.1.1.1.2) := by
      fun_prop
    have hnormal : ContDiff ℝ 4
        (fun p : SixNodeSignedEndpointNestedCollisionPoint ↦
          ![p.2, p.1.2]) := by
      let n₀ : SixNodeSignedEndpointNestedCollisionPoint →
          (Fin 2 → ℝ) := fun p ↦ Pi.single 0 p.2
      let n₁ : SixNodeSignedEndpointNestedCollisionPoint →
          (Fin 2 → ℝ) := fun p ↦ Pi.single 1 p.1.2
      have hn₀ : ContDiff ℝ 4 n₀ := by
        exact (ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
          (by fun_prop)
      have hn₁ : ContDiff ℝ 4 n₁ := by
        exact (ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
          (by fun_prop)
      have heq : (fun p : SixNodeSignedEndpointNestedCollisionPoint ↦
          ![p.2, p.1.2]) = n₀ + n₁ := by
        funext p i
        fin_cases i <;> simp [n₀, n₁, Pi.single_apply]
      rw [heq]
      exact hn₀.add hn₁
    exact hamp.prodMk (henergy.prodMk hnormal)
  have hpackBase : sixNodeSignedEndpointLowerNestedPack nestedBase = target₀ := by
    have hz0 : target₀.2.2 0 = 0 := congrFun hnormal₀ 0
    have hz1 : target₀.2.2 1 = 0 := congrFun hnormal₀ 1
    apply Prod.ext
    · change (0 : ℝ × ℝ) = target₀.1
      exact hamplitude₀.symm
    apply Prod.ext
    · rfl
    funext i
    fin_cases i
    · simpa [sixNodeSignedEndpointLowerNestedPack] using hz0.symm
    · simpa [sixNodeSignedEndpointLowerNestedPack] using hz1.symm
  have hf : ContDiffAt ℝ 4 f nestedBase := by
    have houter : ContDiffAt ℝ 4 q
        (sixNodeSignedEndpointLowerNestedPack nestedBase) := by
      rw [hpackBase]
      exact hq
    exact houter.comp nestedBase hpack.contDiffAt
  obtain ⟨Ln, Cn, hLn, hCn, hdecomp, hLnBase, hCnFace, hCnEven⟩ :=
    exists_contDiffAt_primary_linear_opposite_sq_decomposition_face_even
      (f := f) (r₀ := r₀) hf hcorner hoppositeLinear
        hoppositeFace hamplitudeEven
  let toNested : SixNodeSignedEndpointCollisionPassive × ℝ →
      SixNodeSignedEndpointNestedCollisionPoint :=
    fun p ↦ sixNodeSignedEndpointLowerNestedUnpack
      (sixNodeSignedEndpointLowerCollisionPack p)
  let L := fun p ↦ Ln (toNested p)
  let C := fun p ↦ Cn (toNested p)
  have htoNested : ContDiff ℝ 2 toNested := by
    dsimp [toNested, sixNodeSignedEndpointLowerNestedUnpack,
      sixNodeSignedEndpointLowerCollisionPack]
    fun_prop
  have htoNestedBase : toNested (p₀, 0) = nestedBase := by
    have hy : target₀.1.2 = 0 := congrArg Prod.snd hamplitude₀
    have hz0 : target₀.2.2 0 = 0 := congrFun hnormal₀ 0
    have hz1 : target₀.2.2 1 = 0 := congrFun hnormal₀ 1
    simp [toNested, p₀, r₀, nestedBase,
      sixNodeSignedEndpointCollisionPassiveBase,
      sixNodeSignedEndpointLowerNestedUnpack,
      sixNodeSignedEndpointLowerCollisionPack, hy, hz0, hz1] <;> rfl
  have hL : ContDiffAt ℝ 2 L (p₀, 0) := by
    have houter : ContDiffAt ℝ 2 Ln (toNested (p₀, 0)) := by
      rw [htoNestedBase]
      exact hLn
    exact houter.comp (p₀, 0) htoNested.contDiffAt
  have hC : ContDiffAt ℝ 2 C (p₀, 0) := by
    have houter : ContDiffAt ℝ 2 Cn (toNested (p₀, 0)) := by
      rw [htoNestedBase]
      exact hCn
    exact houter.comp (p₀, 0) htoNested.contDiffAt
  have htoNestedT : Tendsto toNested (nhds (p₀, 0)) (nhds nestedBase) := by
    rw [← htoNestedBase]
    exact htoNested.continuous.continuousAt.tendsto
  have hdecomp' := htoNestedT.eventually hdecomp
  have hCnEven' := htoNestedT.eventually hCnEven
  let faceToNested : SixNodeSignedEndpointCollisionPassive →
      SixNodeSignedEndpointNestedCollisionPoint := fun p ↦ toNested (p, 0)
  have hfaceToNested : ContinuousAt faceToNested p₀ := by
    dsimp [faceToNested, toNested,
      sixNodeSignedEndpointLowerNestedUnpack,
      sixNodeSignedEndpointLowerCollisionPack]
    fun_prop
  have hfaceToNestedBase : faceToNested p₀ = nestedBase := by
    change toNested (p₀, 0) = nestedBase
    exact htoNestedBase
  have hCnFace' : ∀ᶠ p in nhds p₀, C (p, 0) = 0 := by
    have ht : Tendsto faceToNested (nhds p₀) (nhds nestedBase) := by
      rw [← hfaceToNestedBase]
      exact hfaceToNested.tendsto
    have hpull := ht.eventually hCnFace
    filter_upwards [hpull] with p hp
    simpa [C, faceToNested, toNested,
      sixNodeSignedEndpointLowerNestedUnpack,
      sixNodeSignedEndpointLowerCollisionPack] using hp
  have hCnEven'':
      (fun p : SixNodeSignedEndpointCollisionPassive × ℝ ↦
        C (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] C := by
    filter_upwards [hCnEven'] with p hp
    simpa [C, toNested,
      sixNodeSignedEndpointLowerNestedUnpack,
      sixNodeSignedEndpointLowerCollisionPack] using hp
  let d : SixNodeSignedEndpointCollisionRegularDecomposition
      q sixNodeSignedEndpointLowerCollisionPack p₀ 0 1 := {
    principal := fderiv ℝ f nestedBase (0, 1)
    L := L
    C := C
    L_contDiffAt := hL
    C_contDiffAt := hC
    decomposition := by
      filter_upwards [hdecomp'] with p hp
      have hv : ![p.1.2.2 0, p.1.2.2 1] = p.1.2.2 := by
        funext i
        fin_cases i <;> rfl
      simpa [f, L, C, toNested,
        sixNodeSignedEndpointLowerNestedUnpack,
        sixNodeSignedEndpointLowerCollisionPack,
        sixNodeSignedEndpointLowerNestedPack, hv] using hp
    L_base := by
      change Ln (toNested (p₀, 0)) = _
      rw [htoNestedBase]
      exact hLnBase }
  refine ⟨d.toSideJet hCnFace' hCnEven'', ?_⟩
  change (fderiv ℝ f nestedBase) (0, 1) = _
  rw [show f = fun p ↦ q (sixNodeSignedEndpointLowerNestedPack p) by rfl,
    fderiv_comp_sixNodeSignedEndpointLowerNestedPack_apply_primary]
  · rw [hpackBase]
  · have hqAt : ContDiffAt ℝ 1 q
        (sixNodeSignedEndpointLowerNestedPack nestedBase) := by
      rw [hpackBase]
      exact hq.of_le (by norm_num)
    exact hqAt.differentiableAt (by norm_num)

/-! ## Reflected upper orientation -/

/-- Upper collision side jet, obtained by the same theorem after reflecting
the amplitude and normal labels. -/
theorem exists_sixNodeSignedEndpointUpperCollisionSideJet_of_face_even
    {q : SixNodeSignedEndpointParameterizedTarget → ℝ}
    {target₀ : SixNodeSignedEndpointParameterizedTarget}
    (hamplitude₀ : target₀.1 = 0)
    (hnormal₀ : target₀.2.2 = 0)
    (hq : ContDiffAt ℝ 4 q target₀)
    (hcorner : ∀ᶠ ry in nhds
        (sixNodeSignedEndpointNestedCollisionBase target₀, 0),
      q (sixNodeSignedEndpointUpperNestedPack ((ry, 0), 0)) = 0)
    (hoppositeLinear : ∀ᶠ ry in nhds
        (sixNodeSignedEndpointNestedCollisionBase target₀, 0),
      fderiv ℝ
        (fun p : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
          q (sixNodeSignedEndpointUpperNestedPack (p, 0)))
        (ry, 0) (0, 1) = 0)
    (hoppositeFace : ∀ᶠ rs in nhds
        (sixNodeSignedEndpointNestedCollisionBase target₀, 0),
      q (sixNodeSignedEndpointUpperNestedPack
        (((rs.1, 0), rs.2), 0)) = 0)
    (hamplitudeEven :
      (fun p : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
        q (sixNodeSignedEndpointUpperNestedPack
          (((p.1.1, -p.1.2), p.2), 0))) =ᶠ[
            nhds ((sixNodeSignedEndpointNestedCollisionBase target₀, 0), 0)]
      (fun p : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
        q (sixNodeSignedEndpointUpperNestedPack
          (((p.1.1, p.1.2), p.2), 0)))) :
    ∃ jet : SixNodeSignedEndpointCollisionSideJet
        q sixNodeSignedEndpointUpperCollisionPack
          (sixNodeSignedEndpointCollisionPassiveBase target₀) 1 0,
      jet.principal =
        (fderiv ℝ q target₀)
          (((0, 0), (0, ![0, 1])) :
            SixNodeSignedEndpointParameterizedTarget) := by
  let r₀ := sixNodeSignedEndpointNestedCollisionBase target₀
  let nestedBase : SixNodeSignedEndpointNestedCollisionPoint :=
    (((r₀, 0), 0), 0)
  let p₀ := sixNodeSignedEndpointCollisionPassiveBase target₀
  let f : SixNodeSignedEndpointNestedCollisionPoint → ℝ :=
    fun p ↦ q (sixNodeSignedEndpointUpperNestedPack p)
  have hpack : ContDiff ℝ 4 sixNodeSignedEndpointUpperNestedPack := by
    have hamp : ContDiff ℝ 4
        (fun p : SixNodeSignedEndpointNestedCollisionPoint ↦
          (p.1.1.2, p.1.1.1.1)) := by
      fun_prop
    have henergy : ContDiff ℝ 4
        (fun p : SixNodeSignedEndpointNestedCollisionPoint ↦
          p.1.1.1.2) := by
      fun_prop
    have hnormal : ContDiff ℝ 4
        (fun p : SixNodeSignedEndpointNestedCollisionPoint ↦
          ![p.1.2, p.2]) := by
      let n₀ : SixNodeSignedEndpointNestedCollisionPoint →
          (Fin 2 → ℝ) := fun p ↦ Pi.single 0 p.1.2
      let n₁ : SixNodeSignedEndpointNestedCollisionPoint →
          (Fin 2 → ℝ) := fun p ↦ Pi.single 1 p.2
      have hn₀ : ContDiff ℝ 4 n₀ := by
        exact (ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
          (by fun_prop)
      have hn₁ : ContDiff ℝ 4 n₁ := by
        exact (ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
          (by fun_prop)
      have heq : (fun p : SixNodeSignedEndpointNestedCollisionPoint ↦
          ![p.1.2, p.2]) = n₀ + n₁ := by
        funext p i
        fin_cases i <;> simp [n₀, n₁, Pi.single_apply]
      rw [heq]
      exact hn₀.add hn₁
    exact hamp.prodMk (henergy.prodMk hnormal)
  have hpackBase : sixNodeSignedEndpointUpperNestedPack nestedBase = target₀ := by
    have hz0 : target₀.2.2 0 = 0 := congrFun hnormal₀ 0
    have hz1 : target₀.2.2 1 = 0 := congrFun hnormal₀ 1
    apply Prod.ext
    · change (0 : ℝ × ℝ) = target₀.1
      exact hamplitude₀.symm
    apply Prod.ext
    · rfl
    funext i
    fin_cases i
    · simpa [sixNodeSignedEndpointUpperNestedPack] using hz0.symm
    · simpa [sixNodeSignedEndpointUpperNestedPack] using hz1.symm
  have hf : ContDiffAt ℝ 4 f nestedBase := by
    have houter : ContDiffAt ℝ 4 q
        (sixNodeSignedEndpointUpperNestedPack nestedBase) := by
      rw [hpackBase]
      exact hq
    exact houter.comp nestedBase hpack.contDiffAt
  obtain ⟨Ln, Cn, hLn, hCn, hdecomp, hLnBase, hCnFace, hCnEven⟩ :=
    exists_contDiffAt_primary_linear_opposite_sq_decomposition_face_even
      (f := f) (r₀ := r₀) hf hcorner hoppositeLinear
        hoppositeFace hamplitudeEven
  let toNested : SixNodeSignedEndpointCollisionPassive × ℝ →
      SixNodeSignedEndpointNestedCollisionPoint :=
    fun p ↦ sixNodeSignedEndpointUpperNestedUnpack
      (sixNodeSignedEndpointUpperCollisionPack p)
  let L := fun p ↦ Ln (toNested p)
  let C := fun p ↦ Cn (toNested p)
  have htoNested : ContDiff ℝ 2 toNested := by
    dsimp [toNested, sixNodeSignedEndpointUpperNestedUnpack,
      sixNodeSignedEndpointUpperCollisionPack]
    fun_prop
  have htoNestedBase : toNested (p₀, 0) = nestedBase := by
    have hx : target₀.1.1 = 0 := congrArg Prod.fst hamplitude₀
    have hz0 : target₀.2.2 0 = 0 := congrFun hnormal₀ 0
    have hz1 : target₀.2.2 1 = 0 := congrFun hnormal₀ 1
    simp [toNested, p₀, r₀, nestedBase,
      sixNodeSignedEndpointCollisionPassiveBase,
      sixNodeSignedEndpointUpperNestedUnpack,
      sixNodeSignedEndpointUpperCollisionPack, hx, hz0, hz1] <;> rfl
  have hL : ContDiffAt ℝ 2 L (p₀, 0) := by
    have houter : ContDiffAt ℝ 2 Ln (toNested (p₀, 0)) := by
      rw [htoNestedBase]
      exact hLn
    exact houter.comp (p₀, 0) htoNested.contDiffAt
  have hC : ContDiffAt ℝ 2 C (p₀, 0) := by
    have houter : ContDiffAt ℝ 2 Cn (toNested (p₀, 0)) := by
      rw [htoNestedBase]
      exact hCn
    exact houter.comp (p₀, 0) htoNested.contDiffAt
  have htoNestedT : Tendsto toNested (nhds (p₀, 0)) (nhds nestedBase) := by
    rw [← htoNestedBase]
    exact htoNested.continuous.continuousAt.tendsto
  have hdecomp' := htoNestedT.eventually hdecomp
  have hCnEven' := htoNestedT.eventually hCnEven
  let faceToNested : SixNodeSignedEndpointCollisionPassive →
      SixNodeSignedEndpointNestedCollisionPoint := fun p ↦ toNested (p, 0)
  have hfaceToNested : ContinuousAt faceToNested p₀ := by
    dsimp [faceToNested, toNested,
      sixNodeSignedEndpointUpperNestedUnpack,
      sixNodeSignedEndpointUpperCollisionPack]
    fun_prop
  have hfaceToNestedBase : faceToNested p₀ = nestedBase := by
    change toNested (p₀, 0) = nestedBase
    exact htoNestedBase
  have hCnFace' : ∀ᶠ p in nhds p₀, C (p, 0) = 0 := by
    have ht : Tendsto faceToNested (nhds p₀) (nhds nestedBase) := by
      rw [← hfaceToNestedBase]
      exact hfaceToNested.tendsto
    have hpull := ht.eventually hCnFace
    filter_upwards [hpull] with p hp
    simpa [C, faceToNested, toNested,
      sixNodeSignedEndpointUpperNestedUnpack,
      sixNodeSignedEndpointUpperCollisionPack] using hp
  have hCnEven'':
      (fun p : SixNodeSignedEndpointCollisionPassive × ℝ ↦
        C (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] C := by
    filter_upwards [hCnEven'] with p hp
    simpa [C, toNested,
      sixNodeSignedEndpointUpperNestedUnpack,
      sixNodeSignedEndpointUpperCollisionPack] using hp
  let d : SixNodeSignedEndpointCollisionRegularDecomposition
      q sixNodeSignedEndpointUpperCollisionPack p₀ 1 0 := {
    principal := fderiv ℝ f nestedBase (0, 1)
    L := L
    C := C
    L_contDiffAt := hL
    C_contDiffAt := hC
    decomposition := by
      filter_upwards [hdecomp'] with p hp
      have hv : ![p.1.2.2 0, p.1.2.2 1] = p.1.2.2 := by
        funext i
        fin_cases i <;> rfl
      simpa [f, L, C, toNested,
        sixNodeSignedEndpointUpperNestedUnpack,
        sixNodeSignedEndpointUpperCollisionPack,
        sixNodeSignedEndpointUpperNestedPack, hv] using hp
    L_base := by
      change Ln (toNested (p₀, 0)) = _
      rw [htoNestedBase]
      exact hLnBase }
  refine ⟨d.toSideJet hCnFace' hCnEven'', ?_⟩
  change (fderiv ℝ f nestedBase) (0, 1) = _
  rw [show f = fun p ↦ q (sixNodeSignedEndpointUpperNestedPack p) by rfl,
    fderiv_comp_sixNodeSignedEndpointUpperNestedPack_apply_primary]
  · rw [hpackBase]
  · have hqAt : ContDiffAt ℝ 1 q
        (sixNodeSignedEndpointUpperNestedPack nestedBase) := by
      rw [hpackBase]
      exact hq.of_le (by norm_num)
    exact hqAt.differentiableAt (by norm_num)

end

end ProofProject
