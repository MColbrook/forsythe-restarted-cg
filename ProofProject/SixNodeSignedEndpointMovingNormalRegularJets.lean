module

public import ProofProject.SixNodeSignedEndpointMovingNormalColon
public import ProofProject.SmoothNestedHadamardDivision

@[expose] public section


/-!
# Regular collision decompositions for the two moving-normal quotients

The lower and upper collision arguments are the same nested Hadamard
division after a coordinate permutation.  This file performs that common
division and transports its `C²` coefficients back to the collision chart.
The support-face vanishing and signed-amplitude evenness of the final
opposite-normal coefficient are exposed as the only additional
inputs needed to obtain `SixNodeSignedEndpointCollisionSideJet`.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 3000000

/-- The passive remainder in the canonical nested order: primary signed
amplitude and energy coordinate. -/
abbrev SixNodeSignedEndpointNestedRemainder := ℝ × ℝ

/-- Canonical nested order `(((primaryAmplitude,H),oppositeAmplitude),
oppositeNormal),primaryNormal`. -/
abbrev SixNodeSignedEndpointNestedCollisionPoint :=
  (((SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ) × ℝ)

/-- Lower orientation of the canonical nested collision point. -/
def sixNodeSignedEndpointLowerNestedPack
    (p : SixNodeSignedEndpointNestedCollisionPoint) :
    SixNodeSignedEndpointParameterizedTarget :=
  ((p.1.1.1.1, p.1.1.2),
    (p.1.1.1.2, ![p.2, p.1.2]))

/-- Inverse of the lower nested orientation. -/
def sixNodeSignedEndpointLowerNestedUnpack
    (t : SixNodeSignedEndpointParameterizedTarget) :
    SixNodeSignedEndpointNestedCollisionPoint :=
  ((((t.1.1, t.2.1), t.1.2), t.2.2 1), t.2.2 0)

/-- Reflected upper orientation. -/
def sixNodeSignedEndpointUpperNestedPack
    (p : SixNodeSignedEndpointNestedCollisionPoint) :
    SixNodeSignedEndpointParameterizedTarget :=
  ((p.1.1.2, p.1.1.1.1),
    (p.1.1.1.2, ![p.1.2, p.2]))

/-- Inverse of the upper nested orientation. -/
def sixNodeSignedEndpointUpperNestedUnpack
    (t : SixNodeSignedEndpointParameterizedTarget) :
    SixNodeSignedEndpointNestedCollisionPoint :=
  ((((t.1.2, t.2.1), t.1.1), t.2.2 0), t.2.2 1)

@[simp] theorem sixNodeSignedEndpointLowerNestedPack_unpack
    (t : SixNodeSignedEndpointParameterizedTarget) :
    sixNodeSignedEndpointLowerNestedPack
        (sixNodeSignedEndpointLowerNestedUnpack t) = t := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  funext i
  fin_cases i <;> rfl

@[simp] theorem sixNodeSignedEndpointLowerNestedUnpack_pack
    (p : SixNodeSignedEndpointNestedCollisionPoint) :
    sixNodeSignedEndpointLowerNestedUnpack
        (sixNodeSignedEndpointLowerNestedPack p) = p := by
  rfl

@[simp] theorem sixNodeSignedEndpointUpperNestedPack_unpack
    (t : SixNodeSignedEndpointParameterizedTarget) :
    sixNodeSignedEndpointUpperNestedPack
        (sixNodeSignedEndpointUpperNestedUnpack t) = t := by
  apply Prod.ext
  · rfl
  apply Prod.ext
  · rfl
  funext i
  fin_cases i <;> rfl

@[simp] theorem sixNodeSignedEndpointUpperNestedUnpack_pack
    (p : SixNodeSignedEndpointNestedCollisionPoint) :
    sixNodeSignedEndpointUpperNestedUnpack
        (sixNodeSignedEndpointUpperNestedPack p) = p := by
  rfl

/-- The base point in canonical nested order. -/
def sixNodeSignedEndpointNestedCollisionBase
    (target₀ : SixNodeSignedEndpointParameterizedTarget) :
    SixNodeSignedEndpointNestedRemainder :=
  (0, target₀.2.1)

/-- The output of the common nested division before the last
signed-amplitude promotion. -/
structure SixNodeSignedEndpointCollisionRegularDecomposition
    (q : SixNodeSignedEndpointParameterizedTarget → ℝ)
    (pack : SixNodeSignedEndpointCollisionPassive × ℝ →
      SixNodeSignedEndpointParameterizedTarget)
    (p₀ : SixNodeSignedEndpointCollisionPassive)
    (primary opposite : Fin 2) where
  principal : ℝ
  L : SixNodeSignedEndpointCollisionPassive × ℝ → ℝ
  C : SixNodeSignedEndpointCollisionPassive × ℝ → ℝ
  L_contDiffAt : ContDiffAt ℝ 2 L (p₀, 0)
  C_contDiffAt : ContDiffAt ℝ 2 C (p₀, 0)
  decomposition : ∀ᶠ p in nhds (p₀, 0),
    q (pack p) = p.1.2.2 primary * L p +
      p.1.2.2 opposite ^ 2 * C p
  L_base : L (p₀, 0) = principal

/-- Support-face vanishing and evenness are exactly the two remaining
properties needed to turn a regular decomposition into the existing side
jet, with the superfluous mixed Taylor coefficients chosen to be zero. -/
noncomputable def SixNodeSignedEndpointCollisionRegularDecomposition.toSideJet
    {q : SixNodeSignedEndpointParameterizedTarget → ℝ}
    {pack : SixNodeSignedEndpointCollisionPassive × ℝ →
      SixNodeSignedEndpointParameterizedTarget}
    {p₀ : SixNodeSignedEndpointCollisionPassive}
    {primary opposite : Fin 2}
    (d : SixNodeSignedEndpointCollisionRegularDecomposition
      q pack p₀ primary opposite)
    (hface : ∀ᶠ p in nhds p₀, d.C (p, 0) = 0)
    (heven : (fun p : SixNodeSignedEndpointCollisionPassive × ℝ ↦
      d.C (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] d.C) :
    SixNodeSignedEndpointCollisionSideJet
      q pack p₀ primary opposite := by
  refine {
    principal := d.principal
    L := d.L
    A₂ := 0
    B₂ := 0
    C₂ := d.C
    L_continuousAt := d.L_contDiffAt.continuousAt
    A₂_continuousAt := continuousAt_const
    B₂_continuousAt := continuousAt_const
    C₂_contDiffAt := d.C_contDiffAt
    C₂_oppositeFace := hface
    C₂_even := heven
    firstJet := ?_
    L_base := d.L_base }
  filter_upwards [d.decomposition] with p hp
  simpa using hp

/-! ## Lower orientation -/

/-- The common nested division transported to the lower collision order. -/
theorem exists_sixNodeSignedEndpointLowerCollisionRegularDecomposition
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
        (ry, 0) (0, 1) = 0) :
    Nonempty (SixNodeSignedEndpointCollisionRegularDecomposition
      q sixNodeSignedEndpointLowerCollisionPack
        (sixNodeSignedEndpointCollisionPassiveBase target₀) 0 1) := by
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
    have hx : target₀.1.1 = 0 := congrArg Prod.fst hamplitude₀
    have hy : target₀.1.2 = 0 := congrArg Prod.snd hamplitude₀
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
  obtain ⟨Ln, Cn, hLn, hCn, hdecomp, hLnBase, _hCnPrimary⟩ :=
    exists_contDiffAt_primary_linear_opposite_sq_decomposition
      (f := f) (r₀ := r₀) hf hcorner hoppositeLinear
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
  refine ⟨{
    principal := fderiv ℝ f nestedBase (0, 1)
    L := L
    C := C
    L_contDiffAt := hL
    C_contDiffAt := hC
    decomposition := ?_
    L_base := ?_ }⟩
  · filter_upwards [hdecomp'] with p hp
    have hv : ![p.1.2.2 0, p.1.2.2 1] = p.1.2.2 := by
      funext i
      fin_cases i <;> rfl
    simpa [f, L, C, toNested,
      sixNodeSignedEndpointLowerNestedUnpack,
      sixNodeSignedEndpointLowerCollisionPack,
      sixNodeSignedEndpointLowerNestedPack, hv] using hp
  · change Ln (toNested (p₀, 0)) = _
    rw [htoNestedBase]
    exact hLnBase

/-! ## Reflected upper orientation -/

/-- The same theorem after reflecting amplitudes and normal labels. -/
theorem exists_sixNodeSignedEndpointUpperCollisionRegularDecomposition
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
        (ry, 0) (0, 1) = 0) :
    Nonempty (SixNodeSignedEndpointCollisionRegularDecomposition
      q sixNodeSignedEndpointUpperCollisionPack
        (sixNodeSignedEndpointCollisionPassiveBase target₀) 1 0) := by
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
    have hx : target₀.1.1 = 0 := congrArg Prod.fst hamplitude₀
    have hy : target₀.1.2 = 0 := congrArg Prod.snd hamplitude₀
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
  obtain ⟨Ln, Cn, hLn, hCn, hdecomp, hLnBase, _hCnPrimary⟩ :=
    exists_contDiffAt_primary_linear_opposite_sq_decomposition
      (f := f) (r₀ := r₀) hf hcorner hoppositeLinear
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
  refine ⟨{
    principal := fderiv ℝ f nestedBase (0, 1)
    L := L
    C := C
    L_contDiffAt := hL
    C_contDiffAt := hC
    decomposition := ?_
    L_base := ?_ }⟩
  · filter_upwards [hdecomp'] with p hp
    have hv : ![p.1.2.2 0, p.1.2.2 1] = p.1.2.2 := by
      funext i
      fin_cases i <;> rfl
    simpa [f, L, C, toNested,
      sixNodeSignedEndpointUpperNestedUnpack,
      sixNodeSignedEndpointUpperCollisionPack,
      sixNodeSignedEndpointUpperNestedPack, hv] using hp
  · change Ln (toNested (p₀, 0)) = _
    rw [htoNestedBase]
    exact hLnBase

end

end ProofProject
