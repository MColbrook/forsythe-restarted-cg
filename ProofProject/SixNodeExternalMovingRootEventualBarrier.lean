module

public import ProofProject.SixNodeExternalMovingRootFiniteMassContinuation

@[expose] public section


/-!
# Eventual finite-mass barriers at the returned moving roots

This is the completion finite-coordinate consequence of the moving-root
response calculation. Selected neutral masses contribute with a common
positive slope, while all unselected (in particular stable) masses are allowed
an arbitrary uniformly bounded negative slope. Little-oh absorption then
gives the sign of the actual returned moving-root normal.

The result is the exact non-Taylor continuation step.
It does not assert that a summable perturbation preserves a sign: the negative
contribution is quantitatively absorbed by the selected neutral mass before
the sign conclusion is drawn.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ## A generic finite-coordinate comparison -/

/-- A differentiable joint scalar map is nonnegative after insertion of all
external masses when the selected-coordinate gain dominates the worst
unselected-coordinate loss. -/
theorem externalJointMap_nonneg_of_selected_dominates_unselected
    (M : SixNodeExternalReturnPoint κ → ℝ) (selected : Finset κ)
    (w : Fin 6 → ℝ) (t : ℝ) (E : κ → ℝ) {k0 L : ℝ}
    (hE : ∀ i, 0 ≤ E i)
    (hzero : 0 ≤ M ((w, t), 0))
    (hdifferentiable : ∀ Z : κ → ℝ,
      (∀ i, Z i ∈ Icc 0 (E i)) →
        DifferentiableAt ℝ M ((w, t), Z))
    (hselectedSlope : ∀ Z : κ → ℝ,
      (∀ i, Z i ∈ Icc 0 (E i)) →
      ∀ i ∈ selected,
        k0 ≤ (fderiv ℝ M ((w, t), Z))
          (sixNodeExternalJointDirection i))
    (hunselectedSlope : ∀ Z : κ → ℝ,
      (∀ i, Z i ∈ Icc 0 (E i)) →
      ∀ i ∉ selected,
        -L ≤ (fderiv ℝ M ((w, t), Z))
          (sixNodeExternalJointDirection i))
    (habsorb :
      L * (∑ i, if i ∈ selected then 0 else E i) ≤
        k0 * (∑ i, if i ∈ selected then E i else 0)) :
    0 ≤ M ((w, t), E) := by
  let f : (κ → ℝ) → ℝ := fun Z ↦ M ((w, t), Z)
  have hzeroFixed : 0 ≤ f 0 := hzero
  apply finiteCoordinate_oriented_nonneg_of_adjusted_deriv_nonneg
    (f := f) selected hE hzeroFixed
  · intro S i hi s hs
    let z := finiteCoordinatePath (0 : κ → ℝ) E S
    have hz : ∀ j, z j ∈ Icc 0 (E j) :=
      finiteCoordinatePath_mem_box hE S
    have hzUpdate : ∀ j,
        Function.update z i s j ∈ Icc 0 (E j) := by
      intro j
      by_cases hji : j = i
      · subst j
        simpa using hs
      · simpa [hji] using hz j
    have houterDiff : DifferentiableAt ℝ f (Function.update z i s) := by
      exact (hdifferentiable _ hzUpdate).comp _ (by fun_prop)
    have hinner : ContinuousWithinAt (Function.update z i)
        (Icc 0 (E i)) s :=
      (hasDerivAt_update z i s).continuousAt.continuousWithinAt
    have hcomp : ContinuousWithinAt (f ∘ Function.update z i)
        (Icc 0 (E i)) s :=
      houterDiff.continuousAt.comp_continuousWithinAt hinner
    have hlinear : ContinuousWithinAt
        (fun u : ℝ ↦ (if i ∈ selected then k0 else -L) * u)
        (Icc 0 (E i)) s := by fun_prop
    exact hcomp.sub hlinear
  · intro S i hi s hs
    let z := finiteCoordinatePath (0 : κ → ℝ) E S
    have hz : ∀ j, z j ∈ Icc 0 (E j) :=
      finiteCoordinatePath_mem_box hE S
    have hzUpdate : ∀ j,
        Function.update z i s j ∈ Icc 0 (E j) := by
      intro j
      by_cases hji : j = i
      · subst j
        have hs' : s ∈ Icc 0 (E i) := interior_subset hs
        simpa using hs'
      · simpa [hji] using hz j
    have houter : DifferentiableAt ℝ f (Function.update z i s) := by
      exact (hdifferentiable _ hzUpdate).comp _ (by fun_prop)
    have hinner : DifferentiableAt ℝ (Function.update z i) s :=
      (hasDerivAt_update z i s).differentiableAt
    have hcomp : DifferentiableAt ℝ (f ∘ Function.update z i) s :=
      houter.comp s hinner
    exact (hcomp.sub (by fun_prop)).differentiableWithinAt
  · intro S i hi s hs
    let z := finiteCoordinatePath (0 : κ → ℝ) E S
    have hz : ∀ j, z j ∈ Icc 0 (E j) :=
      finiteCoordinatePath_mem_box hE S
    have hzUpdate : ∀ j,
        Function.update z i s j ∈ Icc 0 (E j) := by
      intro j
      by_cases hji : j = i
      · subst j
        have hs' : s ∈ Icc 0 (E i) := interior_subset hs
        simpa using hs'
      · simpa [hji] using hz j
    have hM : DifferentiableAt ℝ M
        ((w, t), Function.update z i s) :=
      hdifferentiable _ hzUpdate
    have houter : DifferentiableAt ℝ f (Function.update z i s) := by
      exact hM.comp _ (by fun_prop)
    have hchain := houter.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_update z i s)
    have hadjusted := hchain.sub
      ((hasDerivAt_id' s).const_mul
        (if i ∈ selected then k0 else -L))
    change 0 ≤ deriv
      ((f ∘ Function.update z i) -
        fun u : ℝ ↦ (if i ∈ selected then k0 else -L) * u) s
    rw [hadjusted.deriv]
    have hpartial :
        (fderiv ℝ f (Function.update z i s)) (Pi.single i 1) =
          (fderiv ℝ M ((w, t), Function.update z i s))
            (sixNodeExternalJointDirection i) := by
      symm
      exact fderiv_jointMap_apply_external_eq_slice
        M w t _ hM i
    rw [hpartial]
    simp only [mul_one]
    by_cases hiselected : i ∈ selected
    · simp only [if_pos hiselected]
      exact sub_nonneg.mpr
        (hselectedSlope _ hzUpdate i hiselected)
    · simp only [if_neg hiselected]
      exact sub_nonneg.mpr (by
        simpa only [neg_neg] using
          hunselectedSlope _ hzUpdate i hiselected)
  · exact habsorb

/-! ## Sequence-level barriers -/

/-- Generic sequence-level version of the finite-coordinate comparison.
The box-tube hypothesis controls every partial insertion, not merely the final
external-mass vector. -/
theorem eventually_nonneg_externalJointMap
    (M : SixNodeExternalReturnPoint κ → ℝ) (selected : Finset κ)
    {K : Set (SixNodeExternalReturnPoint κ)} {delta k0 L : ℝ}
    (hk0 : 0 < k0) (hL : 0 ≤ L)
    (htubeDifferentiable : ∀ p ∈ Metric.cthickening delta K,
      DifferentiableAt ℝ M p)
    (htubeSelected : ∀ p ∈ Metric.cthickening delta K,
      ∀ k ∈ selected,
        k0 ≤ (fderiv ℝ M p) (sixNodeExternalJointDirection k))
    (htubeAll : ∀ p ∈ Metric.cthickening delta K, ∀ k : κ,
      -L ≤ (fderiv ℝ M p) (sixNodeExternalJointDirection k))
    (w : ℕ → Fin 6 → ℝ) (t : ℕ → ℝ) (E : ℕ → κ → ℝ)
    (hE : ∀ n k, 0 ≤ E n k)
    (hboxTube : ∀ᶠ n in atTop, ∀ Z : κ → ℝ,
      (∀ k, Z k ∈ Icc 0 (E n k)) →
        ((w n, t n), Z) ∈ Metric.cthickening delta K)
    (hzero : ∀ᶠ n in atTop, 0 ≤ M ((w n, t n), 0))
    (hlittle : ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ n in atTop,
      (∑ k, if k ∈ selected then 0 else E n k) ≤
        epsilon * (∑ k, if k ∈ selected then E n k else 0)) :
    ∀ᶠ n in atTop, 0 ≤ M ((w n, t n), E n) := by
  let unselectedMass : ℕ → ℝ := fun n ↦
    ∑ k, if k ∈ selected then 0 else E n k
  let selectedMass : ℕ → ℝ := fun n ↦
    ∑ k, if k ∈ selected then E n k else 0
  have hselectedMassNonneg (n : ℕ) : 0 ≤ selectedMass n := by
    exact Finset.sum_nonneg fun k _ ↦ by
      by_cases hk : k ∈ selected <;> simp [hk, hE n k]
  have habsorb : ∀ᶠ n in atTop,
      L * unselectedMass n ≤ k0 * selectedMass n :=
    eventually_mul_stable_le_mul_neutral_of_littleO
      hk0 hL hselectedMassNonneg
        (by simpa [unselectedMass, selectedMass] using hlittle)
  filter_upwards [hboxTube, hzero, habsorb] with n hbox hzeroN habsorbN
  apply externalJointMap_nonneg_of_selected_dominates_unselected
    M selected (w n) (t n) (E n) (k0 := k0) (L := L)
      (hE n) hzeroN
  · intro Z hZ
    exact htubeDifferentiable _ (hbox Z hZ)
  · intro Z hZ k hk
    exact htubeSelected _ (hbox Z hZ) k hk
  · intro Z hZ k hk
    exact htubeAll _ (hbox Z hZ) k
  · simpa [unselectedMass, selectedMass] using habsorbN

/-- Conditional form used by one crossing: if the zero-external background
maps the chosen current half-line into itself, then insertion of the selected
and absorbed unselected masses preserves that forward implication. -/
theorem eventually_externalJointMap_forward_of_base_forward
    (M : SixNodeExternalReturnPoint κ → ℝ) (selected : Finset κ)
    {K : Set (SixNodeExternalReturnPoint κ)} {delta k0 L : ℝ}
    (hk0 : 0 < k0) (hL : 0 ≤ L)
    (htubeDifferentiable : ∀ p ∈ Metric.cthickening delta K,
      DifferentiableAt ℝ M p)
    (htubeSelected : ∀ p ∈ Metric.cthickening delta K,
      ∀ k ∈ selected,
        k0 ≤ (fderiv ℝ M p) (sixNodeExternalJointDirection k))
    (htubeAll : ∀ p ∈ Metric.cthickening delta K, ∀ k : κ,
      -L ≤ (fderiv ℝ M p) (sixNodeExternalJointDirection k))
    (current : ℕ → ℝ)
    (w : ℕ → Fin 6 → ℝ) (t : ℕ → ℝ) (E : ℕ → κ → ℝ)
    (hE : ∀ n k, 0 ≤ E n k)
    (hboxTube : ∀ᶠ n in atTop, ∀ Z : κ → ℝ,
      (∀ k, Z k ∈ Icc 0 (E n k)) →
        ((w n, t n), Z) ∈ Metric.cthickening delta K)
    (hbaseForward : ∀ᶠ n in atTop,
      0 ≤ current n → 0 ≤ M ((w n, t n), 0))
    (hlittle : ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ n in atTop,
      (∑ k, if k ∈ selected then 0 else E n k) ≤
        epsilon * (∑ k, if k ∈ selected then E n k else 0)) :
    ∀ᶠ n in atTop,
      0 ≤ current n → 0 ≤ M ((w n, t n), E n) := by
  let unselectedMass : ℕ → ℝ := fun n ↦
    ∑ k, if k ∈ selected then 0 else E n k
  let selectedMass : ℕ → ℝ := fun n ↦
    ∑ k, if k ∈ selected then E n k else 0
  have hselectedMassNonneg (n : ℕ) : 0 ≤ selectedMass n := by
    exact Finset.sum_nonneg fun k _ ↦ by
      by_cases hk : k ∈ selected <;> simp [hk, hE n k]
  have habsorb : ∀ᶠ n in atTop,
      L * unselectedMass n ≤ k0 * selectedMass n :=
    eventually_mul_stable_le_mul_neutral_of_littleO
      hk0 hL hselectedMassNonneg
        (by simpa [unselectedMass, selectedMass] using hlittle)
  filter_upwards [hboxTube, hbaseForward, habsorb] with
      n hbox hbaseForwardN habsorbN
  intro hcurrent
  apply externalJointMap_nonneg_of_selected_dominates_unselected
    M selected (w n) (t n) (E n) (k0 := k0) (L := L)
      (hE n) (hbaseForwardN hcurrent)
  · intro Z hZ
    exact htubeDifferentiable _ (hbox Z hZ)
  · intro Z hZ k hk
    exact htubeSelected _ (hbox Z hZ) k hk
  · intro Z hZ k hk
    exact htubeAll _ (hbox Z hZ) k
  · simpa [unselectedMass, selectedMass] using habsorbN

/-! ## Intrinsic moving-root specializations -/

/-- Eventual lower moving-root normal sign after insertion of all external
masses.  In the lower-root application, `selected` consists of the neutral
external nodes on the good side `rho < eta k`; stable nodes may be on either
side and are handled by the little-oh hypothesis. -/
theorem eventually_nonneg_sixNodeExternalReturnedMovingLowerNormalJoint
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    (hlam : Function.Injective lam) (selected : Finset κ)
    {K : Set (SixNodeExternalReturnPoint κ)} {delta k0 L : ℝ}
    (hk0 : 0 < k0) (hL : 0 ≤ L)
    (htubeRegular : ∀ p ∈ Metric.cthickening delta K,
      SixNodeExternalReturnedMovingRootRegular lam eta p)
    (htubeSelected : ∀ p ∈ Metric.cthickening delta K,
      ∀ k ∈ selected,
        k0 ≤ (fderiv ℝ
          (sixNodeExternalReturnedMovingLowerNormalJoint lam eta) p)
            (sixNodeExternalJointDirection k))
    (htubeAll : ∀ p ∈ Metric.cthickening delta K, ∀ k : κ,
      -L ≤ (fderiv ℝ
        (sixNodeExternalReturnedMovingLowerNormalJoint lam eta) p)
          (sixNodeExternalJointDirection k))
    (w : ℕ → Fin 6 → ℝ) (t : ℕ → ℝ) (E : ℕ → κ → ℝ)
    (hE : ∀ n k, 0 ≤ E n k)
    (hboxTube : ∀ᶠ n in atTop, ∀ Z : κ → ℝ,
      (∀ k, Z k ∈ Icc 0 (E n k)) →
        ((w n, t n), Z) ∈ Metric.cthickening delta K)
    (hzero : ∀ᶠ n in atTop,
      0 ≤ sixNodeExternalReturnedMovingLowerNormalJoint
        lam eta ((w n, t n), 0))
    (hlittle : ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ n in atTop,
      (∑ k, if k ∈ selected then 0 else E n k) ≤
        epsilon * (∑ k, if k ∈ selected then E n k else 0)) :
    ∀ᶠ n in atTop,
      0 ≤ sixNodeExternalReturnedMovingLowerNormalJoint
        lam eta ((w n, t n), E n) := by
  apply eventually_nonneg_externalJointMap
    (sixNodeExternalReturnedMovingLowerNormalJoint lam eta)
      selected hk0 hL
  · intro p hp
    exact (contDiffAt_sixNodeExternalReturnedMovingLowerNormalJoint
      eta hlam (htubeRegular p hp)).differentiableAt (by simp)
  · exact htubeSelected
  · exact htubeAll
  · exact hE
  · exact hboxTube
  · exact hzero
  · exact hlittle

/-- Reflected eventual upper moving-root normal sign.  Here the selected
neutral nodes lie on the good side `eta k < sigma`. -/
theorem eventually_nonneg_sixNodeExternalReturnedMovingUpperNormalJoint
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    (hlam : Function.Injective lam) (selected : Finset κ)
    {K : Set (SixNodeExternalReturnPoint κ)} {delta k0 L : ℝ}
    (hk0 : 0 < k0) (hL : 0 ≤ L)
    (htubeRegular : ∀ p ∈ Metric.cthickening delta K,
      SixNodeExternalReturnedMovingRootRegular lam eta p)
    (htubeSelected : ∀ p ∈ Metric.cthickening delta K,
      ∀ k ∈ selected,
        k0 ≤ (fderiv ℝ
          (sixNodeExternalReturnedMovingUpperNormalJoint lam eta) p)
            (sixNodeExternalJointDirection k))
    (htubeAll : ∀ p ∈ Metric.cthickening delta K, ∀ k : κ,
      -L ≤ (fderiv ℝ
        (sixNodeExternalReturnedMovingUpperNormalJoint lam eta) p)
          (sixNodeExternalJointDirection k))
    (w : ℕ → Fin 6 → ℝ) (t : ℕ → ℝ) (E : ℕ → κ → ℝ)
    (hE : ∀ n k, 0 ≤ E n k)
    (hboxTube : ∀ᶠ n in atTop, ∀ Z : κ → ℝ,
      (∀ k, Z k ∈ Icc 0 (E n k)) →
        ((w n, t n), Z) ∈ Metric.cthickening delta K)
    (hzero : ∀ᶠ n in atTop,
      0 ≤ sixNodeExternalReturnedMovingUpperNormalJoint
        lam eta ((w n, t n), 0))
    (hlittle : ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ n in atTop,
      (∑ k, if k ∈ selected then 0 else E n k) ≤
        epsilon * (∑ k, if k ∈ selected then E n k else 0)) :
    ∀ᶠ n in atTop,
      0 ≤ sixNodeExternalReturnedMovingUpperNormalJoint
        lam eta ((w n, t n), E n) := by
  apply eventually_nonneg_externalJointMap
    (sixNodeExternalReturnedMovingUpperNormalJoint lam eta)
      selected hk0 hL
  · intro p hp
    exact (contDiffAt_sixNodeExternalReturnedMovingUpperNormalJoint
      eta hlam (htubeRegular p hp)).differentiableAt (by simp)
  · exact htubeSelected
  · exact htubeAll
  · exact hE
  · exact hboxTube
  · exact hzero
  · exact hlittle

/-! ## Forward-invariant moving-root specializations -/

/-- Lower moving-root forward barrier in the exact form consumed by the
completion one-crossing theorem. -/
theorem eventually_sixNodeExternalReturnedMovingLowerNormalJoint_forward
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    (hlam : Function.Injective lam) (selected : Finset κ)
    {K : Set (SixNodeExternalReturnPoint κ)} {delta k0 L : ℝ}
    (hk0 : 0 < k0) (hL : 0 ≤ L)
    (htubeRegular : ∀ p ∈ Metric.cthickening delta K,
      SixNodeExternalReturnedMovingRootRegular lam eta p)
    (htubeSelected : ∀ p ∈ Metric.cthickening delta K,
      ∀ k ∈ selected,
        k0 ≤ (fderiv ℝ
          (sixNodeExternalReturnedMovingLowerNormalJoint lam eta) p)
            (sixNodeExternalJointDirection k))
    (htubeAll : ∀ p ∈ Metric.cthickening delta K, ∀ k : κ,
      -L ≤ (fderiv ℝ
        (sixNodeExternalReturnedMovingLowerNormalJoint lam eta) p)
          (sixNodeExternalJointDirection k))
    (current : ℕ → ℝ)
    (w : ℕ → Fin 6 → ℝ) (t : ℕ → ℝ) (E : ℕ → κ → ℝ)
    (hE : ∀ n k, 0 ≤ E n k)
    (hboxTube : ∀ᶠ n in atTop, ∀ Z : κ → ℝ,
      (∀ k, Z k ∈ Icc 0 (E n k)) →
        ((w n, t n), Z) ∈ Metric.cthickening delta K)
    (hbaseForward : ∀ᶠ n in atTop,
      0 ≤ current n →
        0 ≤ sixNodeExternalReturnedMovingLowerNormalJoint
          lam eta ((w n, t n), 0))
    (hlittle : ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ n in atTop,
      (∑ k, if k ∈ selected then 0 else E n k) ≤
        epsilon * (∑ k, if k ∈ selected then E n k else 0)) :
    ∀ᶠ n in atTop,
      0 ≤ current n →
        0 ≤ sixNodeExternalReturnedMovingLowerNormalJoint
          lam eta ((w n, t n), E n) := by
  apply eventually_externalJointMap_forward_of_base_forward
    (sixNodeExternalReturnedMovingLowerNormalJoint lam eta)
      selected hk0 hL
  · intro p hp
    exact (contDiffAt_sixNodeExternalReturnedMovingLowerNormalJoint
      eta hlam (htubeRegular p hp)).differentiableAt (by simp)
  · exact htubeSelected
  · exact htubeAll
  · exact hE
  · exact hboxTube
  · exact hbaseForward
  · exact hlittle

/-- Reflected upper moving-root forward barrier. -/
theorem eventually_sixNodeExternalReturnedMovingUpperNormalJoint_forward
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    (hlam : Function.Injective lam) (selected : Finset κ)
    {K : Set (SixNodeExternalReturnPoint κ)} {delta k0 L : ℝ}
    (hk0 : 0 < k0) (hL : 0 ≤ L)
    (htubeRegular : ∀ p ∈ Metric.cthickening delta K,
      SixNodeExternalReturnedMovingRootRegular lam eta p)
    (htubeSelected : ∀ p ∈ Metric.cthickening delta K,
      ∀ k ∈ selected,
        k0 ≤ (fderiv ℝ
          (sixNodeExternalReturnedMovingUpperNormalJoint lam eta) p)
            (sixNodeExternalJointDirection k))
    (htubeAll : ∀ p ∈ Metric.cthickening delta K, ∀ k : κ,
      -L ≤ (fderiv ℝ
        (sixNodeExternalReturnedMovingUpperNormalJoint lam eta) p)
          (sixNodeExternalJointDirection k))
    (current : ℕ → ℝ)
    (w : ℕ → Fin 6 → ℝ) (t : ℕ → ℝ) (E : ℕ → κ → ℝ)
    (hE : ∀ n k, 0 ≤ E n k)
    (hboxTube : ∀ᶠ n in atTop, ∀ Z : κ → ℝ,
      (∀ k, Z k ∈ Icc 0 (E n k)) →
        ((w n, t n), Z) ∈ Metric.cthickening delta K)
    (hbaseForward : ∀ᶠ n in atTop,
      0 ≤ current n →
        0 ≤ sixNodeExternalReturnedMovingUpperNormalJoint
          lam eta ((w n, t n), 0))
    (hlittle : ∀ epsilon : ℝ, 0 < epsilon → ∀ᶠ n in atTop,
      (∑ k, if k ∈ selected then 0 else E n k) ≤
        epsilon * (∑ k, if k ∈ selected then E n k else 0)) :
    ∀ᶠ n in atTop,
      0 ≤ current n →
        0 ≤ sixNodeExternalReturnedMovingUpperNormalJoint
          lam eta ((w n, t n), E n) := by
  apply eventually_externalJointMap_forward_of_base_forward
    (sixNodeExternalReturnedMovingUpperNormalJoint lam eta)
      selected hk0 hL
  · intro p hp
    exact (contDiffAt_sixNodeExternalReturnedMovingUpperNormalJoint
      eta hlam (htubeRegular p hp)).differentiableAt (by simp)
  · exact htubeSelected
  · exact htubeAll
  · exact hE
  · exact hboxTube
  · exact hbaseForward
  · exact hlittle

end

end ProofProject
