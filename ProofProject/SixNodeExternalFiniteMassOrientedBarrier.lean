module

public import ProofProject.SixNodeExternalFiniteMassJointEndpointSigns
public import ProofProject.FiveNodeActualExternalMonotonicity

@[expose] public section


/-!
# Quantitative six-node finite-mass one-sided barrier

The good-side neutral coordinates have a uniform positive endpoint-normal
slope. All remaining (stable) coordinates need only have a uniform lower
slope bound. The stable-mass little-oh estimate then makes the neutral gain
dominate the stable loss. This is the finite-coordinate, non-Taylor form of
the external part of the six-node normal form.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- If the selected neutral endpoint slopes dominate the worst possible
stable endpoint slopes, a nonnegative unforced returned normal remains
nonnegative after all finite external masses are inserted.  Stable modes
may lie on either side of the selected endpoint. -/
theorem sixNodeExternalReturnedNormalJointEval_nonneg_of_neutral_dominates_stable
    {lam : Fin 6 → ℝ} (eta : κ → ℝ)
    (hlam : Function.Injective lam) (neutral : Finset κ)
    (w : Fin 6 → ℝ) (t : ℝ) (E : κ → ℝ)
    {k0 L : ℝ}
    (hE : ∀ i, 0 ≤ E i)
    (hzero : 0 ≤
      sixNodeExternalReturnedNormalJointEval lam eta ((w, t), 0))
    (hregular : ∀ Z : κ → ℝ,
      (∀ i, Z i ∈ Icc 0 (E i)) →
        SixNodeExternalReturnedJointRegular lam eta ((w, t), Z))
    (hneutralSlope : ∀ Z : κ → ℝ,
      (∀ i, Z i ∈ Icc 0 (E i)) →
      ∀ i ∈ neutral,
        k0 ≤ (fderiv ℝ
          (sixNodeExternalReturnedNormalJointEval lam eta) ((w, t), Z))
            (sixNodeExternalJointDirection i))
    (hstableSlope : ∀ Z : κ → ℝ,
      (∀ i, Z i ∈ Icc 0 (E i)) →
      ∀ i ∉ neutral,
        -L ≤ (fderiv ℝ
          (sixNodeExternalReturnedNormalJointEval lam eta) ((w, t), Z))
            (sixNodeExternalJointDirection i))
    (habsorb :
      L * (∑ i, if i ∈ neutral then 0 else E i) ≤
        k0 * (∑ i, if i ∈ neutral then E i else 0)) :
    0 ≤ sixNodeExternalReturnedNormalJointEval lam eta ((w, t), E) := by
  let f : (κ → ℝ) → ℝ :=
    sixNodeExternalReturnedNormalChartEval lam eta w t
  have hzeroFixed : 0 ≤ f 0 := by
    exact hzero
  apply finiteCoordinate_oriented_nonneg_of_adjusted_deriv_nonneg
    (f := f) neutral hE hzeroFixed
  · intro S i hi
    intro s hs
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
    have houter : ContinuousAt f (Function.update z i s) :=
      (contDiffAt_sixNodeExternalReturnedNormalChartEval eta w t hlam
        (hregular _ hzUpdate).2.2).continuousAt
    have hinner : ContinuousWithinAt (Function.update z i)
        (Icc 0 (E i)) s :=
      (hasDerivAt_update z i s).continuousAt.continuousWithinAt
    have hcomp : ContinuousWithinAt (f ∘ Function.update z i)
        (Icc 0 (E i)) s :=
      houter.comp_continuousWithinAt hinner
    have hlinear : ContinuousWithinAt
        (fun u : ℝ ↦
          (if i ∈ neutral then k0 else -L) * u)
        (Icc 0 (E i)) s := by fun_prop
    exact hcomp.sub hlinear
  · intro S i hi
    intro s hs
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
    have houter : DifferentiableAt ℝ f (Function.update z i s) :=
      (contDiffAt_sixNodeExternalReturnedNormalChartEval eta w t hlam
        (hregular _ hzUpdate).2.2).differentiableAt (by simp)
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
    have houter : DifferentiableAt ℝ f (Function.update z i s) :=
      (contDiffAt_sixNodeExternalReturnedNormalChartEval eta w t hlam
        (hregular _ hzUpdate).2.2).differentiableAt (by simp)
    have hchain := houter.hasFDerivAt.comp_hasDerivAt s
      (hasDerivAt_update z i s)
    have hadjusted := hchain.sub
      ((hasDerivAt_id' s).const_mul
        (if i ∈ neutral then k0 else -L))
    change 0 ≤ deriv
      ((f ∘ Function.update z i) -
        fun u : ℝ ↦ (if i ∈ neutral then k0 else -L) * u) s
    rw [hadjusted.deriv]
    have hpartial :
        (fderiv ℝ f (Function.update z i s)) (Pi.single i 1) =
          (fderiv ℝ
            (sixNodeExternalReturnedNormalJointEval lam eta)
              ((w, t), Function.update z i s))
                (sixNodeExternalJointDirection i) := by
      symm
      exact
        fderiv_sixNodeExternalReturnedNormalJointEval_apply_external_eq_fixed
          eta w t _ hlam (hregular _ hzUpdate) i
    rw [hpartial]
    simp only [mul_one]
    by_cases hineutral : i ∈ neutral
    · simp only [if_pos hineutral]
      exact sub_nonneg.mpr
        (hneutralSlope _ hzUpdate i hineutral)
    · simp only [if_neg hineutral]
      exact sub_nonneg.mpr (by
        simpa only [neg_neg] using hstableSlope _ hzUpdate i hineutral)
  · exact habsorb

end

end ProofProject
