module

public import ProofProject.FiveNodeActualExternalConormal
public import ProofProject.FiveNodeActualFaceDrift
public import ProofProject.ThreeStepCompletionExternalModes

@[expose] public section


/-!
# The finite-external-mass barrier for the five-node completion face

This module gives the part of that follows without a multivariable
Taylor expansion. The exact Uvarov conormal is converted to the two endpoint
signs, the geometrically stable external mass is absorbed by the signed-neutral
mass, and a coordinatewise derivative bound on one common regular box gives a
closed half-line for the returned normal.

The only analytic input left visible in the finite-coordinate theorem is a
uniform lower bound for the oriented partial derivatives throughout that box.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

/-! ## Exact conormal-to-sign adapters -/

/-- The checked kernel quotient supplies the omitted conormal premise in the
lower-endpoint sign theorem. -/
theorem fiveNodeActualExternalReturnedNormalCoefficient_lower_sign_of_kernelQuotient
    {lam w : Fin 5 → ℝ} {eta : κ → ℝ} {C0 : ℝ} (k : κ)
    {rho sigma a b c A B f : ℝ}
    (hlam : Function.Injective lam)
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC0 : 0 < C0)
    (hdetP : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w = C0)
    (hgap : ∀ i, rho ≠ lam i)
    (hproduct : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hrecovery : ∀ i,
      w i = fiveNodeNodalWeight lam i * (lam i - rho) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i))
    (hPchart : threeStepWeightPolynomial lam w =
      fiveNodeAffinePhaseCubic rho sigma a b c)
    (hQchart : threeStepWeightPolynomial lam
        (threeStepUnnormalizedNextWeight lam w) =
      fiveNodeAffinePhaseCubic rho sigma A B f)
    (hneutral :
      (fiveNodeAffinePhaseCubic rho sigma a b c).eval (eta k) *
        (fiveNodeAffinePhaseCubic rho sigma A B f).eval (eta k) = -C0)
    (hkernelResponse :
      C (4 * (threeStepWeightPolynomial lam w).eval (eta k)) *
        ((((X - C rho) *
          ((threeStepWeightPolynomial lam w) *
              threeStepNormalizedPartnerReproducingKernel
                lam w C0 (eta k) -
            (threeStepWeightPolynomial lam
              (threeStepUnnormalizedNextWeight lam w)) *
              threeStepReproducingKernelPolynomial lam w (eta k))) /ₘ
          Lagrange.nodal Finset.univ lam)) =
        fiveNodeAffineExternalResponse rho sigma a b c A B f (eta k))
    (hcurvature : 0 < fiveNodeMomentCurvature lam w rho)
    (hD : (Lagrange.nodal Finset.univ lam).eval rho < 0)
    (hh : eta k ≠ rho) :
    (rho < eta k →
        fiveNodeActualExternalReturnedNormalCoefficient
          lam eta w C0 k < 0) ∧
      (eta k < rho →
        0 < fiveNodeActualExternalReturnedNormalCoefficient
          lam eta w C0 k) := by
  have hneutralActual :
      (threeStepWeightPolynomial lam w).eval (eta k) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (eta k) = -C0 := by
    simpa only [hPchart, hQchart] using hneutral
  have hconormal :=
    fiveNodeActualExternalReturnedNormalCoefficient_eq_response_of_kernelQuotient
      (lam := lam) (w := w) (eta := eta) (C0 := C0) (theta := rho)
      k hlam hC0.ne' hdetP hdetQ henergy hgap hproduct hrecovery
      hneutralActual hkernelResponse
  exact fiveNodeActualExternalReturnedNormalCoefficient_lower_sign
    hrhosigma hb hc hc1 hB hf hf1 hC0 hcurvature hD hh hneutral
      hconormal

/-- Upper-endpoint counterpart of the preceding exact adapter. -/
theorem fiveNodeActualExternalReturnedNormalCoefficient_upper_sign_of_kernelQuotient
    {lam w : Fin 5 → ℝ} {eta : κ → ℝ} {C0 : ℝ} (k : κ)
    {rho sigma a b c A B f : ℝ}
    (hlam : Function.Injective lam)
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC0 : 0 < C0)
    (hdetP : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (henergy : threeStepWeightEnergy lam w = C0)
    (hgap : ∀ i, sigma ≠ lam i)
    (hproduct : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hrecovery : ∀ i,
      w i = fiveNodeNodalWeight lam i * (lam i - sigma) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i))
    (hPchart : threeStepWeightPolynomial lam w =
      fiveNodeAffinePhaseCubic rho sigma a b c)
    (hQchart : threeStepWeightPolynomial lam
        (threeStepUnnormalizedNextWeight lam w) =
      fiveNodeAffinePhaseCubic rho sigma A B f)
    (hneutral :
      (fiveNodeAffinePhaseCubic rho sigma a b c).eval (eta k) *
        (fiveNodeAffinePhaseCubic rho sigma A B f).eval (eta k) = -C0)
    (hkernelResponse :
      C (4 * (threeStepWeightPolynomial lam w).eval (eta k)) *
        ((((X - C sigma) *
          ((threeStepWeightPolynomial lam w) *
              threeStepNormalizedPartnerReproducingKernel
                lam w C0 (eta k) -
            (threeStepWeightPolynomial lam
              (threeStepUnnormalizedNextWeight lam w)) *
              threeStepReproducingKernelPolynomial lam w (eta k))) /ₘ
          Lagrange.nodal Finset.univ lam)) =
        fiveNodeAffineExternalResponse rho sigma a b c A B f (eta k))
    (hcurvature : 0 < fiveNodeMomentCurvature lam w sigma)
    (hD : 0 < (Lagrange.nodal Finset.univ lam).eval sigma)
    (hh : eta k ≠ sigma) :
    (sigma < eta k →
        fiveNodeActualExternalReturnedNormalCoefficient
          lam eta w C0 k < 0) ∧
      (eta k < sigma →
        0 < fiveNodeActualExternalReturnedNormalCoefficient
          lam eta w C0 k) := by
  have hneutralActual :
      (threeStepWeightPolynomial lam w).eval (eta k) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (eta k) = -C0 := by
    simpa only [hPchart, hQchart] using hneutral
  have hconormal :=
    fiveNodeActualExternalReturnedNormalCoefficient_eq_response_of_kernelQuotient
      (lam := lam) (w := w) (eta := eta) (C0 := C0) (theta := sigma)
      k hlam hC0.ne' hdetP hdetQ henergy hgap hproduct hrecovery
      hneutralActual hkernelResponse
  exact fiveNodeActualExternalReturnedNormalCoefficient_upper_sign
    hrhosigma hb hc hc1 hB hf hf1 hC0 hcurvature hD hh hneutral
      hconormal

/-! ## Stable-mode absorption -/

/-- The qualitative estimate in exactly the coefficient orientation
needed by the finite-coordinate barrier. -/
theorem ThreeStepCompletionData.eventually_stableMass_coefficient_absorbed
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    {k0 L : ℝ} (hk0 : 0 < k0) (hL : 0 ≤ L) :
    ∀ᶠ n in atTop,
      L * threeStepCompletionStableMass data (y (2 * n)) ≤
        k0 * threeStepCompletionNeutralMass data (y (2 * n)) := by
  by_cases hLzero : L = 0
  · filter_upwards [] with n
    rw [hLzero, zero_mul]
    exact mul_nonneg hk0.le (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  · have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hLzero)
    have hepsilon : 0 < k0 / L := div_pos hk0 hLpos
    filter_upwards [data.stable_even_mass_isLittleO_neutral_even_mass
      hblock hnonzero hneutral (k0 / L) hepsilon] with n hn
    calc
      L * threeStepCompletionStableMass data (y (2 * n)) ≤
          L * ((k0 / L) *
            threeStepCompletionNeutralMass data (y (2 * n))) :=
        mul_le_mul_of_nonneg_left hn hL
      _ = k0 * threeStepCompletionNeutralMass data (y (2 * n)) := by
        field_simp [hLzero]

/-! ## Common-box finite-coordinate barrier -/

/-- A common `C¹` box with oriented partial-derivative bounds is sufficient
for the full finite external insertion.  This is the estimate-only form of
the analytic tube that remains to be supplied around the compact fixed
five-node sheet. -/
theorem finiteCoordinate_oriented_nonneg_of_contDiffAt_fderiv_bounds
    {f : (κ → ℝ) → ℝ} {E : κ → ℝ} (neutral : Finset κ)
    {orientation k0 L : ℝ}
    (hE : ∀ i, 0 ≤ E i)
    (hzero : 0 ≤ orientation * f 0)
    (hsmooth : ∀ Z : κ → ℝ,
      (∀ i, Z i ∈ Icc 0 (E i)) → ContDiffAt ℝ 1 f Z)
    (hneutralSlope : ∀ Z : κ → ℝ,
      (∀ i, Z i ∈ Icc 0 (E i)) → ∀ i ∈ neutral,
        k0 ≤ orientation * (fderiv ℝ f Z) (Pi.single i 1))
    (hstableSlope : ∀ Z : κ → ℝ,
      (∀ i, Z i ∈ Icc 0 (E i)) → ∀ i ∉ neutral,
        -L ≤ orientation * (fderiv ℝ f Z) (Pi.single i 1))
    (habsorb :
      L * (∑ i, if i ∈ neutral then 0 else E i) ≤
        k0 * (∑ i, if i ∈ neutral then E i else 0)) :
    0 ≤ orientation * f E := by
  let g : (κ → ℝ) → ℝ := fun Z ↦ orientation * f Z
  apply finiteCoordinate_oriented_nonneg_of_adjusted_deriv_nonneg
    (f := g) neutral hE hzero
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
    have houter : ContinuousAt g (Function.update z i s) := by
      exact continuousAt_const.mul
        (hsmooth _ hzUpdate).continuousAt
    have hinner : ContinuousWithinAt (Function.update z i)
        (Icc 0 (E i)) s :=
      (hasDerivAt_update z i s).continuousAt.continuousWithinAt
    have hcomp : ContinuousWithinAt (g ∘ Function.update z i)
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
    have houter : DifferentiableAt ℝ g (Function.update z i s) := by
      exact (differentiableAt_const orientation).mul
        ((hsmooth _ hzUpdate).differentiableAt (by norm_num))
    have hinner : DifferentiableAt ℝ (Function.update z i) s :=
      (hasDerivAt_update z i s).differentiableAt
    have hcomp : DifferentiableAt ℝ (g ∘ Function.update z i) s :=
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
    have hf : DifferentiableAt ℝ f (Function.update z i s) :=
      (hsmooth _ hzUpdate).differentiableAt (by norm_num)
    have hchain :=
      (hf.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_update z i s)).const_mul
        orientation
    have hadjusted := hchain.sub
      ((hasDerivAt_id' s).const_mul
        (if i ∈ neutral then k0 else -L))
    change 0 ≤ deriv
      ((fun y ↦ orientation * (f ∘ Function.update z i) y) -
        fun u : ℝ ↦ (if i ∈ neutral then k0 else -L) * u) s
    rw [hadjusted.deriv]
    simp only [mul_one]
    by_cases hineutral : i ∈ neutral
    · simp only [if_pos hineutral]
      exact sub_nonneg.mpr (hneutralSlope _ hzUpdate i hineutral)
    · simp only [if_neg hineutral]
      exact sub_nonneg.mpr (by
        simpa only [neg_neg] using hstableSlope _ hzUpdate i hineutral)
  · exact habsorb

/-- Specialization of the common-box barrier to the actual rescaled returned
regular normal, expressed in terms of the common compact tube. -/
theorem fiveNodeExternalReturnedRescaledRegularNormal_oriented_nonneg_of_commonBox
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) (w : Fin 5 → ℝ)
    (C0 orientation : ℝ) (E : κ → ℝ) (neutral : Finset κ)
    {k0 L : ℝ}
    (hE : ∀ i, 0 ≤ E i)
    (hzero : 0 ≤ orientation *
      fiveNodeExternalReturnedRescaledRegularNormal lam eta w C0 0)
    (hsmooth : ∀ Z : κ → ℝ,
      (∀ i, Z i ∈ Icc 0 (E i)) →
        ContDiffAt ℝ 1
          (fiveNodeExternalReturnedRescaledRegularNormal lam eta w C0) Z)
    (hneutralSlope : ∀ Z : κ → ℝ,
      (∀ i, Z i ∈ Icc 0 (E i)) → ∀ i ∈ neutral,
        k0 ≤ orientation *
          (fderiv ℝ
            (fiveNodeExternalReturnedRescaledRegularNormal lam eta w C0) Z)
              (Pi.single i 1))
    (hstableSlope : ∀ Z : κ → ℝ,
      (∀ i, Z i ∈ Icc 0 (E i)) → ∀ i ∉ neutral,
        -L ≤ orientation *
          (fderiv ℝ
            (fiveNodeExternalReturnedRescaledRegularNormal lam eta w C0) Z)
              (Pi.single i 1))
    (habsorb :
      L * (∑ i, if i ∈ neutral then 0 else E i) ≤
        k0 * (∑ i, if i ∈ neutral then E i else 0)) :
    0 ≤ orientation *
      fiveNodeExternalReturnedRescaledRegularNormal lam eta w C0 E := by
  exact finiteCoordinate_oriented_nonneg_of_contDiffAt_fderiv_bounds
    neutral hE hzero hsmooth hneutralSlope hstableSlope habsorb

/-- Eventual forward invariance of one oriented half-line is already the
exact one-crossing conclusion; no summability premise is needed here. -/
theorem eventually_oneSided_of_eventually_oriented_forward_invariant
    {A : ℕ → ℝ} {orientation : ℝ} {N : ℕ}
    (hforward : ∀ n, N ≤ n → 0 ≤ orientation * A n →
      0 ≤ orientation * A (n + 1)) :
    (∀ᶠ n in atTop, 0 ≤ orientation * A n) ∨
      (∀ᶠ n in atTop, orientation * A n ≤ 0) := by
  let z : ℕ → ℝ := fun n ↦ orientation * A n
  have hrec : ∀ n, z (n + 1) = 0 * z n + 0 + z (n + 1) := by
    intro n
    ring
  have hbarrier : ∀ n, N ≤ n → 0 ≤ z n →
      -(0 * z n + 0) ≤ z (n + 1) := by
    intro n hn hz
    simpa [z] using hforward n hn hz
  simpa only [z] using
    (eventually_oneSided_of_oneSided_additive_recurrence hrec hbarrier)

/-- Orbit-sequence adapter for the common-box theorem.  The two sign
transport assumptions say only that the unforced face return preserves the
chosen half-line and that the rescaled unnormalized returned core has the
same sign as the next normalized face point.  All external-mode interaction
is handled by the common-box derivative bounds and the single absorption
inequality. -/
theorem eventually_oneSided_of_fiveNodeExternalReturnedRegularNormal_commonBox
    (lam : Fin 5 → ℝ) (eta : κ → ℝ)
    (w : ℕ → Fin 5 → ℝ) (E : ℕ → κ → ℝ)
    (C0 orientation : ℝ) (neutral : Finset κ)
    {A : ℕ → ℝ} {k0 L : ℝ} {N : ℕ}
    (horientation : orientation = 1 ∨ orientation = -1)
    (hE : ∀ n i, 0 ≤ E n i)
    (hbase : ∀ n, N ≤ n → 0 ≤ orientation * A n →
      0 ≤ orientation *
        fiveNodeExternalReturnedRescaledRegularNormal
          lam eta (w n) C0 0)
    (hnext : ∀ n, N ≤ n →
      0 ≤ orientation *
        fiveNodeExternalReturnedRescaledRegularNormal
          lam eta (w n) C0 (E n) →
      0 ≤ orientation * A (n + 1))
    (hsmooth : ∀ n, N ≤ n → ∀ Z : κ → ℝ,
      (∀ i, Z i ∈ Icc 0 (E n i)) →
        ContDiffAt ℝ 1
          (fiveNodeExternalReturnedRescaledRegularNormal
            lam eta (w n) C0) Z)
    (hneutralSlope : ∀ n, N ≤ n → ∀ Z : κ → ℝ,
      (∀ i, Z i ∈ Icc 0 (E n i)) → ∀ i ∈ neutral,
        k0 ≤ orientation *
          (fderiv ℝ
            (fiveNodeExternalReturnedRescaledRegularNormal
              lam eta (w n) C0) Z) (Pi.single i 1))
    (hstableSlope : ∀ n, N ≤ n → ∀ Z : κ → ℝ,
      (∀ i, Z i ∈ Icc 0 (E n i)) → ∀ i ∉ neutral,
        -L ≤ orientation *
          (fderiv ℝ
            (fiveNodeExternalReturnedRescaledRegularNormal
              lam eta (w n) C0) Z) (Pi.single i 1))
    (habsorb : ∀ n, N ≤ n →
      L * (∑ i, if i ∈ neutral then 0 else E n i) ≤
        k0 * (∑ i, if i ∈ neutral then E n i else 0)) :
    (∀ᶠ n in atTop, 0 ≤ A n) ∨ (∀ᶠ n in atTop, A n ≤ 0) := by
  have hforward : ∀ n, N ≤ n → 0 ≤ orientation * A n →
      0 ≤ orientation * A (n + 1) := by
    intro n hn hAn
    apply hnext n hn
    apply
      fiveNodeExternalReturnedRescaledRegularNormal_oriented_nonneg_of_commonBox
        lam eta (w n) C0 orientation (E n) neutral
    · exact hE n
    · exact hbase n hn hAn
    · exact hsmooth n hn
    · exact hneutralSlope n hn
    · exact hstableSlope n hn
    · exact habsorb n hn
  have horiented :=
    eventually_oneSided_of_eventually_oriented_forward_invariant hforward
  rcases horientation with rfl | rfl
  · simpa using horiented
  · rcases horiented with hnonpos | hnonneg
    · right
      filter_upwards [hnonpos] with n hn
      linarith
    · left
      filter_upwards [hnonneg] with n hn
      linarith

end

end ProofProject
