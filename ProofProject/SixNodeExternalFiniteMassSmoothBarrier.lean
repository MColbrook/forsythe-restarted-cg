module

public import ProofProject.SixNodeExternalFiniteMassAmbient

@[expose] public section


/-!
# Smooth finite-external continuation and selected-coordinate barriers

This module supplies the finite-mass continuation used after the one-node
Uvarov calculation.  The stable external masses may be held fixed in the
background: only a selected family of good-side neutral coordinates is
turned on in the monotonicity theorem.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ## Smoothness of the unnormalised two-block return -/

/-- The raw, unnormalised cubic weight update is smooth wherever its first
moment Gram matrix is nonsingular. -/
theorem contDiffAt_threeStepUnnormalizedNextWeight
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    ContDiffAt ℝ ⊤ (threeStepUnnormalizedNextWeight lam) w := by
  rw [contDiffAt_pi]
  intro i
  unfold threeStepUnnormalizedNextWeight
  simpa only [threeStepWeightPolynomial_eval] using
    (contDiffAt_apply ℝ (fun _ ↦ ℝ) i w).mul
      ((contDiffAt_threeStepWeightEval lam hdet (lam i)).pow 2)

/-- The unnormalised two-block return is smooth when the two raw cubic
moment systems are nonsingular. -/
theorem contDiffAt_threeStepUnnormalizedReturnShape
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam : ι → ℝ) {w : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetRaw : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0) :
    ContDiffAt ℝ ⊤ (threeStepUnnormalizedReturnShape lam) w := by
  let raw : (ι → ℝ) → ι → ℝ := threeStepUnnormalizedNextWeight lam
  have hraw : ContDiffAt ℝ ⊤ raw w :=
    contDiffAt_threeStepUnnormalizedNextWeight lam hdet
  rw [contDiffAt_pi]
  intro i
  have hP : ContDiffAt ℝ ⊤
      (fun v : ι → ℝ ↦ threeStepWeightEval lam v (lam i)) w :=
    contDiffAt_threeStepWeightEval lam hdet (lam i)
  have hQ : ContDiffAt ℝ ⊤
      (fun v : ι → ℝ ↦ threeStepWeightEval lam (raw v) (lam i)) w :=
    (contDiffAt_threeStepWeightEval lam hdetRaw (lam i)).comp w hraw
  simpa only [threeStepUnnormalizedReturnShape,
      threeStepWeightPolynomial_eval, raw] using
    (contDiffAt_apply ℝ (fun _ ↦ ℝ) i w).mul ((hP.mul hQ).pow 2)

/-! ## The full finite-external returned endpoint map -/

/-- The affine map from external squared masses to ambient core/external
weights is globally smooth. -/
theorem contDiff_sixNodeExternalAmbientWeight (w : Fin 6 → ℝ) :
    ContDiff ℝ ⊤ (sixNodeExternalAmbientWeight (κ := κ) w) := by
  rw [contDiff_pi]
  intro x
  cases x with
  | inl i =>
      simp only [sixNodeExternalAmbientWeight]
      fun_prop
  | inr k =>
      simp only [sixNodeExternalAmbientWeight]
      fun_prop

/-- Pointwise regularity data needed by the full finite-external return.
The first two clauses control the two ambient raw cubic systems.  The last
three clauses control the explicit affine-factor chart of the returned
six-node core. -/
def SixNodeExternalReturnedRegular
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (w : Fin 6 → ℝ) (E : κ → ℝ) : Prop :=
  let lamA := sixNodeExternalAmbientSpectrum lam eta
  let wA := sixNodeExternalAmbientWeight w E
  let rawA := threeStepUnnormalizedNextWeight lamA wA
  let v := sixNodeExternalReturnedCoreChart lam eta w E
  (finiteMomentGram 3 lamA wA).det ≠ 0 ∧
    (finiteMomentGram 3 lamA rawA).det ≠ 0 ∧
    (finiteMomentGram 3 lam v).det ≠ 0 ∧
    threeStepWeightEnergy lam v ≠ 0 ∧
    (finiteMomentGram 3 lam (threeStepWeightMap lam v)).det ≠ 0

/-- The full returned core chart is smooth in all finite external masses
whenever both ambient raw moment systems are nonsingular. -/
theorem contDiffAt_sixNodeExternalReturnedCoreChart
    (lam : Fin 6 → ℝ) (eta : κ → ℝ) (w : Fin 6 → ℝ)
    {E : κ → ℝ}
    (hdet : (finiteMomentGram 3
      (sixNodeExternalAmbientSpectrum lam eta)
      (sixNodeExternalAmbientWeight w E)).det ≠ 0)
    (hdetRaw : (finiteMomentGram 3
      (sixNodeExternalAmbientSpectrum lam eta)
      (threeStepUnnormalizedNextWeight
        (sixNodeExternalAmbientSpectrum lam eta)
        (sixNodeExternalAmbientWeight w E))).det ≠ 0) :
    ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedCoreChart lam eta w) E := by
  let lamA := sixNodeExternalAmbientSpectrum lam eta
  let weightA : (κ → ℝ) → Sum (Fin 6) κ → ℝ :=
    sixNodeExternalAmbientWeight w
  let shapeA : (Sum (Fin 6) κ → ℝ) → Sum (Fin 6) κ → ℝ :=
    threeStepUnnormalizedReturnShape lamA
  have hweight : ContDiffAt ℝ ⊤ weightA E :=
    (contDiff_sixNodeExternalAmbientWeight w).contDiffAt
  have hshape : ContDiffAt ℝ ⊤ shapeA (weightA E) := by
    exact contDiffAt_threeStepUnnormalizedReturnShape lamA hdet hdetRaw
  have hreturned : ContDiffAt ℝ ⊤ (shapeA ∘ weightA) E :=
    hshape.comp E hweight
  rw [contDiffAt_pi]
  intro i
  have hi : ContDiffAt ℝ ⊤
      (fun E : κ → ℝ ↦ (shapeA (weightA E)) (Sum.inl i)) E :=
    by
      simpa only [Function.comp_apply, Function.comp_def] using
        (contDiffAt_apply ℝ (fun _ ↦ ℝ) (Sum.inl i) (shapeA (weightA E))).comp E
          hreturned
  change ContDiffAt ℝ ⊤
    (fun E : κ → ℝ ↦
      (shapeA (weightA E)) (Sum.inl i) /
        threeStepWeightEnergy lam w ^ 2) E
  exact hi.div_const _

/-- Smoothness of all three potentially nonzero coefficients of the
explicit factor normal on its algebraic regular locus. -/
theorem contDiffAt_sixNodeExplicitFactorNormal_coeff_three
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0)
    (j : Fin 3) :
    ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorNormal lam v).coeff (j : ℕ)) w := by
  unfold sixNodeExplicitFactorNormal
  simp only [Polynomial.coeff_sub]
  exact (contDiffAt_sixNodeExplicitFactorQuotient_coeff
      hlam hdet hH hdetNext j).sub
    (contDiffAt_sixNodeExplicitRecoveredQuadratic_coeff
      hlam hdet hH (j : ℕ))

/-- Evaluation of the explicit factor normal is smooth on the algebraic
regular locus.  This proof uses the finite top-coefficient quotient and the
finite Lagrange interpolation formula directly, so it does not need a
positivity argument to truncate a polynomial family. -/
theorem contDiffAt_sixNodeExplicitFactorNormal_eval
    {lam w : Fin 6 → ℝ} (t : ℝ)
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hH : threeStepWeightEnergy lam w ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam w)).det ≠ 0) :
    ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorNormal lam v).eval t) w := by
  have hG (n : ℕ) : ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorProduct lam v).coeff n) w :=
    contDiffAt_sixNodeExplicitFactorProduct_coeff
      hlam hdet hH hdetNext n
  have hq₂ : ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorProduct lam v).coeff 8) w := hG 8
  have hq₁ : ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorProduct lam v).coeff 7 -
          (sixNodeNodalPolynomial lam).coeff 5 *
            (sixNodeExplicitFactorProduct lam v).coeff 8) w :=
    (hG 7).sub (contDiffAt_const.mul hq₂)
  have hq₀ : ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorProduct lam v).coeff 6 -
          (sixNodeNodalPolynomial lam).coeff 5 *
            ((sixNodeExplicitFactorProduct lam v).coeff 7 -
              (sixNodeNodalPolynomial lam).coeff 5 *
                (sixNodeExplicitFactorProduct lam v).coeff 8) -
          (sixNodeNodalPolynomial lam).coeff 4 *
            (sixNodeExplicitFactorProduct lam v).coeff 8) w :=
    ((hG 6).sub (contDiffAt_const.mul hq₁)).sub
      (contDiffAt_const.mul hq₂)
  have hquot : ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitFactorQuotient lam v).eval t) w := by
    unfold sixNodeExplicitFactorQuotient sixNodeMonicSexticTopQuotient
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact ((hq₂.mul contDiffAt_const).add
      (hq₁.mul contDiffAt_const)).add hq₀
  have hrecovered : ContDiffAt ℝ ⊤
      (fun v : Fin 6 → ℝ ↦
        (sixNodeExplicitRecoveredQuadratic lam v).eval t) w := by
    unfold sixNodeExplicitRecoveredQuadratic
    simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C]
    apply ContDiffAt.sum
    intro j _
    exact (contDiffAt_sixNodeRecoveredNodalValue hlam hdet hH
      (sixNodeRecoveryIndex j)).mul contDiffAt_const
  unfold sixNodeExplicitFactorNormal
  simpa only [Polynomial.eval_sub] using hquot.sub hrecovered

/-- The full returned endpoint-normal evaluation is smooth in all
finite external squared masses on the common regular locus. -/
theorem contDiffAt_sixNodeExternalReturnedNormalChartEval
    {lam : Fin 6 → ℝ} (eta : κ → ℝ) (w : Fin 6 → ℝ) (t : ℝ)
    {E : κ → ℝ} (hlam : Function.Injective lam)
    (hregular : SixNodeExternalReturnedRegular lam eta w E) :
    ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedNormalChartEval lam eta w t) E := by
  let v := sixNodeExternalReturnedCoreChart lam eta w E
  have hchart : ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedCoreChart lam eta w) E :=
    contDiffAt_sixNodeExternalReturnedCoreChart lam eta w
      hregular.1 hregular.2.1
  change ContDiffAt ℝ ⊤
    ((fun v : Fin 6 → ℝ ↦
      (sixNodeExplicitFactorNormal lam v).eval t) ∘
        sixNodeExternalReturnedCoreChart lam eta w) E
  exact (contDiffAt_sixNodeExplicitFactorNormal_eval t hlam
    hregular.2.2.1 hregular.2.2.2.1 hregular.2.2.2.2).comp E hchart

/-- On any common regular set, each external coordinate partial derivative
of the returned endpoint normal is continuous. -/
theorem continuousOn_sixNodeExternalReturnedNormalChartEval_fderiv_apply
    {lam : Fin 6 → ℝ} (eta : κ → ℝ) (w : Fin 6 → ℝ) (t : ℝ)
    (hlam : Function.Injective lam) {U : Set (κ → ℝ)}
    (hregular : ∀ E ∈ U,
      SixNodeExternalReturnedRegular lam eta w E) (k : κ) :
    ContinuousOn
      (fun E ↦ (fderiv ℝ
        (sixNodeExternalReturnedNormalChartEval lam eta w t) E)
          (Pi.single k 1)) U := by
  intro E hE
  have hC := contDiffAt_sixNodeExternalReturnedNormalChartEval
    eta w t hlam (hregular E hE)
  exact (hC.continuousAt_fderiv (by simp)).clm_apply
    (by fun_prop : ContinuousAt
      (fun _ : κ → ℝ ↦ (Pi.single k 1 : κ → ℝ)) E)
    |>.continuousWithinAt

/-! ## Identification of the zero-mass partial derivative -/

/-- The Fréchet coordinate partial of the full finite-mass return at
zero external mass is the one-node Uvarov response. -/
theorem fderiv_sixNodeExternalReturnedNormalChartEval_zero_apply_single
    {lam w : Fin 6 → ℝ} (eta : κ → ℝ) (k : κ) (t : ℝ)
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hregularZero : SixNodeExternalReturnedRegular lam eta w 0) :
    let H := threeStepWeightEnergy lam w
    let lam₇ := sixNodeOneExternalSpectrum lam (eta k)
    let w₇ := sixNodeOneExternalZeroExtension w
    let insertion₇ := threeStepExternalInsertionDirection w₇ none
    let zCore := sixNodeOneExternalCoreRestriction
      (threeStepExternalReturnedCoreDirection lam₇ w₇ insertion₇ H)
    (fderiv ℝ
      (sixNodeExternalReturnedNormalChartEval lam eta w t) 0)
        (Pi.single k 1) =
      (sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w zCore).eval t := by
  dsimp only
  let f := sixNodeExternalReturnedNormalChartEval lam eta w t
  have hf : DifferentiableAt ℝ f 0 :=
    (contDiffAt_sixNodeExternalReturnedNormalChartEval
      eta w t hlam hregularZero).differentiableAt (by simp)
  have hsingle : HasDerivAt (sixNodeExternalSingleMass k)
      (Pi.single k 1) 0 := by
    apply hasDerivAt_pi.2
    intro j
    by_cases hj : j = k
    · subst j
      simpa [sixNodeExternalSingleMass] using hasDerivAt_id' (0 : ℝ)
    · simpa [sixNodeExternalSingleMass, hj, Pi.single_apply] using
        (hasDerivAt_const (x := (0 : ℝ)) (0 : ℝ))
  have hchain : HasDerivAt
      (fun s ↦ f (sixNodeExternalSingleMass k s))
      ((fderiv ℝ f 0) (Pi.single k 1)) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hsingle (by
      funext j
      simp [sixNodeExternalSingleMass])
  have huvarov :=
    hasDerivAt_sixNodeExternalReturnedNormalChartEval_singleMass
      eta k t hlam hw hfixed
  exact hchain.unique huvarov

/-! ## Compact positivity and finite selected-coordinate monotonicity -/

/-- Localized form of compact uniform positivity.  Continuity is needed
only on an open regular set; the resulting metric tube remains inside that
set as well as preserving all finitely many strict signs. -/
theorem IsCompact.exists_thickening_subset_forall_pos_of_continuousOn_open
    {ι E : Type*} [Fintype ι] [PseudoMetricSpace E]
    {K U : Set E} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {g : ι → E → ℝ} (hg : ∀ i, ContinuousOn (g i) U)
    (hpos : ∀ x ∈ K, ∀ i, 0 < g i x) :
    ∃ delta : ℝ, 0 < delta ∧
      Metric.thickening delta K ⊆ U ∧
      ∀ x ∈ Metric.thickening delta K, ∀ i, 0 < g i x := by
  let V : Set E := U ∩ ⋂ i, U ∩ (g i) ⁻¹' Ioi 0
  have hVopen : IsOpen V := by
    apply hU.inter
    apply isOpen_iInter_of_finite
    intro i
    exact (hg i).isOpen_inter_preimage hU isOpen_Ioi
  have hKV : K ⊆ V := by
    intro x hx
    refine ⟨hKU hx, ?_⟩
    rw [mem_iInter]
    exact fun i ↦ ⟨hKU hx, hpos x hx i⟩
  obtain ⟨delta, hdelta, htube⟩ :=
    hK.exists_thickening_subset_open hVopen hKV
  refine ⟨delta, hdelta, ?_, ?_⟩
  · intro x hx
    exact (htube hx).1
  · intro x hx i
    exact (mem_iInter.mp (htube hx).2 i).2

/-- A compact family of strictly positive selected external partials has
one common regular tube on which every selected partial remains positive. -/
theorem IsCompact.exists_thickening_sixNodeExternal_selected_partial_pos
    {lam : Fin 6 → ℝ} (eta : κ → ℝ) (w : Fin 6 → ℝ) (t : ℝ)
    (hlam : Function.Injective lam) {S : Finset κ}
    {K U : Set (κ → ℝ)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U)
    (hregular : ∀ E ∈ U,
      SixNodeExternalReturnedRegular lam eta w E)
    (hpos : ∀ E ∈ K, ∀ k ∈ S,
      0 < (fderiv ℝ
        (sixNodeExternalReturnedNormalChartEval lam eta w t) E)
          (Pi.single k 1)) :
    ∃ delta : ℝ, 0 < delta ∧
      Metric.thickening delta K ⊆ U ∧
      ∀ E ∈ Metric.thickening delta K, ∀ k ∈ S,
        0 < (fderiv ℝ
          (sixNodeExternalReturnedNormalChartEval lam eta w t) E)
            (Pi.single k 1) := by
  let g : {k // k ∈ S} → (κ → ℝ) → ℝ := fun k E ↦
    (fderiv ℝ
      (sixNodeExternalReturnedNormalChartEval lam eta w t) E)
        (Pi.single k.1 1)
  have hg : ∀ k, ContinuousOn (g k) U := by
    intro k
    exact continuousOn_sixNodeExternalReturnedNormalChartEval_fderiv_apply
      eta w t hlam hregular k.1
  obtain ⟨delta, hdelta, htubeU, htubePos⟩ :=
    IsCompact.exists_thickening_subset_forall_pos_of_continuousOn_open
      (ι := {k // k ∈ S}) hK hU hKU hg
        (fun E hE k ↦ hpos E hE k.1 k.2)
  exact ⟨delta, hdelta, htubeU,
    fun E hE k hk ↦ htubePos E hE ⟨k, hk⟩⟩

/-- Turn on only selected good-side external masses.  All nonselected
coordinates (in particular stable modes on either side) are held fixed.
If the selected partials are nonnegative throughout the coordinate box,
the actual returned endpoint normal can only increase. -/
theorem sixNodeExternalReturnedNormalChartEval_le_of_selected_box
    {lam : Fin 6 → ℝ} (eta : κ → ℝ) (w : Fin 6 → ℝ) (t : ℝ)
    (hlam : Function.Injective lam) {S : Finset κ}
    {E₀ E₁ : κ → ℝ}
    (hE : ∀ k, E₀ k ≤ E₁ k)
    (hfixedBackground : ∀ k ∉ S, E₁ k = E₀ k)
    (hregular : ∀ E : κ → ℝ,
      (∀ k, E k ∈ Icc (E₀ k) (E₁ k)) →
        SixNodeExternalReturnedRegular lam eta w E)
    (hpartial : ∀ E : κ → ℝ,
      (∀ k, E k ∈ Icc (E₀ k) (E₁ k)) →
      ∀ k ∈ S,
        0 ≤ (fderiv ℝ
          (sixNodeExternalReturnedNormalChartEval lam eta w t) E)
            (Pi.single k 1)) :
    sixNodeExternalReturnedNormalChartEval lam eta w t E₀ ≤
      sixNodeExternalReturnedNormalChartEval lam eta w t E₁ := by
  let f := sixNodeExternalReturnedNormalChartEval lam eta w t
  apply finiteCoordinate_le_of_coordinatewise_deriv_nonneg hE
  · intro z hz i
    intro s hs
    have hzUpdate : ∀ k,
        Function.update z i s k ∈ Icc (E₀ k) (E₁ k) := by
      intro k
      by_cases hki : k = i
      · subst k
        simpa using hs
      · simpa [hki] using hz k
    have houter : ContinuousAt f (Function.update z i s) :=
      (contDiffAt_sixNodeExternalReturnedNormalChartEval eta w t hlam
        (hregular _ hzUpdate)).continuousAt
    have hinner : ContinuousWithinAt (Function.update z i)
        (Icc (E₀ i) (E₁ i)) s :=
      (hasDerivAt_update z i s).continuousAt.continuousWithinAt
    change ContinuousWithinAt (f ∘ Function.update z i)
      (Icc (E₀ i) (E₁ i)) s
    exact houter.comp_continuousWithinAt hinner
  · intro z hz i
    intro s hs
    have hzUpdate : ∀ k,
        Function.update z i s k ∈ Icc (E₀ k) (E₁ k) := by
      intro k
      by_cases hki : k = i
      · subst k
        have hs' : s ∈ Icc (E₀ i) (E₁ i) :=
          interior_subset hs
        simpa using hs'
      · simpa [hki] using hz k
    have houter : DifferentiableAt ℝ f (Function.update z i s) :=
      (contDiffAt_sixNodeExternalReturnedNormalChartEval eta w t hlam
        (hregular _ hzUpdate)).differentiableAt (by simp)
    have hinner : DifferentiableAt ℝ (Function.update z i) s :=
      (hasDerivAt_update z i s).differentiableAt
    change DifferentiableWithinAt ℝ (f ∘ Function.update z i)
      (interior (Icc (E₀ i) (E₁ i))) s
    exact (houter.comp s hinner).differentiableWithinAt
  · intro z hz i s hs
    by_cases hi : i ∈ S
    · have hzUpdate : ∀ k,
          Function.update z i s k ∈ Icc (E₀ k) (E₁ k) := by
        intro k
        by_cases hki : k = i
        · subst k
          have hs' : s ∈ Icc (E₀ i) (E₁ i) :=
            interior_subset hs
          simpa using hs'
        · simpa [hki] using hz k
      have houter : DifferentiableAt ℝ f (Function.update z i s) :=
        (contDiffAt_sixNodeExternalReturnedNormalChartEval eta w t hlam
          (hregular _ hzUpdate)).differentiableAt (by simp)
      have hchain := houter.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_update z i s)
      change 0 ≤ deriv (f ∘ Function.update z i) s
      rw [hchain.deriv]
      exact hpartial _ hzUpdate i hi
    · rw [interior_Icc] at hs
      have heq := hfixedBackground i hi
      exact False.elim (by linarith [hs.1, hs.2])

end

end ProofProject
