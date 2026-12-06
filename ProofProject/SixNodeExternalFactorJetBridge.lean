module

public import ProofProject.SixNodeExternalResponseFirstJet
public import ProofProject.SixNodeActualReturnFirstJet
public import ProofProject.FiniteJacobiChart

@[expose] public section


/-!
# A zero-mass external insertion and the actual six-node factor jet

This module supplies the bookkeeping bridge needed in the six-node normal form. The six
positive fixed-sheet nodes are indexed by `Fin 6`; one additional spectral
node is represented by `none: Option (Fin 6)` and has zero base weight.
The definitions below make restriction to the positive core literal, so
that the ambient Uvarov jet can be compared with the actual
six-node coordinate derivative without a choice of ambient labels.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

/-! ## One external node and zero extension -/

/-- Adjoin one external spectral value to a six-node core. -/
def sixNodeOneExternalSpectrum
    (lam : Fin 6 → ℝ) (h : ℝ) : Option (Fin 6) → ℝ
  | none => h
  | some i => lam i

/-- Extend a six-node vector by zero at the external coordinate. -/
def sixNodeOneExternalZeroExtension
    (v : Fin 6 → ℝ) : Option (Fin 6) → ℝ
  | none => 0
  | some i => v i

/-- Restrict an ambient vector to the six-node core. -/
def sixNodeOneExternalCoreRestriction
    (v : Option (Fin 6) → ℝ) : Fin 6 → ℝ :=
  fun i ↦ v (some i)

@[simp] theorem sixNodeOneExternalSpectrum_none
    (lam : Fin 6 → ℝ) (h : ℝ) :
    sixNodeOneExternalSpectrum lam h none = h := rfl

@[simp] theorem sixNodeOneExternalSpectrum_some
    (lam : Fin 6 → ℝ) (h : ℝ) (i : Fin 6) :
    sixNodeOneExternalSpectrum lam h (some i) = lam i := rfl

@[simp] theorem sixNodeOneExternalZeroExtension_none
    (v : Fin 6 → ℝ) :
    sixNodeOneExternalZeroExtension v none = 0 := rfl

@[simp] theorem sixNodeOneExternalZeroExtension_some
    (v : Fin 6 → ℝ) (i : Fin 6) :
    sixNodeOneExternalZeroExtension v (some i) = v i := rfl

@[simp] theorem sixNodeOneExternalCoreRestriction_zeroExtension
    (v : Fin 6 → ℝ) :
    sixNodeOneExternalCoreRestriction (sixNodeOneExternalZeroExtension v) = v := by
  rfl

theorem sum_sixNodeOneExternalZeroExtension_mul
    (v : Fin 6 → ℝ) (g : Option (Fin 6) → ℝ) :
    ∑ i : Option (Fin 6), sixNodeOneExternalZeroExtension v i * g i =
      ∑ i : Fin 6, v i * g (some i) := by
  simp [Fintype.sum_option]

theorem finiteMomentGram_sixNodeOneExternalZeroExtension
    (r : ℕ) (lam v : Fin 6 → ℝ) (h : ℝ) :
    finiteMomentGram r (sixNodeOneExternalSpectrum lam h)
        (sixNodeOneExternalZeroExtension v) =
      finiteMomentGram r lam v := by
  ext j k
  simp [finiteMomentGram, Fintype.sum_option]

theorem generalMonicMomentTail_sixNodeOneExternalZeroExtension
    (r : ℕ) (lam v : Fin 6 → ℝ) (h : ℝ) :
    generalMonicMomentTail r (sixNodeOneExternalSpectrum lam h)
        (sixNodeOneExternalZeroExtension v) =
      generalMonicMomentTail r lam v := by
  funext j
  simp [generalMonicMomentTail, Fintype.sum_option]

theorem generalMonicCoefficients_sixNodeOneExternalZeroExtension
    (r : ℕ) (lam v : Fin 6 → ℝ) (h : ℝ) :
    generalMonicCoefficients r (sixNodeOneExternalSpectrum lam h)
        (sixNodeOneExternalZeroExtension v) =
      generalMonicCoefficients r lam v := by
  unfold generalMonicCoefficients
  rw [finiteMomentGram_sixNodeOneExternalZeroExtension,
    generalMonicMomentTail_sixNodeOneExternalZeroExtension]

theorem threeStepWeightPolynomial_sixNodeOneExternalZeroExtension
    (lam v : Fin 6 → ℝ) (h : ℝ) :
    threeStepWeightPolynomial (sixNodeOneExternalSpectrum lam h)
        (sixNodeOneExternalZeroExtension v) =
      threeStepWeightPolynomial lam v := by
  unfold threeStepWeightPolynomial
  rw [generalMonicCoefficients_sixNodeOneExternalZeroExtension]

theorem threeStepWeightPolynomial_eq_sixNodeCanonicalCubic
    (lam v : Fin 6 → ℝ) :
    threeStepWeightPolynomial lam v = sixNodeCanonicalCubic lam v := by
  rfl

theorem threeStepWeightEnergy_sixNodeOneExternalZeroExtension
    (lam v : Fin 6 → ℝ) (h : ℝ) :
    threeStepWeightEnergy (sixNodeOneExternalSpectrum lam h)
        (sixNodeOneExternalZeroExtension v) =
      threeStepWeightEnergy lam v := by
  unfold threeStepWeightEnergy cubicMonicEnergy
  rw [generalMonicCoefficients_sixNodeOneExternalZeroExtension]
  simp [Fintype.sum_option, sixNodeOneExternalSpectrum,
    sixNodeOneExternalZeroExtension]

theorem threeStepReproducingKernelPolynomial_sixNodeOneExternalZeroExtension
    (lam v : Fin 6 → ℝ) (h external : ℝ) :
    threeStepReproducingKernelPolynomial
        (sixNodeOneExternalSpectrum lam external)
        (sixNodeOneExternalZeroExtension v) h =
      threeStepReproducingKernelPolynomial lam v h := by
  unfold threeStepReproducingKernelPolynomial
    finiteReproducingKernelCoefficients
  rw [finiteMomentGram_sixNodeOneExternalZeroExtension]

theorem threeStepUnnormalizedNextWeight_sixNodeOneExternalZeroExtension
    (lam v : Fin 6 → ℝ) (h : ℝ) :
    threeStepUnnormalizedNextWeight (sixNodeOneExternalSpectrum lam h)
        (sixNodeOneExternalZeroExtension v) =
      sixNodeOneExternalZeroExtension
        (threeStepUnnormalizedNextWeight lam v) := by
  funext i
  cases i with
  | none => simp [threeStepUnnormalizedNextWeight]
  | some i =>
      simp [threeStepUnnormalizedNextWeight,
        threeStepWeightPolynomial_sixNodeOneExternalZeroExtension]

theorem threeStepNormalizedPartnerReproducingKernel_sixNodeOneExternalZeroExtension
    (lam v : Fin 6 → ℝ) (C0 h external : ℝ) :
    threeStepNormalizedPartnerReproducingKernel
        (sixNodeOneExternalSpectrum lam external)
        (sixNodeOneExternalZeroExtension v) C0 h =
      threeStepNormalizedPartnerReproducingKernel lam v C0 h := by
  unfold threeStepNormalizedPartnerReproducingKernel
  rw [threeStepUnnormalizedNextWeight_sixNodeOneExternalZeroExtension,
    threeStepReproducingKernelPolynomial_sixNodeOneExternalZeroExtension]

/-- The normalized partner kernel reproduces quadratics against the actual
one-step normalized weight. This is the type-generic content of the
normalization. -/
theorem threeStepNormalizedPartnerKernel_moment_weightMap
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam w : ι → ℝ} {C0 h : ℝ}
    (hC0 : C0 ≠ 0)
    (henergy : threeStepWeightEnergy lam w = C0)
    (hdetRaw : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (j : Fin 3) :
    finitePolynomialMoment lam (threeStepWeightMap lam w)
        (threeStepNormalizedPartnerReproducingKernel lam w C0 h) (j : ℕ) =
      h ^ (j : ℕ) := by
  have hmap (i : ι) : threeStepWeightMap lam w i =
      threeStepUnnormalizedNextWeight lam w i / C0 := by
    simp [threeStepWeightMap, threeStepUnnormalizedNextWeight,
      threeStepWeightPolynomial_eval, henergy]
  have hraw := threeStepReproducingKernelPolynomial_moment lam
    (threeStepUnnormalizedNextWeight lam w) h hdetRaw j
  calc
    finitePolynomialMoment lam (threeStepWeightMap lam w)
        (threeStepNormalizedPartnerReproducingKernel lam w C0 h) (j : ℕ) =
      finitePolynomialMoment lam
        (threeStepUnnormalizedNextWeight lam w)
        (threeStepReproducingKernelPolynomial lam
          (threeStepUnnormalizedNextWeight lam w) h) (j : ℕ) := by
        unfold finitePolynomialMoment
          threeStepNormalizedPartnerReproducingKernel
        simp only [eval_mul, eval_C]
        apply Finset.sum_congr rfl
        intro i _
        rw [hmap i]
        field_simp [hC0]
    _ = h ^ (j : ℕ) := hraw

/-- The degree-two moment Gram matrix is nonsingular at a positive six-node
weight. -/
theorem sixNode_finiteMomentGram_two_det_ne_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i) :
    (finiteMomentGram 2 lam w).det ≠ 0 := by
  let node : Fin 2 → Fin 6 := fun j ↦ ⟨j, by omega⟩
  have hnode : Function.Injective node := by
    intro j k hjk
    apply Fin.ext
    exact congrArg (fun x : Fin 6 ↦ x.val) hjk
  apply finiteMomentGram_det_ne_zero_of_positive_subsystem lam w node
  · exact hlam.comp hnode
  · exact fun i ↦ (hw i).le
  · exact fun j ↦ hw (node j)

/-! ## First variations commute with zero extension -/

/-- The coefficientwise monic-cubic derivative is unchanged when both the
base weight and its direction are extended by zero. -/
theorem threeStepWeightPolynomialVariation_sixNodeOneExternalZeroExtension
    {lam v z : Fin 6 → ℝ} (h : ℝ)
    (hdet : (finiteMomentGram 3 lam v).det ≠ 0) :
    threeStepWeightPolynomialVariation
        (sixNodeOneExternalSpectrum lam h)
        (sixNodeOneExternalZeroExtension v)
        (sixNodeOneExternalZeroExtension z) =
      threeStepWeightPolynomialVariation lam v z := by
  apply Polynomial.funext
  intro t
  have hdetAmbient :
      (finiteMomentGram 3 (sixNodeOneExternalSpectrum lam h)
        (sixNodeOneExternalZeroExtension v)).det ≠ 0 := by
    simpa [finiteMomentGram_sixNodeOneExternalZeroExtension] using hdet
  have hamb := hasDerivAt_threeStepWeightPolynomial_eval_affineLine
    (lam := sixNodeOneExternalSpectrum lam h)
    (w := sixNodeOneExternalZeroExtension v)
    (z := sixNodeOneExternalZeroExtension z) hdetAmbient t
  have hcore := hasDerivAt_threeStepWeightPolynomial_eval_affineLine
    (lam := lam) (w := v) (z := z) hdet t
  have hcurves :
      (fun s : ℝ ↦
        (threeStepWeightPolynomial (sixNodeOneExternalSpectrum lam h)
          (fun i ↦ sixNodeOneExternalZeroExtension v i +
            s * sixNodeOneExternalZeroExtension z i)).eval t) =
      (fun s : ℝ ↦
        (threeStepWeightPolynomial lam
          (fun i ↦ v i + s * z i)).eval t) := by
    funext s
    have hline :
        (fun i ↦ sixNodeOneExternalZeroExtension v i +
            s * sixNodeOneExternalZeroExtension z i) =
          sixNodeOneExternalZeroExtension (fun i ↦ v i + s * z i) := by
      funext i
      cases i <;> simp
    rw [hline, threeStepWeightPolynomial_sixNodeOneExternalZeroExtension]
  rw [hcurves] at hamb
  exact hamb.unique hcore

theorem threeStepWeightPolynomialVariation_eq_sixNodeCubicDirectionalVariation
    (lam v z : Fin 6 → ℝ) :
    threeStepWeightPolynomialVariation lam v z =
      sixNodeCubicDirectionalVariation (sixNodeCanonicalCubic lam) v z := by
  rfl

theorem sixNodeOneExternalZeroExtension_coreRestriction_eq
    {v : Option (Fin 6) → ℝ} (hv : v none = 0) :
    sixNodeOneExternalZeroExtension
        (sixNodeOneExternalCoreRestriction v) = v := by
  funext i
  cases i with
  | none => simpa using hv.symm
  | some i => rfl

theorem threeStepExternalReturnedCoreDirection_none_of_base_zero
    {lam w z : Option (Fin 6) → ℝ} {C0 : ℝ}
    (hw : w none = 0) :
    threeStepExternalReturnedCoreDirection lam w z C0 none = 0 := by
  simp [threeStepExternalReturnedCoreDirection, hw]

theorem threeStepExternalReturnedPartnerDirection_none_of_base_zero
    {lam w z : Option (Fin 6) → ℝ} {C0 : ℝ}
    (hw : w none = 0) :
    threeStepExternalReturnedPartnerDirection lam w z C0 none = 0 := by
  simp [threeStepExternalReturnedPartnerDirection,
    threeStepExternalReturnedCoreDirection, hw]

/-- Once the returned ambient direction has shed its external coordinate,
its cubic first variation is the six-node core variation. -/
theorem threeStepWeightPolynomialVariation_returnedCore_restrict
    {lam w : Fin 6 → ℝ} (h : ℝ)
    {z : Option (Fin 6) → ℝ} {C0 : ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    let lam₇ := sixNodeOneExternalSpectrum lam h
    let w₇ := sixNodeOneExternalZeroExtension w
    let zOut₇ := threeStepExternalReturnedCoreDirection lam₇ w₇ z C0
    threeStepWeightPolynomialVariation lam₇ w₇ zOut₇ =
      threeStepWeightPolynomialVariation lam w
        (sixNodeOneExternalCoreRestriction zOut₇) := by
  dsimp only
  let zOut₇ := threeStepExternalReturnedCoreDirection
    (sixNodeOneExternalSpectrum lam h)
    (sixNodeOneExternalZeroExtension w) z C0
  have hznone : zOut₇ none = 0 := by
    exact threeStepExternalReturnedCoreDirection_none_of_base_zero rfl
  have hzext : sixNodeOneExternalZeroExtension
      (sixNodeOneExternalCoreRestriction zOut₇) = zOut₇ :=
    sixNodeOneExternalZeroExtension_coreRestriction_eq hznone
  change threeStepWeightPolynomialVariation
      (sixNodeOneExternalSpectrum lam h)
      (sixNodeOneExternalZeroExtension w) zOut₇ =
    threeStepWeightPolynomialVariation lam w
      (sixNodeOneExternalCoreRestriction zOut₇)
  rw [← hzext]
  exact threeStepWeightPolynomialVariation_sixNodeOneExternalZeroExtension
    h hdet

/-- The induced returned partner direction is also supported on the six-node
core, and its ambient cubic variation restricts exactly. -/
theorem threeStepWeightPolynomialVariation_returnedPartner_restrict
    {lam w : Fin 6 → ℝ} (h : ℝ)
    {z : Option (Fin 6) → ℝ} {C0 : ℝ}
    (hdetRaw :
      (finiteMomentGram 3 lam
        (threeStepUnnormalizedNextWeight lam w)).det ≠ 0) :
    let lam₇ := sixNodeOneExternalSpectrum lam h
    let w₇ := sixNodeOneExternalZeroExtension w
    let raw₇ := threeStepUnnormalizedNextWeight lam₇ w₇
    let zPartner₇ :=
      threeStepExternalReturnedPartnerDirection lam₇ w₇ z C0
    threeStepWeightPolynomialVariation lam₇ raw₇ zPartner₇ =
      threeStepWeightPolynomialVariation lam
        (threeStepUnnormalizedNextWeight lam w)
        (sixNodeOneExternalCoreRestriction zPartner₇) := by
  dsimp only
  let lam₇ := sixNodeOneExternalSpectrum lam h
  let w₇ := sixNodeOneExternalZeroExtension w
  let raw₇ := threeStepUnnormalizedNextWeight lam₇ w₇
  let zPartner₇ :=
    threeStepExternalReturnedPartnerDirection lam₇ w₇ z C0
  have hraw : raw₇ = sixNodeOneExternalZeroExtension
      (threeStepUnnormalizedNextWeight lam w) := by
    exact threeStepUnnormalizedNextWeight_sixNodeOneExternalZeroExtension
      lam w h
  have hznone : zPartner₇ none = 0 := by
    exact threeStepExternalReturnedPartnerDirection_none_of_base_zero rfl
  have hzext : sixNodeOneExternalZeroExtension
      (sixNodeOneExternalCoreRestriction zPartner₇) = zPartner₇ :=
    sixNodeOneExternalZeroExtension_coreRestriction_eq hznone
  change threeStepWeightPolynomialVariation
      (sixNodeOneExternalSpectrum lam h) raw₇ zPartner₇ =
    threeStepWeightPolynomialVariation lam
      (threeStepUnnormalizedNextWeight lam w)
      (sixNodeOneExternalCoreRestriction zPartner₇)
  rw [hraw, ← hzext]
  exact threeStepWeightPolynomialVariation_sixNodeOneExternalZeroExtension
    h hdetRaw

/-! ## Removing the harmless normalization of the partner measure -/

/-- A canonical monic cubic is invariant under the positive common scaling
which relates the raw squared-weight update to the normalized update. -/
theorem threeStepWeightPolynomial_unnormalizedNext_eq_normalized_of_positive_regular
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0) :
    threeStepWeightPolynomial lam
        (threeStepUnnormalizedNextWeight lam w) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam w) := by
  let raw := threeStepUnnormalizedNextWeight lam w
  let next := threeStepWeightMap lam w
  let H := threeStepWeightEnergy lam w
  have hH : 0 < H := by
    simpa [H] using sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hrawPos : ∀ i, 0 < raw i := by
    intro i
    dsimp [raw, threeStepUnnormalizedNextWeight]
    exact mul_pos (hw i) (sq_pos_of_ne_zero (by
      simpa [threeStepWeightPolynomial_eval] using heval i))
  have hnextPos : ∀ i, 0 < next i := by
    intro i
    dsimp [next]
    exact threeStepWeightMap_pos (hw i) (heval i) hH
  have hdetRaw : (finiteMomentGram 3 lam raw).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hrawPos
  have hdetNext : (finiteMomentGram 3 lam next).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hnextPos
  have hscale (i : Fin 6) : raw i = H * next i := by
    dsimp [raw, next, threeStepUnnormalizedNextWeight,
      threeStepWeightMap]
    rw [threeStepWeightPolynomial_eval]
    change w i * threeStepWeightEval lam w (lam i) ^ 2 =
      H * (w i * threeStepWeightEval lam w (lam i) ^ 2 / H)
    rw [mul_comm H, div_mul_cancel₀ _ hH.ne']
  have horth (j : Fin 3) :
      ∑ i : Fin 6, raw i *
          generalMonicEval 3 (generalMonicCoefficients 3 lam next) (lam i) *
            lam i ^ (j : ℕ) = 0 := by
    calc
      _ = H * ∑ i : Fin 6, next i *
          generalMonicEval 3 (generalMonicCoefficients 3 lam next) (lam i) *
            lam i ^ (j : ℕ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [hscale]
        ring
      _ = 0 := by
        rw [generalMonicCoefficients_orthogonal 3 lam next hdetNext j]
        ring
  have hcoeff : generalMonicCoefficients 3 lam raw =
      generalMonicCoefficients 3 lam next := by
    exact (generalMonicCoefficients_eq_of_orthogonal hdetRaw horth).symm
  simpa [raw, next, threeStepWeightPolynomial, threeStepLimitPolynomial,
    sixNodeCanonicalCubic, hcoeff]

/-- The displayed raw partner direction is the actual derivative of the
unnormalized squared-weight update. -/
theorem hasDerivAt_threeStepUnnormalizedNextWeight_affineLine
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i) :
    HasDerivAt
      (fun s ↦ threeStepUnnormalizedNextWeight lam
        (sixNodeAffineWeightLine w z s))
      (threeStepUnnormalizedNextWeightVariation lam w z) 0 := by
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree
        (sixNodeCanonicalCubic lam (sixNodeAffineWeightLine w z s)) 3 :=
    Filter.Eventually.of_forall fun _ ↦
      sixNodeCanonicalCubic_isMonicOfDegree lam _
  have hdiff (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (sixNodeCanonicalCubic lam v).coeff (j : ℕ)) w :=
    (contDiffAt_sixNodeCanonicalCubic_coeff hdet j).differentiableAt (by simp)
  apply hasDerivAt_pi.2
  intro i
  have hp := hasDerivAt_monicCubicFamily_eval_alongLine
    hmono hdiff (lam i)
  have h := (hasDerivAt_sixNodeAffineWeightLine_apply w z i).mul (hp.pow 2)
  have heq :
      (fun s ↦ threeStepUnnormalizedNextWeight lam
        (sixNodeAffineWeightLine w z s) i) =ᶠ[nhds 0]
      ((fun s ↦ sixNodeAffineWeightLine w z s i) *
        (fun s ↦ (sixNodeCanonicalCubic lam
          (sixNodeAffineWeightLine w z s)).eval (lam i)) ^ 2) := by
    filter_upwards [] with s
    simp [threeStepUnnormalizedNextWeight,
      threeStepWeightPolynomial_eq_sixNodeCanonicalCubic]
  apply (h.congr_of_eventuallyEq heq).congr_deriv
  simp [threeStepUnnormalizedNextWeightVariation,
    threeStepWeightPolynomial_eq_sixNodeCanonicalCubic,
    threeStepWeightPolynomialVariation_eq_sixNodeCubicDirectionalVariation,
    sixNodeAffineWeightLine_zero]
  ring

/-- Differentiating the raw partner measure or its normalized version gives
the same monic-cubic first variation.  This is the precise normalization
bridge between the Uvarov return jet and the actual six-node map. -/
theorem threeStepWeightPolynomialVariation_unnormalizedNext_eq_composed
    {lam w z : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0) :
    threeStepWeightPolynomialVariation lam
        (threeStepUnnormalizedNextWeight lam w)
        (threeStepUnnormalizedNextWeightVariation lam w z) =
      sixNodeCubicDirectionalVariation
        (fun v ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam v)) w z := by
  let raw := threeStepUnnormalizedNextWeight lam w
  let zraw := threeStepUnnormalizedNextWeightVariation lam w z
  let next := threeStepWeightMap lam w
  have hH : 0 < threeStepWeightEnergy lam w :=
    sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hrawPos : ∀ i, 0 < raw i := by
    intro i
    dsimp [raw, threeStepUnnormalizedNextWeight]
    exact mul_pos (hw i) (sq_pos_of_ne_zero (by
      simpa [threeStepWeightPolynomial_eval] using heval i))
  have hnextPos : ∀ i, 0 < next i := by
    intro i
    exact threeStepWeightMap_pos (hw i) (heval i) hH
  have hdet : (finiteMomentGram 3 lam w).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hdetRaw : (finiteMomentGram 3 lam raw).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hrawPos
  have hdetNext : (finiteMomentGram 3 lam next).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hnextPos
  have hrawCurve := hasDerivAt_threeStepUnnormalizedNextWeight_affineLine
    (z := z) hlam hw
  have hrawCoeffDiff (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦ (threeStepWeightPolynomial lam v).coeff (j : ℕ)) raw := by
    have hj :=
      (contDiffAt_sixNodeCanonicalCubic_coeff hdetRaw j).differentiableAt
        (by simp)
    simpa only [threeStepWeightPolynomial_eq_sixNodeCanonicalCubic] using hj
  have hmap : ContDiffAt ℝ ⊤ (threeStepWeightMap lam) w :=
    contDiffAt_threeStepWeightMap lam hdet hH.ne'
  have hnormCoeffDiff (j : Fin 3) : DifferentiableAt ℝ
      (fun v ↦
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam v)).coeff
          (j : ℕ)) w := by
    exact ContDiffAt.differentiableAt
      ((contDiffAt_sixNodeCanonicalCubic_coeff hdetNext j).comp w hmap)
      (by simp)
  have hpos := eventually_sixNodeAffineWeightLine_positive (z := z) hw
  have hregular := eventually_sixNodeAffineWeightLine_regular
    (z := z) hlam hw heval
  have hcoeff (j : Fin 3) :
      (fderiv ℝ
        (fun v ↦ (threeStepWeightPolynomial lam v).coeff (j : ℕ)) raw) zraw =
      (fderiv ℝ
        (fun v ↦
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam v)).coeff
            (j : ℕ)) w) z := by
    have hleft : HasDerivAt
        (fun s ↦ (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam
            (sixNodeAffineWeightLine w z s))).coeff (j : ℕ))
        ((fderiv ℝ
          (fun v ↦ (threeStepWeightPolynomial lam v).coeff (j : ℕ)) raw)
            zraw) 0 := by
      simpa [raw, zraw, Function.comp_def, sixNodeAffineWeightLine_zero] using
        (hrawCoeffDiff j).hasFDerivAt.comp_hasDerivAt_of_eq 0 hrawCurve
          (by simp [raw, sixNodeAffineWeightLine_zero])
    have hright : HasDerivAt
        (fun s ↦
          (sixNodeCanonicalCubic lam
            (threeStepWeightMap lam (sixNodeAffineWeightLine w z s))).coeff
              (j : ℕ))
        ((fderiv ℝ
          (fun v ↦
            (sixNodeCanonicalCubic lam (threeStepWeightMap lam v)).coeff
              (j : ℕ)) w) z) 0 := by
      simpa using
        DifferentiableAt.hasDerivAt_comp_sixNodeAffineWeightLine
          (z := z) (hnormCoeffDiff j)
    have heq :
        (fun s ↦ (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam
            (sixNodeAffineWeightLine w z s))).coeff (j : ℕ)) =ᶠ[nhds 0]
        (fun s ↦
          (sixNodeCanonicalCubic lam
            (threeStepWeightMap lam (sixNodeAffineWeightLine w z s))).coeff
              (j : ℕ)) := by
      filter_upwards [hpos, hregular] with s hs hr
      exact congrArg (fun P : Polynomial ℝ ↦ P.coeff (j : ℕ))
        (threeStepWeightPolynomial_unnormalizedNext_eq_normalized_of_positive_regular
          hlam hs hr)
    exact hleft.unique (hright.congr_of_eventuallyEq heq)
  have hcoeff' (j : Fin 3) :
      (fderiv ℝ
        (fun v ↦ (threeStepWeightPolynomial lam v).coeff (j : ℕ))
          (threeStepUnnormalizedNextWeight lam w))
          (threeStepUnnormalizedNextWeightVariation lam w z) =
      (fderiv ℝ
        (fun v ↦
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam v)).coeff
            (j : ℕ)) w) z := by
    simpa [raw, zraw] using hcoeff j
  have h2 :
      (fderiv ℝ
        (fun v ↦ (threeStepWeightPolynomial lam v).coeff 2)
          (threeStepUnnormalizedNextWeight lam w))
          (threeStepUnnormalizedNextWeightVariation lam w z) =
      (fderiv ℝ
        (fun v ↦
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam v)).coeff 2)
          w) z := by
    simpa using hcoeff' (2 : Fin 3)
  have h1 :
      (fderiv ℝ
        (fun v ↦ (threeStepWeightPolynomial lam v).coeff 1)
          (threeStepUnnormalizedNextWeight lam w))
          (threeStepUnnormalizedNextWeightVariation lam w z) =
      (fderiv ℝ
        (fun v ↦
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam v)).coeff 1)
          w) z := by
    simpa using hcoeff' (1 : Fin 3)
  have h0 :
      (fderiv ℝ
        (fun v ↦ (threeStepWeightPolynomial lam v).coeff 0)
          (threeStepUnnormalizedNextWeight lam w))
          (threeStepUnnormalizedNextWeightVariation lam w z) =
      (fderiv ℝ
        (fun v ↦
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam v)).coeff 0)
          w) z := by
    simpa using hcoeff' (0 : Fin 3)
  unfold threeStepWeightPolynomialVariation
    sixNodeCubicDirectionalVariation
  simp only [Function.comp_apply]
  rw [h2, h1, h0]

/-! ## The returned ambient jet is the actual core jet -/

theorem sixNodeOneExternalCoreRestriction_returnedPartner_eq_rawVariation
    {lam w : Fin 6 → ℝ} (h : ℝ)
    {z : Option (Fin 6) → ℝ} {C0 : ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    let lam₇ := sixNodeOneExternalSpectrum lam h
    let w₇ := sixNodeOneExternalZeroExtension w
    let zOut₇ := threeStepExternalReturnedCoreDirection lam₇ w₇ z C0
    sixNodeOneExternalCoreRestriction
        (threeStepExternalReturnedPartnerDirection lam₇ w₇ z C0) =
      threeStepUnnormalizedNextWeightVariation lam w
        (sixNodeOneExternalCoreRestriction zOut₇) := by
  dsimp only
  let lam₇ := sixNodeOneExternalSpectrum lam h
  let w₇ := sixNodeOneExternalZeroExtension w
  let zOut₇ := threeStepExternalReturnedCoreDirection lam₇ w₇ z C0
  have hp := threeStepWeightPolynomialVariation_returnedCore_restrict
    (lam := lam) (w := w) h (z := z) (C0 := C0) hdet
  change threeStepWeightPolynomialVariation lam₇ w₇ zOut₇ =
      threeStepWeightPolynomialVariation lam w
        (sixNodeOneExternalCoreRestriction zOut₇) at hp
  funext i
  change threeStepExternalReturnedPartnerDirection lam₇ w₇ z C0 (some i) =
    threeStepUnnormalizedNextWeightVariation lam w
      (sixNodeOneExternalCoreRestriction zOut₇) i
  simp only [threeStepExternalReturnedPartnerDirection,
    threeStepUnnormalizedNextWeightVariation,
    sixNodeOneExternalCoreRestriction, sixNodeOneExternalSpectrum_some,
    sixNodeOneExternalZeroExtension_some]
  change zOut₇ (some i) *
        (threeStepWeightPolynomial lam₇ w₇).eval (lam i) ^ 2 +
      2 * w i * (threeStepWeightPolynomial lam₇ w₇).eval (lam i) *
        (threeStepWeightPolynomialVariation lam₇ w₇ zOut₇).eval (lam i) =
    zOut₇ (some i) * (threeStepWeightPolynomial lam w).eval (lam i) ^ 2 +
      2 * w i * (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomialVariation lam w
          (sixNodeOneExternalCoreRestriction zOut₇)).eval (lam i)
  rw [threeStepWeightPolynomial_sixNodeOneExternalZeroExtension, hp]

/-- The two ambient returned cubic variations are exactly the derivatives
used by the actual six-node factor-coordinate chart after restriction. -/
theorem threeStep_externalReturnedVariations_eq_actualSixNodeVariations
    {lam w : Fin 6 → ℝ} (h : ℝ) {C0 : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (heval : ∀ i, threeStepWeightEval lam w (lam i) ≠ 0) :
    let lam₇ := sixNodeOneExternalSpectrum lam h
    let w₇ := sixNodeOneExternalZeroExtension w
    let insertion₇ := threeStepExternalInsertionDirection w₇ none
    let zOut₇ :=
      threeStepExternalReturnedCoreDirection lam₇ w₇ insertion₇ C0
    let zCore := sixNodeOneExternalCoreRestriction zOut₇
    let pOut₇ := threeStepWeightPolynomialVariation lam₇ w₇ zOut₇
    let qOut₇ := threeStepWeightPolynomialVariation lam₇
      (threeStepUnnormalizedNextWeight lam₇ w₇)
      (threeStepExternalReturnedPartnerDirection lam₇ w₇ insertion₇ C0)
    pOut₇ = sixNodeCubicDirectionalVariation
        (sixNodeCanonicalCubic lam) w zCore ∧
      qOut₇ = sixNodeCubicDirectionalVariation
        (fun v ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam v))
        w zCore := by
  dsimp only
  let lam₇ := sixNodeOneExternalSpectrum lam h
  let w₇ := sixNodeOneExternalZeroExtension w
  let insertion₇ := threeStepExternalInsertionDirection w₇ none
  let zOut₇ :=
    threeStepExternalReturnedCoreDirection lam₇ w₇ insertion₇ C0
  let zCore := sixNodeOneExternalCoreRestriction zOut₇
  let zPartner₇ :=
    threeStepExternalReturnedPartnerDirection lam₇ w₇ insertion₇ C0
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hrawPos : ∀ i, 0 < threeStepUnnormalizedNextWeight lam w i := by
    intro i
    exact mul_pos (hw i) (sq_pos_of_ne_zero (by
      simpa [threeStepWeightPolynomial_eval] using heval i))
  have hdetRaw :
      (finiteMomentGram 3 lam
        (threeStepUnnormalizedNextWeight lam w)).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hrawPos
  have hp := threeStepWeightPolynomialVariation_returnedCore_restrict
    (lam := lam) (w := w) h (z := insertion₇) (C0 := C0) hdet
  have hpartner :=
    sixNodeOneExternalCoreRestriction_returnedPartner_eq_rawVariation
      (lam := lam) (w := w) h (z := insertion₇) (C0 := C0) hdet
  have hq := threeStepWeightPolynomialVariation_returnedPartner_restrict
    (lam := lam) (w := w) h (z := insertion₇) (C0 := C0) hdetRaw
  change sixNodeOneExternalCoreRestriction zPartner₇ =
      threeStepUnnormalizedNextWeightVariation lam w zCore at hpartner
  change threeStepWeightPolynomialVariation lam₇
      (threeStepUnnormalizedNextWeight lam₇ w₇) zPartner₇ =
    threeStepWeightPolynomialVariation lam
      (threeStepUnnormalizedNextWeight lam w)
      (sixNodeOneExternalCoreRestriction zPartner₇) at hq
  have hrawToActual :=
    threeStepWeightPolynomialVariation_unnormalizedNext_eq_composed
      (lam := lam) (w := w) (z := zCore) hlam hw heval
  constructor
  · calc
      threeStepWeightPolynomialVariation lam₇ w₇ zOut₇ =
          threeStepWeightPolynomialVariation lam w zCore := by
            simpa [lam₇, w₇, insertion₇, zOut₇, zCore] using hp
      _ = sixNodeCubicDirectionalVariation
          (sixNodeCanonicalCubic lam) w zCore :=
        threeStepWeightPolynomialVariation_eq_sixNodeCubicDirectionalVariation
          lam w zCore
  · calc
      threeStepWeightPolynomialVariation lam₇
          (threeStepUnnormalizedNextWeight lam₇ w₇) zPartner₇ =
          threeStepWeightPolynomialVariation lam
            (threeStepUnnormalizedNextWeight lam w)
            (sixNodeOneExternalCoreRestriction zPartner₇) := hq
      _ = threeStepWeightPolynomialVariation lam
            (threeStepUnnormalizedNextWeight lam w)
            (threeStepUnnormalizedNextWeightVariation lam w zCore) := by
              rw [hpartner]
      _ = sixNodeCubicDirectionalVariation
          (fun v ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam v))
          w zCore := hrawToActual

/-! ## six-node normal form for the actual returned normal coordinate -/

/-- The differentiated factor identity for one neutral external squared-mass
insertion, with every term tied to the actual six-node coordinate maps.
This is six-node normal form before polynomial division. -/
theorem sixNode_oneExternalReturned_actualFactorJet
    {lam w : Fin 6 → ℝ} (h : ℝ)
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    let H := threeStepWeightEnergy lam w
    let lam₇ := sixNodeOneExternalSpectrum lam h
    let w₇ := sixNodeOneExternalZeroExtension w
    let insertion₇ := threeStepExternalInsertionDirection w₇ none
    let zOut₇ :=
      threeStepExternalReturnedCoreDirection lam₇ w₇ insertion₇ H
    let zCore := sixNodeOneExternalCoreRestriction zOut₇
    let P₇ := threeStepWeightPolynomial lam₇ w₇
    let Q₇ := threeStepWeightPolynomial lam₇
      (threeStepUnnormalizedNextWeight lam₇ w₇)
    let pOut₇ := threeStepWeightPolynomialVariation lam₇ w₇ zOut₇
    let qOut₇ := threeStepWeightPolynomialVariation lam₇
      (threeStepUnnormalizedNextWeight lam₇ w₇)
      (threeStepExternalReturnedPartnerDirection lam₇ w₇ insertion₇ H)
    let K := sixNodeExplicitRecoveredQuadratic lam w
    let deltaU := sixNodeAffinePolynomialDirectionalVariation
      (sixNodeExplicitFactorNormal lam) w zCore
    let deltaK := sixNodeMonicQuadraticDirectionalVariation
      (sixNodeExplicitRecoveredQuadratic lam) w zCore
    let deltaK₁ := sixNodeMonicQuadraticDirectionalVariation
      (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
        (threeStepWeightMap lam v)) w zCore
    let deltaH := (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam
      (threeStepWeightMap lam v)) w) zCore
    K * (pOut₇ * Q₇ + P₇ * qOut₇) =
      sixNodeNodalPolynomial lam * deltaU +
        (Polynomial.C deltaH * K +
          Polynomial.C H * (deltaK₁ - deltaK)) := by
  dsimp only
  let H := threeStepWeightEnergy lam w
  let lam₇ := sixNodeOneExternalSpectrum lam h
  let w₇ := sixNodeOneExternalZeroExtension w
  let insertion₇ := threeStepExternalInsertionDirection w₇ none
  let zOut₇ :=
    threeStepExternalReturnedCoreDirection lam₇ w₇ insertion₇ H
  let zCore := sixNodeOneExternalCoreRestriction zOut₇
  let P₇ := threeStepWeightPolynomial lam₇ w₇
  let Q₇ := threeStepWeightPolynomial lam₇
    (threeStepUnnormalizedNextWeight lam₇ w₇)
  let pOut₇ := threeStepWeightPolynomialVariation lam₇ w₇ zOut₇
  let qOut₇ := threeStepWeightPolynomialVariation lam₇
    (threeStepUnnormalizedNextWeight lam₇ w₇)
    (threeStepExternalReturnedPartnerDirection lam₇ w₇ insertion₇ H)
  let K := sixNodeExplicitRecoveredQuadratic lam w
  let deltaU := sixNodeAffinePolynomialDirectionalVariation
    (sixNodeExplicitFactorNormal lam) w zCore
  let deltaK := sixNodeMonicQuadraticDirectionalVariation
    (sixNodeExplicitRecoveredQuadratic lam) w zCore
  let deltaK₁ := sixNodeMonicQuadraticDirectionalVariation
    (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
      (threeStepWeightMap lam v)) w zCore
  let deltaH := (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam
    (threeStepWeightMap lam v)) w) zCore
  have heval :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hw hfixed
  have hvariations :=
    threeStep_externalReturnedVariations_eq_actualSixNodeVariations
      (lam := lam) (w := w) h (C0 := H) hlam hw heval
  have hp : pOut₇ = sixNodeCubicDirectionalVariation
      (sixNodeCanonicalCubic lam) w zCore := by
    simpa [H, lam₇, w₇, insertion₇, zOut₇, zCore, pOut₇] using
      hvariations.1
  have hq : qOut₇ = sixNodeCubicDirectionalVariation
      (fun v ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam v))
      w zCore := by
    simpa [H, lam₇, w₇, insertion₇, zOut₇, zCore, qOut₇] using
      hvariations.2
  have hP : P₇ = sixNodeCanonicalCubic lam w := by
    calc
      P₇ = threeStepWeightPolynomial lam w := by
        exact threeStepWeightPolynomial_sixNodeOneExternalZeroExtension
          lam w h
      _ = sixNodeCanonicalCubic lam w :=
        threeStepWeightPolynomial_eq_sixNodeCanonicalCubic lam w
  have hQ : Q₇ =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam w) := by
    change threeStepWeightPolynomial lam₇
        (threeStepUnnormalizedNextWeight lam₇ w₇) =
      sixNodeCanonicalCubic lam (threeStepWeightMap lam w)
    calc
      threeStepWeightPolynomial lam₇
          (threeStepUnnormalizedNextWeight lam₇ w₇) =
          threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w) := by
        rw [show threeStepUnnormalizedNextWeight lam₇ w₇ =
            sixNodeOneExternalZeroExtension
              (threeStepUnnormalizedNextWeight lam w) by
          exact threeStepUnnormalizedNextWeight_sixNodeOneExternalZeroExtension
            lam w h]
        exact threeStepWeightPolynomial_sixNodeOneExternalZeroExtension
          lam (threeStepUnnormalizedNextWeight lam w) h
      _ = sixNodeCanonicalCubic lam (threeStepWeightMap lam w) :=
        threeStepWeightPolynomial_unnormalizedNext_eq_normalized_of_positive_regular
          hlam hw heval
  have hactual := sixNode_fixedSheet_factor_directional_identity
    (z := zCore) hlam hw hfixed
  change Polynomial.C H * deltaK + K *
      (sixNodeCubicDirectionalVariation (sixNodeCanonicalCubic lam) w zCore *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) +
        sixNodeCanonicalCubic lam w *
          sixNodeCubicDirectionalVariation
            (fun v ↦ sixNodeCanonicalCubic lam (threeStepWeightMap lam v))
            w zCore) =
    sixNodeNodalPolynomial lam * deltaU +
      Polynomial.C deltaH * K + Polynomial.C H * deltaK₁ at hactual
  change K * (pOut₇ * Q₇ + P₇ * qOut₇) =
    sixNodeNodalPolynomial lam * deltaU +
      (Polynomial.C deltaH * K +
        Polynomial.C H * (deltaK₁ - deltaK))
  rw [hp, hq, hP, hQ]
  linear_combination hactual

/-! ## normal derivative for the actual completion-normal derivative -/

/-- Under the positive affine Jacobi chart, the first derivative of the
actual returned completion normal in one neutral external squared-mass
coordinate is exactly the quotient response `A_h` of the normal derivative. -/
theorem sixNode_oneExternalReturned_actualNormalVariation_eq_affineResponse
    {lam w : Fin 6 → ℝ} {h rho sigma a b c A B f : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hKchart : sixNodeExplicitRecoveredQuadratic lam w =
      sixNodeAffineSecondKind rho sigma)
    (hHP : sixNodeAffinePrecedingNorm rho sigma b c ≠ 0)
    (hHQ : sixNodeAffinePrecedingNorm rho sigma B f ≠ 0)
    (hPchart : sixNodeCanonicalCubic lam w =
      sixNodeAffinePhaseCubic rho sigma a b c)
    (hQchart : sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeAffinePhaseCubic rho sigma A B f)
    (hneutral :
      (sixNodeCanonicalCubic lam w).eval h *
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)).eval h =
          -threeStepWeightEnergy lam w)
    (hCDP :
      Polynomial.C (sixNodeAffinePrecedingNorm rho sigma b c) *
          (Polynomial.X - Polynomial.C h) *
          threeStepReproducingKernelPolynomial lam w h =
        sixNodeAffinePhaseCubic rho sigma a b c *
            Polynomial.C
              ((sixNodeAffinePrecedingQuadratic rho sigma a b c).eval h) -
          sixNodeAffinePrecedingQuadratic rho sigma a b c *
            Polynomial.C
              ((sixNodeAffinePhaseCubic rho sigma a b c).eval h))
    (hCDQ :
      Polynomial.C (sixNodeAffinePrecedingNorm rho sigma B f) *
          (Polynomial.X - Polynomial.C h) *
          threeStepNormalizedPartnerReproducingKernel lam w
            (threeStepWeightEnergy lam w) h =
        sixNodeAffinePhaseCubic rho sigma A B f *
            Polynomial.C
              ((sixNodeAffinePrecedingQuadratic rho sigma A B f).eval h) -
          sixNodeAffinePrecedingQuadratic rho sigma A B f *
            Polynomial.C
              ((sixNodeAffinePhaseCubic rho sigma A B f).eval h)) :
    let H := threeStepWeightEnergy lam w
    let lam₇ := sixNodeOneExternalSpectrum lam h
    let w₇ := sixNodeOneExternalZeroExtension w
    let insertion₇ := threeStepExternalInsertionDirection w₇ none
    let zCore := sixNodeOneExternalCoreRestriction
      (threeStepExternalReturnedCoreDirection lam₇ w₇ insertion₇ H)
    sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w zCore =
      sixNodeAffineExternalResponse rho sigma a b c A B f h := by
  dsimp only
  let H := threeStepWeightEnergy lam w
  let lam₇ := sixNodeOneExternalSpectrum lam h
  let w₇ := sixNodeOneExternalZeroExtension w
  let insertion₇ := threeStepExternalInsertionDirection w₇ none
  let zOut₇ :=
    threeStepExternalReturnedCoreDirection lam₇ w₇ insertion₇ H
  let zCore := sixNodeOneExternalCoreRestriction zOut₇
  let deltaU := sixNodeAffinePolynomialDirectionalVariation
    (sixNodeExplicitFactorNormal lam) w zCore
  let deltaK := sixNodeMonicQuadraticDirectionalVariation
    (sixNodeExplicitRecoveredQuadratic lam) w zCore
  let deltaK₁ := sixNodeMonicQuadraticDirectionalVariation
    (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
      (threeStepWeightMap lam v)) w zCore
  let deltaH := (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam
    (threeStepWeightMap lam v)) w) zCore
  have hH : 0 < H := by
    simpa [H] using sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have heval :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hw hfixed
  have hrawPos : ∀ i, 0 < threeStepUnnormalizedNextWeight lam w i := by
    intro i
    exact mul_pos (hw i) (sq_pos_of_ne_zero (by
      simpa [threeStepWeightPolynomial_eval] using heval i))
  have hdetPcore := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hdetQcore :=
    sixNode_finiteMomentGram_three_det_ne_zero hlam hrawPos
  have hdetP : (finiteMomentGram 3 lam₇ w₇).det ≠ 0 := by
    simpa [lam₇, w₇, finiteMomentGram_sixNodeOneExternalZeroExtension]
      using hdetPcore
  have hraw₇ : threeStepUnnormalizedNextWeight lam₇ w₇ =
      sixNodeOneExternalZeroExtension
        (threeStepUnnormalizedNextWeight lam w) := by
    simpa [lam₇, w₇] using
      threeStepUnnormalizedNextWeight_sixNodeOneExternalZeroExtension
        lam w h
  have hdetQ :
      (finiteMomentGram 3 lam₇
        (threeStepUnnormalizedNextWeight lam₇ w₇)).det ≠ 0 := by
    rw [hraw₇]
    simpa [lam₇, finiteMomentGram_sixNodeOneExternalZeroExtension]
      using hdetQcore
  have hP₇ : threeStepWeightPolynomial lam₇ w₇ =
      sixNodeCanonicalCubic lam w := by
    calc
      threeStepWeightPolynomial lam₇ w₇ =
          threeStepWeightPolynomial lam w := by
        simpa [lam₇, w₇] using
          threeStepWeightPolynomial_sixNodeOneExternalZeroExtension lam w h
      _ = sixNodeCanonicalCubic lam w :=
        threeStepWeightPolynomial_eq_sixNodeCanonicalCubic lam w
  have hQ₇ : threeStepWeightPolynomial lam₇
      (threeStepUnnormalizedNextWeight lam₇ w₇) =
        sixNodeCanonicalCubic lam (threeStepWeightMap lam w) := by
    rw [hraw₇]
    calc
      threeStepWeightPolynomial lam₇
          (sixNodeOneExternalZeroExtension
            (threeStepUnnormalizedNextWeight lam w)) =
          threeStepWeightPolynomial lam
            (threeStepUnnormalizedNextWeight lam w) := by
        simpa [lam₇] using
          threeStepWeightPolynomial_sixNodeOneExternalZeroExtension
            lam (threeStepUnnormalizedNextWeight lam w) h
      _ = sixNodeCanonicalCubic lam (threeStepWeightMap lam w) :=
        threeStepWeightPolynomial_unnormalizedNext_eq_normalized_of_positive_regular
          hlam hw heval
  have hcore : ∀ i, i ≠ none →
      (threeStepWeightPolynomial lam₇ w₇).eval (lam₇ i) *
        (threeStepWeightPolynomial lam₇
          (threeStepUnnormalizedNextWeight lam₇ w₇)).eval (lam₇ i) = H := by
    intro i hi
    cases i with
    | none => exact (hi rfl).elim
    | some i =>
        simpa [hP₇, hQ₇, lam₇, H] using
          sixNode_product_at_nodes_of_fixedSheet hfixed i
  have hneutral₇ :
      (threeStepWeightPolynomial lam₇ w₇).eval (lam₇ none) *
        (threeStepWeightPolynomial lam₇
          (threeStepUnnormalizedNextWeight lam₇ w₇)).eval (lam₇ none) = -H := by
    simpa [hP₇, hQ₇, lam₇, H] using hneutral
  have hfactor :
      threeStepWeightPolynomial lam₇ w₇ *
          threeStepWeightPolynomial lam₇
            (threeStepUnnormalizedNextWeight lam₇ w₇) -
        Polynomial.C H = sixNodeNodalPolynomial lam := by
    rw [hP₇, hQ₇]
    linear_combination hfixed
  have hCDP₇ :
      Polynomial.C (sixNodeAffinePrecedingNorm rho sigma b c) *
          (Polynomial.X - Polynomial.C (lam₇ none)) *
          threeStepReproducingKernelPolynomial lam₇ w₇ (lam₇ none) =
        threeStepWeightPolynomial lam₇ w₇ *
            Polynomial.C
              ((sixNodeAffinePrecedingQuadratic rho sigma a b c).eval
                (lam₇ none)) -
          sixNodeAffinePrecedingQuadratic rho sigma a b c *
            Polynomial.C
              ((threeStepWeightPolynomial lam₇ w₇).eval (lam₇ none)) := by
    rw [hP₇, hPchart]
    simp only [lam₇, sixNodeOneExternalSpectrum_none]
    rw [show threeStepReproducingKernelPolynomial lam₇ w₇ h =
        threeStepReproducingKernelPolynomial lam w h by
      simpa [lam₇, w₇] using
        threeStepReproducingKernelPolynomial_sixNodeOneExternalZeroExtension
          lam w h h]
    exact hCDP
  have hCDQ₇ :
      Polynomial.C (sixNodeAffinePrecedingNorm rho sigma B f) *
          (Polynomial.X - Polynomial.C (lam₇ none)) *
          threeStepNormalizedPartnerReproducingKernel lam₇ w₇ H (lam₇ none) =
        threeStepWeightPolynomial lam₇
              (threeStepUnnormalizedNextWeight lam₇ w₇) *
            Polynomial.C
              ((sixNodeAffinePrecedingQuadratic rho sigma A B f).eval
                (lam₇ none)) -
          sixNodeAffinePrecedingQuadratic rho sigma A B f *
            Polynomial.C
              ((threeStepWeightPolynomial lam₇
                (threeStepUnnormalizedNextWeight lam₇ w₇)).eval
                  (lam₇ none)) := by
    rw [hQ₇, hQchart]
    simp only [lam₇, sixNodeOneExternalSpectrum_none]
    rw [show threeStepNormalizedPartnerReproducingKernel lam₇ w₇ H h =
        threeStepNormalizedPartnerReproducingKernel lam w H h by
      simpa [lam₇, w₇] using
        threeStepNormalizedPartnerReproducingKernel_sixNodeOneExternalZeroExtension
          lam w H h h]
    simpa [H] using hCDQ
  have hfactorJet := sixNode_oneExternalReturned_actualFactorJet
    (lam := lam) (w := w) h hlam hw hfixed
  change
    let H := threeStepWeightEnergy lam w
    let lam₇ := sixNodeOneExternalSpectrum lam h
    let w₇ := sixNodeOneExternalZeroExtension w
    let insertion₇ := threeStepExternalInsertionDirection w₇ none
    let zOut₇ :=
      threeStepExternalReturnedCoreDirection lam₇ w₇ insertion₇ H
    let zCore := sixNodeOneExternalCoreRestriction zOut₇
    let P₇ := threeStepWeightPolynomial lam₇ w₇
    let Q₇ := threeStepWeightPolynomial lam₇
      (threeStepUnnormalizedNextWeight lam₇ w₇)
    let pOut₇ := threeStepWeightPolynomialVariation lam₇ w₇ zOut₇
    let qOut₇ := threeStepWeightPolynomialVariation lam₇
      (threeStepUnnormalizedNextWeight lam₇ w₇)
      (threeStepExternalReturnedPartnerDirection lam₇ w₇ insertion₇ H)
    let K := sixNodeExplicitRecoveredQuadratic lam w
    let deltaU := sixNodeAffinePolynomialDirectionalVariation
      (sixNodeExplicitFactorNormal lam) w zCore
    let deltaK := sixNodeMonicQuadraticDirectionalVariation
      (sixNodeExplicitRecoveredQuadratic lam) w zCore
    let deltaK₁ := sixNodeMonicQuadraticDirectionalVariation
      (fun v ↦ sixNodeExplicitRecoveredQuadratic lam
        (threeStepWeightMap lam v)) w zCore
    let deltaH := (fderiv ℝ (fun v ↦ threeStepWeightEnergy lam
      (threeStepWeightMap lam v)) w) zCore
    K * (pOut₇ * Q₇ + P₇ * qOut₇) =
      sixNodeNodalPolynomial lam * deltaU +
        (Polynomial.C deltaH * K +
          Polynomial.C H * (deltaK₁ - deltaK)) at hfactorJet
  have hresult :=
    threeStep_externalReturnedSixNodeNormalVariation_eq_affineResponse
      (lam := lam₇) (w := w₇) none
      (C0 := H) (rho := rho) (sigma := sigma)
      (a := a) (b := b) (c := c) (A := A) (B := B) (f := f)
      (deltaH := deltaH) (D := sixNodeNodalPolynomial lam)
      (deltaU := deltaU) (deltaK := deltaK) (deltaK1 := deltaK₁)
      hH.ne' hdetP hdetQ rfl hcore hneutral₇
      (sixNodeNodalPolynomial_isMonicOfDegree lam)
      (sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _)
      (sixNodeMonicQuadraticDirectionalVariation_natDegree_le_one _ _ _)
      hHP hHQ (hP₇.trans hPchart) (hQ₇.trans hQchart)
      hfactor hCDP₇ hCDQ₇ (by
        simpa [H, lam₇, w₇, insertion₇, zOut₇, zCore,
          deltaU, deltaK, deltaK₁, deltaH, hKchart] using hfactorJet)
  simpa [H, lam₇, w₇, insertion₇, zOut₇, zCore, deltaU] using hresult

/-- The same bridge with the two Christoffel--Darboux identities
discharged from canonical preceding-quadratic chart data. -/
theorem sixNode_oneExternalReturned_actualNormalVariation_eq_affineResponse_of_jacobiChart
    {lam w : Fin 6 → ℝ} {h rho sigma a b c A B f : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hKchart : sixNodeExplicitRecoveredQuadratic lam w =
      sixNodeAffineSecondKind rho sigma)
    (hHP : sixNodeAffinePrecedingNorm rho sigma b c ≠ 0)
    (hHQ : sixNodeAffinePrecedingNorm rho sigma B f ≠ 0)
    (hPchart : sixNodeCanonicalCubic lam w =
      sixNodeAffinePhaseCubic rho sigma a b c)
    (hQchart : sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeAffinePhaseCubic rho sigma A B f)
    (hRchart : twoStepWeightPolynomial lam w =
      sixNodeAffinePrecedingQuadratic rho sigma a b c)
    (hHPchart : twoStepWeightPolynomialEnergy lam w =
      sixNodeAffinePrecedingNorm rho sigma b c)
    (hRQchart : twoStepWeightPolynomial lam (threeStepWeightMap lam w) =
      sixNodeAffinePrecedingQuadratic rho sigma A B f)
    (hHQchart : twoStepWeightPolynomialEnergy lam
        (threeStepWeightMap lam w) =
      sixNodeAffinePrecedingNorm rho sigma B f)
    (hneutral :
      (sixNodeCanonicalCubic lam w).eval h *
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)).eval h =
          -threeStepWeightEnergy lam w) :
    let H := threeStepWeightEnergy lam w
    let lam₇ := sixNodeOneExternalSpectrum lam h
    let w₇ := sixNodeOneExternalZeroExtension w
    let insertion₇ := threeStepExternalInsertionDirection w₇ none
    let zCore := sixNodeOneExternalCoreRestriction
      (threeStepExternalReturnedCoreDirection lam₇ w₇ insertion₇ H)
    sixNodeAffinePolynomialDirectionalVariation
        (sixNodeExplicitFactorNormal lam) w zCore =
      sixNodeAffineExternalResponse rho sigma a b c A B f h := by
  have hH : 0 < threeStepWeightEnergy lam w :=
    sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have heval :=
    sixNodeCanonicalCubic_eval_ne_zero_of_positive_fixedSheet
      hlam hw hfixed
  have hnextPos : ∀ i, 0 < threeStepWeightMap lam w i := by
    intro i
    exact threeStepWeightMap_pos (hw i) (heval i) hH
  have hrawPos : ∀ i, 0 < threeStepUnnormalizedNextWeight lam w i := by
    intro i
    exact mul_pos (hw i) (sq_pos_of_ne_zero (by
      simpa [threeStepWeightPolynomial_eval] using heval i))
  have hdetP3 := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hdetP2 := sixNode_finiteMomentGram_two_det_ne_zero hlam hw
  have hdetQ3 := sixNode_finiteMomentGram_three_det_ne_zero hlam hnextPos
  have hdetQ2 := sixNode_finiteMomentGram_two_det_ne_zero hlam hnextPos
  have hdetRaw3 := sixNode_finiteMomentGram_three_det_ne_zero hlam hrawPos
  have hCDPraw := threeStepWeightPolynomial_christoffelDarboux
    lam w h hdetP3 hdetP2
  have hCDP :
      Polynomial.C (sixNodeAffinePrecedingNorm rho sigma b c) *
          (Polynomial.X - Polynomial.C h) *
          threeStepReproducingKernelPolynomial lam w h =
        sixNodeAffinePhaseCubic rho sigma a b c *
            Polynomial.C
              ((sixNodeAffinePrecedingQuadratic rho sigma a b c).eval h) -
          sixNodeAffinePrecedingQuadratic rho sigma a b c *
            Polynomial.C
              ((sixNodeAffinePhaseCubic rho sigma a b c).eval h) := by
    rw [hHPchart, hRchart,
      threeStepWeightPolynomial_eq_sixNodeCanonicalCubic,
      hPchart] at hCDPraw
    exact hCDPraw
  let w₁ := threeStepWeightMap lam w
  let Q₁ := threeStepWeightPolynomial lam w₁
  let R₁ := twoStepWeightPolynomial lam w₁
  let kQ := threeStepNormalizedPartnerReproducingKernel lam w
    (threeStepWeightEnergy lam w) h
  have hkQ : kQ.natDegree ≤ 2 := by
    dsimp [kQ, threeStepNormalizedPartnerReproducingKernel]
    exact (Polynomial.natDegree_C_mul_le _ _).trans
      (threeStepReproducingKernelPolynomial_natDegree_le_two
        lam (threeStepUnnormalizedNextWeight lam w) h)
  have hQorth : ∀ j : Fin 3,
      finitePolynomialMoment lam w₁ Q₁ (j : ℕ) = 0 := by
    intro j
    simpa [w₁, Q₁, finitePolynomialMoment,
      threeStepWeightPolynomial_eval, threeStepWeightEval] using
      generalMonicCoefficients_orthogonal 3 lam
        (threeStepWeightMap lam w) hdetQ3 j
  have hRorth : ∀ j : Fin 2,
      finitePolynomialMoment lam w₁ R₁ (j : ℕ) = 0 := by
    intro j
    simpa [w₁, R₁] using
      twoStepWeightPolynomial_orthogonal lam
        (threeStepWeightMap lam w) hdetQ2 j
  have hkQmoment : ∀ j : Fin 3,
      finitePolynomialMoment lam w₁ kQ (j : ℕ) = h ^ (j : ℕ) := by
    intro j
    simpa [w₁, kQ] using
      threeStepNormalizedPartnerKernel_moment_weightMap
        hH.ne' rfl hdetRaw3 j
  have hCDQraw := finite_threeStep_christoffelDarboux
    hdetQ3
    (threeStepWeightPolynomial_isMonicOfDegree lam w₁)
    (twoStepWeightPolynomial_isMonicOfDegree lam w₁)
    hkQ hQorth hRorth hkQmoment
    (H := twoStepWeightPolynomialEnergy lam w₁) (h := h) rfl
  have hQ₁chart : Q₁ =
      sixNodeAffinePhaseCubic rho sigma A B f := by
    simpa [Q₁, w₁,
      threeStepWeightPolynomial_eq_sixNodeCanonicalCubic] using hQchart
  have hCDQ :
      Polynomial.C (sixNodeAffinePrecedingNorm rho sigma B f) *
          (Polynomial.X - Polynomial.C h) *
          threeStepNormalizedPartnerReproducingKernel lam w
            (threeStepWeightEnergy lam w) h =
        sixNodeAffinePhaseCubic rho sigma A B f *
            Polynomial.C
              ((sixNodeAffinePrecedingQuadratic rho sigma A B f).eval h) -
          sixNodeAffinePrecedingQuadratic rho sigma A B f *
            Polynomial.C
              ((sixNodeAffinePhaseCubic rho sigma A B f).eval h) := by
    simpa [w₁, Q₁, R₁, kQ, hQ₁chart, hRQchart, hHQchart]
      using hCDQraw
  exact sixNode_oneExternalReturned_actualNormalVariation_eq_affineResponse
    hlam hw hfixed hKchart hHP hHQ hPchart hQchart hneutral hCDP hCDQ

/-- Normal derivative for the returned completion normal. The hypotheses are
exactly the positive affine-Jacobi chart, the neutral external insertion,
and exclusion of the two common second-kind roots. The external point may
lie in any of the three complementary intervals. -/
theorem sixNode_oneExternalReturned_actualNormalVariation_endpoint_signs
    {lam w : Fin 6 → ℝ} {h rho sigma a b c A B f : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hKchart : sixNodeExplicitRecoveredQuadratic lam w =
      sixNodeAffineSecondKind rho sigma)
    (hPchart : sixNodeCanonicalCubic lam w =
      sixNodeAffinePhaseCubic rho sigma a b c)
    (hQchart : sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeAffinePhaseCubic rho sigma A B f)
    (hneutral :
      (sixNodeCanonicalCubic lam w).eval h *
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)).eval h =
          -threeStepWeightEnergy lam w)
    (hCDP :
      Polynomial.C (sixNodeAffinePrecedingNorm rho sigma b c) *
          (Polynomial.X - Polynomial.C h) *
          threeStepReproducingKernelPolynomial lam w h =
        sixNodeAffinePhaseCubic rho sigma a b c *
            Polynomial.C
              ((sixNodeAffinePrecedingQuadratic rho sigma a b c).eval h) -
          sixNodeAffinePrecedingQuadratic rho sigma a b c *
            Polynomial.C
              ((sixNodeAffinePhaseCubic rho sigma a b c).eval h))
    (hCDQ :
      Polynomial.C (sixNodeAffinePrecedingNorm rho sigma B f) *
          (Polynomial.X - Polynomial.C h) *
          threeStepNormalizedPartnerReproducingKernel lam w
            (threeStepWeightEnergy lam w) h =
        sixNodeAffinePhaseCubic rho sigma A B f *
            Polynomial.C
              ((sixNodeAffinePrecedingQuadratic rho sigma A B f).eval h) -
          sixNodeAffinePrecedingQuadratic rho sigma A B f *
            Polynomial.C
              ((sixNodeAffinePhaseCubic rho sigma A B f).eval h))
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hhrho : h ≠ rho) (hhsigma : h ≠ sigma) :
    let H := threeStepWeightEnergy lam w
    let lam₇ := sixNodeOneExternalSpectrum lam h
    let w₇ := sixNodeOneExternalZeroExtension w
    let insertion₇ := threeStepExternalInsertionDirection w₇ none
    let zCore := sixNodeOneExternalCoreRestriction
      (threeStepExternalReturnedCoreDirection lam₇ w₇ insertion₇ H)
    let deltaU := sixNodeAffinePolynomialDirectionalVariation
      (sixNodeExplicitFactorNormal lam) w zCore
    (((rho < h → 0 < deltaU.eval rho) ∧
        (h < rho → deltaU.eval rho < 0)) ∧
      ((h < sigma → 0 < deltaU.eval sigma) ∧
        (sigma < h → deltaU.eval sigma < 0))) := by
  dsimp only
  have hH : 0 < threeStepWeightEnergy lam w :=
    sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hdelta : sigma - rho ≠ 0 := sub_ne_zero.mpr hrhosigma.ne'
  have hHP : sixNodeAffinePrecedingNorm rho sigma b c ≠ 0 := by
    unfold sixNodeAffinePrecedingNorm fiveNodeNormalizedPrecedingNorm
    exact mul_ne_zero (pow_ne_zero 4 hdelta)
      (mul_ne_zero (mul_ne_zero hb.ne' hc.ne')
        (sub_ne_zero.mpr (ne_of_gt hc1)))
  have hHQ : sixNodeAffinePrecedingNorm rho sigma B f ≠ 0 := by
    unfold sixNodeAffinePrecedingNorm fiveNodeNormalizedPrecedingNorm
    exact mul_ne_zero (pow_ne_zero 4 hdelta)
      (mul_ne_zero (mul_ne_zero hB.ne' hf.ne')
        (sub_ne_zero.mpr (ne_of_gt hf1)))
  have hneutralChart :
      (sixNodeAffinePhaseCubic rho sigma a b c).eval h *
        (sixNodeAffinePhaseCubic rho sigma A B f).eval h =
          -threeStepWeightEnergy lam w := by
    rw [← hPchart, ← hQchart]
    exact hneutral
  apply sixNode_returnedNormalVariation_endpoint_signs_of_eq_response
    hrhosigma hb hc hc1 hB hf hf1 hH hhrho hhsigma hneutralChart
  simpa only using
    (sixNode_oneExternalReturned_actualNormalVariation_eq_affineResponse
      hlam hw hfixed hKchart hHP hHQ hPchart hQchart hneutral hCDP hCDQ)

/-- Corollary in canonical Jacobi-chart coordinates; both
Christoffel--Darboux identities are generated internally. -/
theorem sixNode_oneExternalReturned_actualNormalVariation_endpoint_signs_of_jacobiChart
    {lam w : Fin 6 → ℝ} {h rho sigma a b c A B f : ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hKchart : sixNodeExplicitRecoveredQuadratic lam w =
      sixNodeAffineSecondKind rho sigma)
    (hPchart : sixNodeCanonicalCubic lam w =
      sixNodeAffinePhaseCubic rho sigma a b c)
    (hQchart : sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
      sixNodeAffinePhaseCubic rho sigma A B f)
    (hRchart : twoStepWeightPolynomial lam w =
      sixNodeAffinePrecedingQuadratic rho sigma a b c)
    (hHPchart : twoStepWeightPolynomialEnergy lam w =
      sixNodeAffinePrecedingNorm rho sigma b c)
    (hRQchart : twoStepWeightPolynomial lam (threeStepWeightMap lam w) =
      sixNodeAffinePrecedingQuadratic rho sigma A B f)
    (hHQchart : twoStepWeightPolynomialEnergy lam
        (threeStepWeightMap lam w) =
      sixNodeAffinePrecedingNorm rho sigma B f)
    (hneutral :
      (sixNodeCanonicalCubic lam w).eval h *
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)).eval h =
          -threeStepWeightEnergy lam w)
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hhrho : h ≠ rho) (hhsigma : h ≠ sigma) :
    let H := threeStepWeightEnergy lam w
    let lam₇ := sixNodeOneExternalSpectrum lam h
    let w₇ := sixNodeOneExternalZeroExtension w
    let insertion₇ := threeStepExternalInsertionDirection w₇ none
    let zCore := sixNodeOneExternalCoreRestriction
      (threeStepExternalReturnedCoreDirection lam₇ w₇ insertion₇ H)
    let deltaU := sixNodeAffinePolynomialDirectionalVariation
      (sixNodeExplicitFactorNormal lam) w zCore
    (((rho < h → 0 < deltaU.eval rho) ∧
        (h < rho → deltaU.eval rho < 0)) ∧
      ((h < sigma → 0 < deltaU.eval sigma) ∧
        (sigma < h → deltaU.eval sigma < 0))) := by
  dsimp only
  have hH : 0 < threeStepWeightEnergy lam w :=
    sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hdelta : sigma - rho ≠ 0 := sub_ne_zero.mpr hrhosigma.ne'
  have hHP : sixNodeAffinePrecedingNorm rho sigma b c ≠ 0 := by
    unfold sixNodeAffinePrecedingNorm fiveNodeNormalizedPrecedingNorm
    exact mul_ne_zero (pow_ne_zero 4 hdelta)
      (mul_ne_zero (mul_ne_zero hb.ne' hc.ne')
        (sub_ne_zero.mpr (ne_of_gt hc1)))
  have hHQ : sixNodeAffinePrecedingNorm rho sigma B f ≠ 0 := by
    unfold sixNodeAffinePrecedingNorm fiveNodeNormalizedPrecedingNorm
    exact mul_ne_zero (pow_ne_zero 4 hdelta)
      (mul_ne_zero (mul_ne_zero hB.ne' hf.ne')
        (sub_ne_zero.mpr (ne_of_gt hf1)))
  have hneutralChart :
      (sixNodeAffinePhaseCubic rho sigma a b c).eval h *
        (sixNodeAffinePhaseCubic rho sigma A B f).eval h =
          -threeStepWeightEnergy lam w := by
    rw [← hPchart, ← hQchart]
    exact hneutral
  apply sixNode_returnedNormalVariation_endpoint_signs_of_eq_response
    hrhosigma hb hc hc1 hB hf hf1 hH hhrho hhsigma hneutralChart
  simpa only using
    (sixNode_oneExternalReturned_actualNormalVariation_eq_affineResponse_of_jacobiChart
      hlam hw hfixed hKchart hHP hHQ hPchart hQchart
        hRchart hHPchart hRQchart hHQchart hneutral)

end

end ProofProject
