module

public import ProofProject.FiniteCoordinateMonotonicity
public import ProofProject.FiveNodeAffineJacobiKernelBridge
public import ProofProject.FiveNodeExternalMomentNormalJet
public import ProofProject.SixNodeExternalFiniteMassBarrier

@[expose] public section


/-!
# Actual external-coordinate monotonicity for the five-node face

This file connects the algebraic Uvarov response to an actual scalar
function of an external squared mass.  We use the boundary-regular normal
of the (unnormalized) returned core.  Multiplying all five core weights by a
common positive number does not change the recovery pivot and only
multiplies the reciprocal moment normal by that number, so this is the
right scalar for the finite-coordinate comparison with the normalized
completion retraction.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-! ## A finite family of external squared masses -/

/-- The five completion nodes followed by finitely many external nodes. -/
def fiveNodeExternalAmbientSpectrum
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) : Sum (Fin 5) κ → ℝ
  | Sum.inl i => lam i
  | Sum.inr k => eta k

/-- Insert finitely many external squared masses while reducing the core
proportionally, so total mass is preserved. -/
def fiveNodeExternalAmbientWeight
    (w : Fin 5 → ℝ) (E : κ → ℝ) : Sum (Fin 5) κ → ℝ
  | Sum.inl i => (1 - ∑ k, E k) * w i
  | Sum.inr k => E k

/-- Restriction of an ambient vector to the five retained nodes. -/
def fiveNodeExternalCoreRestriction
    (v : Sum (Fin 5) κ → ℝ) : Fin 5 → ℝ :=
  fun i ↦ v (Sum.inl i)

/-- The unnormalized two-block returned core shape. It differs from the
core restriction of the return by one common scalar. -/
def fiveNodeExternalReturnedCoreShape
    (lam : Fin 5 → ℝ) (eta : κ → ℝ)
    (w : Fin 5 → ℝ) (E : κ → ℝ) : Fin 5 → ℝ :=
  fiveNodeExternalCoreRestriction
    (threeStepUnnormalizedReturnShape
      (fiveNodeExternalAmbientSpectrum lam eta)
      (fiveNodeExternalAmbientWeight w E))

@[simp] theorem fiveNodeExternalAmbientWeight_zero_inl
    (w : Fin 5 → ℝ) (i : Fin 5) :
    fiveNodeExternalAmbientWeight (κ := κ) w 0 (Sum.inl i) = w i := by
  simp [fiveNodeExternalAmbientWeight]

@[simp] theorem fiveNodeExternalAmbientWeight_zero_inr
    (w : Fin 5 → ℝ) (k : κ) :
    fiveNodeExternalAmbientWeight w 0 (Sum.inr k) = 0 := by
  simp [fiveNodeExternalAmbientWeight]

theorem finiteMomentGram_fiveNodeExternalAmbientWeight_zero
    (r : ℕ) (lam : Fin 5 → ℝ) (eta : κ → ℝ) (w : Fin 5 → ℝ) :
    finiteMomentGram r (fiveNodeExternalAmbientSpectrum lam eta)
        (fiveNodeExternalAmbientWeight w 0) =
      finiteMomentGram r lam w := by
  ext j k
  simp [finiteMomentGram, Fintype.sum_sum_type,
    fiveNodeExternalAmbientSpectrum]

theorem generalMonicMomentTail_fiveNodeExternalAmbientWeight_zero
    (r : ℕ) (lam : Fin 5 → ℝ) (eta : κ → ℝ) (w : Fin 5 → ℝ) :
    generalMonicMomentTail r (fiveNodeExternalAmbientSpectrum lam eta)
        (fiveNodeExternalAmbientWeight w 0) =
      generalMonicMomentTail r lam w := by
  funext j
  simp [generalMonicMomentTail, Fintype.sum_sum_type,
    fiveNodeExternalAmbientSpectrum]

theorem generalMonicCoefficients_fiveNodeExternalAmbientWeight_zero
    (r : ℕ) (lam : Fin 5 → ℝ) (eta : κ → ℝ) (w : Fin 5 → ℝ) :
    generalMonicCoefficients r (fiveNodeExternalAmbientSpectrum lam eta)
        (fiveNodeExternalAmbientWeight w 0) =
      generalMonicCoefficients r lam w := by
  unfold generalMonicCoefficients
  rw [finiteMomentGram_fiveNodeExternalAmbientWeight_zero,
    generalMonicMomentTail_fiveNodeExternalAmbientWeight_zero]

theorem threeStepWeightPolynomial_fiveNodeExternalAmbientWeight_zero
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) (w : Fin 5 → ℝ) :
    threeStepWeightPolynomial (fiveNodeExternalAmbientSpectrum lam eta)
        (fiveNodeExternalAmbientWeight w 0) =
      threeStepWeightPolynomial lam w := by
  unfold threeStepWeightPolynomial
  rw [generalMonicCoefficients_fiveNodeExternalAmbientWeight_zero]

theorem threeStepWeightEnergy_fiveNodeExternalAmbientWeight_zero
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) (w : Fin 5 → ℝ) :
    threeStepWeightEnergy (fiveNodeExternalAmbientSpectrum lam eta)
        (fiveNodeExternalAmbientWeight w 0) =
      threeStepWeightEnergy lam w := by
  unfold threeStepWeightEnergy cubicMonicEnergy
  rw [generalMonicCoefficients_fiveNodeExternalAmbientWeight_zero]
  simp [Fintype.sum_sum_type, fiveNodeExternalAmbientSpectrum]

theorem threeStepUnnormalizedNextWeight_fiveNodeExternalAmbientWeight_zero
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) (w : Fin 5 → ℝ) :
    threeStepUnnormalizedNextWeight
        (fiveNodeExternalAmbientSpectrum lam eta)
        (fiveNodeExternalAmbientWeight w 0) =
      fun x => match x with
        | Sum.inl i => threeStepUnnormalizedNextWeight lam w i
        | Sum.inr _ => 0 := by
  funext x
  cases x with
  | inl i =>
      simp [threeStepUnnormalizedNextWeight,
        threeStepWeightPolynomial_fiveNodeExternalAmbientWeight_zero,
        fiveNodeExternalAmbientSpectrum]
  | inr k => simp [threeStepUnnormalizedNextWeight]

theorem threeStepWeightPolynomial_raw_fiveNodeExternalAmbientWeight_zero
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) (w : Fin 5 → ℝ) :
    threeStepWeightPolynomial (fiveNodeExternalAmbientSpectrum lam eta)
        (threeStepUnnormalizedNextWeight
          (fiveNodeExternalAmbientSpectrum lam eta)
          (fiveNodeExternalAmbientWeight w 0)) =
      threeStepWeightPolynomial lam
        (threeStepUnnormalizedNextWeight lam w) := by
  rw [threeStepUnnormalizedNextWeight_fiveNodeExternalAmbientWeight_zero]
  let rawExt : Sum (Fin 5) κ → ℝ := fun x ↦ match x with
    | Sum.inl i => threeStepUnnormalizedNextWeight lam w i
    | Sum.inr _ => 0
  have hgram : finiteMomentGram 3
      (fiveNodeExternalAmbientSpectrum lam eta) rawExt =
        finiteMomentGram 3 lam
          (threeStepUnnormalizedNextWeight lam w) := by
    ext j k
    simp [rawExt, finiteMomentGram, Fintype.sum_sum_type,
      fiveNodeExternalAmbientSpectrum]
  have htail : generalMonicMomentTail 3
      (fiveNodeExternalAmbientSpectrum lam eta) rawExt =
        generalMonicMomentTail 3 lam
          (threeStepUnnormalizedNextWeight lam w) := by
    funext j
    simp [rawExt, generalMonicMomentTail, Fintype.sum_sum_type,
      fiveNodeExternalAmbientSpectrum]
  unfold threeStepWeightPolynomial generalMonicCoefficients
  rw [hgram, htail]

theorem finiteMomentGram_raw_fiveNodeExternalAmbientWeight_zero
    (lam : Fin 5 → ℝ) (eta : κ → ℝ) (w : Fin 5 → ℝ) :
    finiteMomentGram 3 (fiveNodeExternalAmbientSpectrum lam eta)
        (threeStepUnnormalizedNextWeight
          (fiveNodeExternalAmbientSpectrum lam eta)
          (fiveNodeExternalAmbientWeight w 0)) =
      finiteMomentGram 3 lam
        (threeStepUnnormalizedNextWeight lam w) := by
  rw [threeStepUnnormalizedNextWeight_fiveNodeExternalAmbientWeight_zero]
  ext j l
  simp [finiteMomentGram, Fintype.sum_sum_type,
    fiveNodeExternalAmbientSpectrum]

/-! ## One external node and a five-node core -/

/-- Adjoin one external spectral value to a five-node core. -/
def fiveNodeOneExternalSpectrum
    (lam : Fin 5 → ℝ) (h : ℝ) : Option (Fin 5) → ℝ
  | none => h
  | some i => lam i

/-- Extend a five-node vector by zero at the external coordinate. -/
def fiveNodeOneExternalZeroExtension
    (v : Fin 5 → ℝ) : Option (Fin 5) → ℝ
  | none => 0
  | some i => v i

/-- Restrict an ambient vector to its five-node core. -/
def fiveNodeOneExternalCoreRestriction
    (v : Option (Fin 5) → ℝ) : Fin 5 → ℝ :=
  fun i ↦ v (some i)

@[simp] theorem fiveNodeOneExternalSpectrum_none
    (lam : Fin 5 → ℝ) (h : ℝ) :
    fiveNodeOneExternalSpectrum lam h none = h := rfl

@[simp] theorem fiveNodeOneExternalSpectrum_some
    (lam : Fin 5 → ℝ) (h : ℝ) (i : Fin 5) :
    fiveNodeOneExternalSpectrum lam h (some i) = lam i := rfl

@[simp] theorem fiveNodeOneExternalZeroExtension_none
    (v : Fin 5 → ℝ) :
    fiveNodeOneExternalZeroExtension v none = 0 := rfl

@[simp] theorem fiveNodeOneExternalZeroExtension_some
    (v : Fin 5 → ℝ) (i : Fin 5) :
    fiveNodeOneExternalZeroExtension v (some i) = v i := rfl

@[simp] theorem fiveNodeOneExternalCoreRestriction_zeroExtension
    (v : Fin 5 → ℝ) :
    fiveNodeOneExternalCoreRestriction
        (fiveNodeOneExternalZeroExtension v) = v := by
  rfl

theorem finiteMomentGram_fiveNodeOneExternalZeroExtension
    (r : ℕ) (lam v : Fin 5 → ℝ) (h : ℝ) :
    finiteMomentGram r (fiveNodeOneExternalSpectrum lam h)
        (fiveNodeOneExternalZeroExtension v) =
      finiteMomentGram r lam v := by
  ext j k
  simp [finiteMomentGram, Fintype.sum_option]

theorem generalMonicMomentTail_fiveNodeOneExternalZeroExtension
    (r : ℕ) (lam v : Fin 5 → ℝ) (h : ℝ) :
    generalMonicMomentTail r (fiveNodeOneExternalSpectrum lam h)
        (fiveNodeOneExternalZeroExtension v) =
      generalMonicMomentTail r lam v := by
  funext j
  simp [generalMonicMomentTail, Fintype.sum_option]

theorem generalMonicCoefficients_fiveNodeOneExternalZeroExtension
    (r : ℕ) (lam v : Fin 5 → ℝ) (h : ℝ) :
    generalMonicCoefficients r (fiveNodeOneExternalSpectrum lam h)
        (fiveNodeOneExternalZeroExtension v) =
      generalMonicCoefficients r lam v := by
  unfold generalMonicCoefficients
  rw [finiteMomentGram_fiveNodeOneExternalZeroExtension,
    generalMonicMomentTail_fiveNodeOneExternalZeroExtension]

theorem threeStepWeightPolynomial_fiveNodeOneExternalZeroExtension
    (lam v : Fin 5 → ℝ) (h : ℝ) :
    threeStepWeightPolynomial (fiveNodeOneExternalSpectrum lam h)
        (fiveNodeOneExternalZeroExtension v) =
      threeStepWeightPolynomial lam v := by
  unfold threeStepWeightPolynomial
  rw [generalMonicCoefficients_fiveNodeOneExternalZeroExtension]

theorem threeStepWeightEnergy_fiveNodeOneExternalZeroExtension
    (lam v : Fin 5 → ℝ) (h : ℝ) :
    threeStepWeightEnergy (fiveNodeOneExternalSpectrum lam h)
        (fiveNodeOneExternalZeroExtension v) =
      threeStepWeightEnergy lam v := by
  unfold threeStepWeightEnergy cubicMonicEnergy
  rw [generalMonicCoefficients_fiveNodeOneExternalZeroExtension]
  simp [Fintype.sum_option, fiveNodeOneExternalSpectrum,
    fiveNodeOneExternalZeroExtension]

theorem threeStepUnnormalizedNextWeight_fiveNodeOneExternalZeroExtension
    (lam v : Fin 5 → ℝ) (h : ℝ) :
    threeStepUnnormalizedNextWeight (fiveNodeOneExternalSpectrum lam h)
        (fiveNodeOneExternalZeroExtension v) =
      fiveNodeOneExternalZeroExtension
        (threeStepUnnormalizedNextWeight lam v) := by
  funext i
  cases i with
  | none => simp [threeStepUnnormalizedNextWeight]
  | some i =>
      simp [threeStepUnnormalizedNextWeight,
        threeStepWeightPolynomial_fiveNodeOneExternalZeroExtension]

/-! ## The boundary-regular normal and its first derivative -/

/-- The regular normal, with its canonical cubic supplied directly by the
weight.  This is the scalar used below on returned core weights. -/
def fiveNodeCanonicalRegularNormal
    (lam w : Fin 5 → ℝ) : ℝ :=
  fiveNodeRegularNormal lam w (generalMonicCoefficients 3 lam w)

/-- Endpoint-safe scalar to which finite-coordinate monotonicity is
applied. -/
def fiveNodeExternalReturnedRegularNormal
    (lam : Fin 5 → ℝ) (eta : κ → ℝ)
    (w : Fin 5 → ℝ) (E : κ → ℝ) : ℝ :=
  fiveNodeCanonicalRegularNormal lam
    (fiveNodeExternalReturnedCoreShape lam eta w E)

theorem fiveNodeCanonicalRegularNormal_eq
    (lam w : Fin 5 → ℝ) :
    fiveNodeCanonicalRegularNormal lam w =
      threeStepWeightEnergy lam w *
        ∑ i : Fin 5, fiveNodeNodalWeight lam i /
          (threeStepWeightPolynomial lam w).eval (lam i) := by
  unfold fiveNodeCanonicalRegularNormal fiveNodeRegularNormal
  rw [show generalMonicEnergy 3 lam w
      (generalMonicCoefficients 3 lam w) =
        threeStepWeightEnergy lam w by
    rfl]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [threeStepWeightPolynomial_eval]
  rfl

/-- At a zero of the regular normal, its first derivative has no energy
normalization term.  Only the first variation of the canonical cubic
remains. -/
theorem hasDerivAt_fiveNodeCanonicalRegularNormal_affineLine_of_sum_eq_zero
    {lam w z : Fin 5 → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (heval : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) ≠ 0)
    (hsum : ∑ i : Fin 5, fiveNodeNodalWeight lam i /
        (threeStepWeightPolynomial lam w).eval (lam i) = 0) :
    HasDerivAt
      (fun s : ℝ ↦ fiveNodeCanonicalRegularNormal lam
        (fun i ↦ w i + s * z i))
      (-threeStepWeightEnergy lam w * ∑ i : Fin 5,
        fiveNodeNodalWeight lam i *
          (threeStepWeightPolynomialVariation lam w z).eval (lam i) /
            (threeStepWeightPolynomial lam w).eval (lam i) ^ 2) 0 := by
  let W : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z i
  let P : ℝ → ℝ[X] := fun s ↦ threeStepWeightPolynomial lam (W s)
  let H : ℝ → ℝ := fun s ↦ threeStepWeightEnergy lam (W s)
  let S : ℝ → ℝ := fun s ↦
    ∑ i : Fin 5, fiveNodeNodalWeight lam i / (P s).eval (lam i)
  have hW : HasDerivAt W z 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)) using 1
    simp
  have hHdiff : DifferentiableAt ℝ
      (fun v ↦ threeStepWeightEnergy lam v) w :=
    (contDiffAt_threeStepWeightEnergy lam hdet).differentiableAt (by simp)
  have hH : HasDerivAt H
      ((fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z) 0 := by
    change HasDerivAt
      ((fun v ↦ threeStepWeightEnergy lam v) ∘ W)
      ((fderiv ℝ (fun v ↦ threeStepWeightEnergy lam v) w) z) 0
    exact hHdiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hW (by simp [W])
  have hterm (i : Fin 5) : HasDerivAt
      (fun s ↦ fiveNodeNodalWeight lam i / (P s).eval (lam i))
      (-fiveNodeNodalWeight lam i *
        (threeStepWeightPolynomialVariation lam w z).eval (lam i) /
          (threeStepWeightPolynomial lam w).eval (lam i) ^ 2) 0 := by
    have hp := hasDerivAt_threeStepWeightPolynomial_eval_affineLine
      (lam := lam) (w := w) (z := z) hdet (lam i)
    have hp' : HasDerivAt (fun s ↦ (P s).eval (lam i))
        ((threeStepWeightPolynomialVariation lam w z).eval (lam i)) 0 := by
      simpa [P, W] using hp
    have hconst : HasDerivAt
        (fun _ : ℝ ↦ fiveNodeNodalWeight lam i) 0 0 :=
      hasDerivAt_const (x := (0 : ℝ)) _
    have hquot := hconst.div hp' (by simpa [P, W] using heval i)
    apply hquot.congr_deriv
    simp [P, W]
  have hS : HasDerivAt S
      (∑ i : Fin 5, -fiveNodeNodalWeight lam i *
        (threeStepWeightPolynomialVariation lam w z).eval (lam i) /
          (threeStepWeightPolynomial lam w).eval (lam i) ^ 2) 0 := by
    have hraw := HasDerivAt.sum
      (u := (Finset.univ : Finset (Fin 5))) (fun i _ ↦ hterm i)
    have hfun : (∑ i : Fin 5,
        fun s ↦ fiveNodeNodalWeight lam i / (P s).eval (lam i)) = S := by
      funext s
      simp [S]
    rw [← hfun]
    exact hraw
  have hprod := hH.mul hS
  have hfun : (fun s : ℝ ↦ fiveNodeCanonicalRegularNormal lam (W s)) =
      fun s ↦ H s * S s := by
    funext s
    simp [fiveNodeCanonicalRegularNormal_eq, H, S, P]
  change HasDerivAt
    (fun s ↦ fiveNodeCanonicalRegularNormal lam (W s)) _ 0
  rw [hfun]
  change HasDerivAt (H * S) _ 0
  apply hprod.congr_deriv
  dsimp only [H, S, P, W]
  simp only [zero_mul, add_zero]
  rw [hsum]
  simp only [mul_zero, zero_add]
  have hsumNeg :
      (∑ i : Fin 5, -fiveNodeNodalWeight lam i *
          (threeStepWeightPolynomialVariation lam w z).eval (lam i) /
            (threeStepWeightPolynomial lam w).eval (lam i) ^ 2) =
        -(∑ i : Fin 5, fiveNodeNodalWeight lam i *
          (threeStepWeightPolynomialVariation lam w z).eval (lam i) /
            (threeStepWeightPolynomial lam w).eval (lam i) ^ 2) := by
    calc
      _ = ∑ i : Fin 5, -(fiveNodeNodalWeight lam i *
          (threeStepWeightPolynomialVariation lam w z).eval (lam i) /
            (threeStepWeightPolynomial lam w).eval (lam i) ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by simp only [Finset.sum_neg_distrib]
  rw [hsumNeg]
  change threeStepWeightEnergy lam w * -_ = _
  ring

/-- Smoothness of the boundary-regular normal on the locus where the cubic
does not vanish at a retained node. -/
theorem contDiffAt_fiveNodeCanonicalRegularNormal
    {lam w : Fin 5 → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (heval : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) ≠ 0) :
    ContDiffAt ℝ ⊤ (fiveNodeCanonicalRegularNormal lam) w := by
  rw [show fiveNodeCanonicalRegularNormal lam =
      fun v ↦ threeStepWeightEnergy lam v *
        ∑ i : Fin 5, fiveNodeNodalWeight lam i /
          (threeStepWeightPolynomial lam v).eval (lam i) by
    funext v
    exact fiveNodeCanonicalRegularNormal_eq lam v]
  apply (contDiffAt_threeStepWeightEnergy lam hdet).mul
  apply ContDiffAt.sum
  intro i _
  have hp : ContDiffAt ℝ ⊤
      (fun v : Fin 5 → ℝ ↦
        (threeStepWeightPolynomial lam v).eval (lam i)) w := by
    simpa only [ProofProject.threeStepWeightPolynomial_eval] using
      contDiffAt_threeStepWeightEval lam hdet (lam i)
  exact contDiffAt_const.div hp (heval i)

/-- Applied Fréchet derivative of the regular normal at a fixed-sheet
zero.  This is the chain-rule-ready form of the preceding affine-line
calculation. -/
theorem fderiv_fiveNodeCanonicalRegularNormal_apply_of_sum_eq_zero
    {lam w z : Fin 5 → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (heval : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) ≠ 0)
    (hsum : ∑ i : Fin 5, fiveNodeNodalWeight lam i /
        (threeStepWeightPolynomial lam w).eval (lam i) = 0) :
    (fderiv ℝ (fiveNodeCanonicalRegularNormal lam) w) z =
      -threeStepWeightEnergy lam w * ∑ i : Fin 5,
        fiveNodeNodalWeight lam i *
          (threeStepWeightPolynomialVariation lam w z).eval (lam i) /
            (threeStepWeightPolynomial lam w).eval (lam i) ^ 2 := by
  let W : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z i
  have hW : HasDerivAt W z 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)) using 1
    simp
  have hactual : HasDerivAt
      (fun s ↦ fiveNodeCanonicalRegularNormal lam (W s))
      ((fderiv ℝ (fiveNodeCanonicalRegularNormal lam) w) z) 0 := by
    have hdiff := (contDiffAt_fiveNodeCanonicalRegularNormal hdet heval).differentiableAt
      (by simp)
    change HasDerivAt
      (fiveNodeCanonicalRegularNormal lam ∘ W)
      ((fderiv ℝ (fiveNodeCanonicalRegularNormal lam) w) z) 0
    exact hdiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hW (by simp [W])
  have hformula :=
    hasDerivAt_fiveNodeCanonicalRegularNormal_affineLine_of_sum_eq_zero
      (lam := lam) (w := w) (z := z) hdet heval hsum
  exact hactual.unique (by simpa [W] using hformula)

/-! ## The returned core shape on the fixed sheet -/

/-- At zero external mass, a fixed-pair product makes the unnormalized
returned core exactly `C0²` times the input core. -/
theorem fiveNodeExternalReturnedCoreShape_zero_of_product
    {lam w : Fin 5 → ℝ} {eta : κ → ℝ} {C0 : ℝ}
    (hproduct : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0) :
    fiveNodeExternalReturnedCoreShape lam eta w 0 =
      fun i ↦ C0 ^ 2 * w i := by
  funext i
  unfold fiveNodeExternalReturnedCoreShape
    fiveNodeExternalCoreRestriction threeStepUnnormalizedReturnShape
  simp only [fiveNodeExternalAmbientWeight_zero_inl,
    fiveNodeExternalAmbientSpectrum]
  rw [threeStepWeightPolynomial_fiveNodeExternalAmbientWeight_zero,
    threeStepWeightPolynomial_raw_fiveNodeExternalAmbientWeight_zero,
    hproduct i]
  ring

/-- The canonical regular normal scales linearly with a common nonzero
weight factor. -/
theorem fiveNodeCanonicalRegularNormal_const_mul
    {lam w : Fin 5 → ℝ} {c : ℝ}
    (hc : c ≠ 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetc : (finiteMomentGram 3 lam (fun i ↦ c * w i)).det ≠ 0) :
    fiveNodeCanonicalRegularNormal lam (fun i ↦ c * w i) =
      c * fiveNodeCanonicalRegularNormal lam w := by
  rw [fiveNodeCanonicalRegularNormal_eq,
    fiveNodeCanonicalRegularNormal_eq,
    threeStepWeightEnergy_const_mul hc hdet hdetc,
    threeStepWeightPolynomial_const_mul hc hdet hdetc]
  ring

/-- Consequently the returned regular normal vanishes at zero external
mass whenever the retained fixed-pair normal vanishes. -/
theorem fiveNodeExternalReturnedRegularNormal_zero_of_product
    {lam w : Fin 5 → ℝ} {eta : κ → ℝ} {C0 : ℝ}
    (hC0 : C0 ≠ 0)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetScaled :
      (finiteMomentGram 3 lam (fun i ↦ C0 ^ 2 * w i)).det ≠ 0)
    (hproduct : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hzero : fiveNodeCanonicalRegularNormal lam w = 0) :
    fiveNodeExternalReturnedRegularNormal lam eta w 0 = 0 := by
  unfold fiveNodeExternalReturnedRegularNormal
  rw [fiveNodeExternalReturnedCoreShape_zero_of_product hproduct]
  rw [fiveNodeCanonicalRegularNormal_const_mul
    (pow_ne_zero 2 hC0) hdet hdetScaled, hzero, mul_zero]

/-! ## Exact one-coordinate derivative of the returned shape -/

/-- A single external squared-mass coordinate. -/
def fiveNodeExternalSingleMass (k : κ) (s : ℝ) : κ → ℝ :=
  fun j ↦ if j = k then s else 0

@[simp] theorem sum_fiveNodeExternalSingleMass (k : κ) (s : ℝ) :
    ∑ j, fiveNodeExternalSingleMass k s j = s := by
  simp [fiveNodeExternalSingleMass]

/-- The single-mass insertion is the affine Uvarov line through
the zero-extension of the core. -/
theorem fiveNodeExternalAmbientWeight_singleMass_eq_affineLine
    (w : Fin 5 → ℝ) (k : κ) (s : ℝ) :
    fiveNodeExternalAmbientWeight w (fiveNodeExternalSingleMass k s) =
      fun x ↦ fiveNodeExternalAmbientWeight w 0 x +
        s * threeStepExternalInsertionDirection
          (fiveNodeExternalAmbientWeight w 0) (Sum.inr k) x := by
  funext x
  cases x with
  | inl i =>
      simp [fiveNodeExternalAmbientWeight,
        threeStepExternalInsertionDirection]
      ring
  | inr j =>
      by_cases hj : j = k
      · subst j
        simp [fiveNodeExternalAmbientWeight, fiveNodeExternalSingleMass,
          threeStepExternalInsertionDirection]
      · simp [fiveNodeExternalAmbientWeight, fiveNodeExternalSingleMass,
          threeStepExternalInsertionDirection, hj]

/-- The polynomial variation is the applied Fréchet derivative of cubic
evaluation. -/
theorem fiveNode_fderiv_threeStepWeightPolynomial_eval_apply
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam w z : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) (t : ℝ) :
    (fderiv ℝ
      (fun v : ι → ℝ ↦ (threeStepWeightPolynomial lam v).eval t) w) z =
      (threeStepWeightPolynomialVariation lam w z).eval t := by
  let W : ℝ → ι → ℝ := fun s i ↦ w i + s * z i
  have hW : HasDerivAt W z 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)) using 1
    simp
  have hdiff : DifferentiableAt ℝ
      (fun v : ι → ℝ ↦ (threeStepWeightPolynomial lam v).eval t) w := by
    simpa only [ProofProject.threeStepWeightPolynomial_eval] using
      (contDiffAt_threeStepWeightEval lam hdet t).differentiableAt (by simp)
  have hactual : HasDerivAt
      ((fun v : ι → ℝ ↦ (threeStepWeightPolynomial lam v).eval t) ∘ W)
      ((fderiv ℝ
        (fun v : ι → ℝ ↦ (threeStepWeightPolynomial lam v).eval t) w) z) 0 :=
    hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hW (by simp [W])
  have hline := hasDerivAt_threeStepWeightPolynomial_eval_affineLine
    (lam := lam) (w := w) (z := z) hdet t
  have hline' : HasDerivAt
      ((fun v : ι → ℝ ↦ (threeStepWeightPolynomial lam v).eval t) ∘ W)
      ((threeStepWeightPolynomialVariation lam w z).eval t) 0 := by
    change HasDerivAt
      (fun s ↦ (threeStepWeightPolynomial lam (W s)).eval t) _ 0
    simpa [W] using hline
  exact hactual.unique hline'

/-- Chain-rule form for a general differentiable weight curve. -/
theorem HasDerivAt.fiveNode_threeStepWeightPolynomial_eval
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam w z : ι → ℝ} {W : ℝ → ι → ℝ}
    (hW : HasDerivAt W z 0) (hW0 : W 0 = w)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) (t : ℝ) :
    HasDerivAt
      (fun s ↦ (threeStepWeightPolynomial lam (W s)).eval t)
      ((threeStepWeightPolynomialVariation lam w z).eval t) 0 := by
  have hdiff : DifferentiableAt ℝ
      (fun v : ι → ℝ ↦ (threeStepWeightPolynomial lam v).eval t) w := by
    simpa only [ProofProject.threeStepWeightPolynomial_eval] using
      (contDiffAt_threeStepWeightEval lam hdet t).differentiableAt (by simp)
  have hcomp := hdiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 hW hW0.symm
  apply hcomp.congr_deriv
  exact fiveNode_fderiv_threeStepWeightPolynomial_eval_apply hdet t

/-- Actual first derivative of the unnormalized one-block measure along an
arbitrary differentiable input curve. -/
theorem HasDerivAt.fiveNode_threeStepUnnormalizedNextWeight
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {lam w z : ι → ℝ} {W : ℝ → ι → ℝ}
    (hW : HasDerivAt W z 0) (hW0 : W 0 = w)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    HasDerivAt
      (fun s ↦ ProofProject.threeStepUnnormalizedNextWeight lam (W s))
      (threeStepUnnormalizedNextWeightVariation lam w z) 0 := by
  subst w
  apply hasDerivAt_pi.2
  intro i
  have hcoord : HasDerivAt (fun s ↦ W s i) (z i) 0 := by
    have hi := hasFDerivAt_pi'.1 hW.hasFDerivAt i
    simpa using hi.hasDerivAt
  have hp := HasDerivAt.fiveNode_threeStepWeightPolynomial_eval
    hW rfl hdet (lam i)
  have hprod := hcoord.mul (hp.pow 2)
  have hfun : (fun s ↦
      ProofProject.threeStepUnnormalizedNextWeight lam (W s) i) =
      fun s ↦ W s i *
        (threeStepWeightPolynomial lam (W s)).eval (lam i) ^ 2 := by
    rfl
  rw [hfun]
  apply hprod.congr_deriv
  simp [threeStepUnnormalizedNextWeightVariation]
  ring

/-- The exact derivative of the unnormalized two-block returned
core shape in one external squared-mass coordinate. The nonradial part is
the checked Uvarov direction; the remaining `-w` is radial. -/
theorem hasDerivAt_fiveNodeExternalReturnedCoreShape_singleMass
    {lam w : Fin 5 → ℝ} {eta : κ → ℝ} {C0 : ℝ} (k : κ)
    (hC0 : C0 ≠ 0)
    (hdetP : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (hproduct : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0) :
    let lamA := fiveNodeExternalAmbientSpectrum lam eta
    let wA := fiveNodeExternalAmbientWeight w 0
    let insertion := threeStepExternalInsertionDirection wA (Sum.inr k)
    let zOut := threeStepExternalReturnedCoreDirection
      lamA wA insertion C0
    HasDerivAt
      (fun s ↦ fiveNodeExternalReturnedCoreShape lam eta w
        (fiveNodeExternalSingleMass k s))
      (fun i ↦ C0 ^ 2 * (zOut (Sum.inl i) - w i)) 0 := by
  dsimp only
  let lamA := fiveNodeExternalAmbientSpectrum lam eta
  let wA := fiveNodeExternalAmbientWeight (κ := κ) w 0
  let insertion := threeStepExternalInsertionDirection wA (Sum.inr k)
  let W : ℝ → Sum (Fin 5) κ → ℝ := fun s ↦
    fiveNodeExternalAmbientWeight w (fiveNodeExternalSingleMass k s)
  let rawA := threeStepUnnormalizedNextWeight lamA wA
  let zrawA := threeStepUnnormalizedNextWeightVariation lamA wA insertion
  let P := threeStepWeightPolynomial lamA wA
  let p := threeStepWeightPolynomialVariation lamA wA insertion
  let Q := threeStepWeightPolynomial lamA rawA
  let q := threeStepWeightPolynomialVariation lamA rawA zrawA
  let zOut := threeStepExternalReturnedCoreDirection lamA wA insertion C0
  have hW0 : W 0 = wA := by
    rw [show W 0 = fun x ↦ wA x +
        0 * insertion x by
      exact fiveNodeExternalAmbientWeight_singleMass_eq_affineLine
        (κ := κ) w k 0]
    funext x
    simp
  have hW : HasDerivAt W insertion 0 := by
    have hline : HasDerivAt
        (fun s x ↦ wA x + s * insertion x) insertion 0 := by
      apply hasDerivAt_pi.2
      intro x
      have hx := (hasDerivAt_const (x := (0 : ℝ)) (wA x)).add
        ((hasDerivAt_id' (0 : ℝ)).mul_const (insertion x))
      convert hx using 1
      simp
    have hfun : W = fun s x ↦ wA x + s * insertion x := by
      funext s x
      simpa [W, wA, insertion] using congrFun
        (fiveNodeExternalAmbientWeight_singleMass_eq_affineLine
          (κ := κ) w k s) x
    rw [hfun]
    exact hline
  have hdetPA : (finiteMomentGram 3 lamA wA).det ≠ 0 := by
    simpa [lamA, wA,
      finiteMomentGram_fiveNodeExternalAmbientWeight_zero] using hdetP
  have hdetQA : (finiteMomentGram 3 lamA rawA).det ≠ 0 := by
    simpa [lamA, wA, rawA,
      finiteMomentGram_raw_fiveNodeExternalAmbientWeight_zero] using hdetQ
  have hraw : HasDerivAt
      (fun s ↦ threeStepUnnormalizedNextWeight lamA (W s)) zrawA 0 := by
    exact HasDerivAt.fiveNode_threeStepUnnormalizedNextWeight
      hW hW0 hdetPA
  have hraw0 : threeStepUnnormalizedNextWeight lamA (W 0) = rawA := by
    rw [hW0]
  apply hasDerivAt_pi.2
  intro i
  have hcoord : HasDerivAt (fun s ↦ W s (Sum.inl i)) (-w i) 0 := by
    have hi := hasFDerivAt_pi'.1 hW.hasFDerivAt (Sum.inl i)
    have hi' := hi.hasDerivAt
    simpa [insertion, wA, threeStepExternalInsertionDirection] using hi'
  have hp := HasDerivAt.fiveNode_threeStepWeightPolynomial_eval
    hW hW0 hdetPA (lamA (Sum.inl i))
  have hq := HasDerivAt.fiveNode_threeStepWeightPolynomial_eval
    hraw hraw0 hdetQA (lamA (Sum.inl i))
  have hPQ := hp.mul hq
  have hshape := hcoord.mul (hPQ.pow 2)
  have hfun :
      (fun s ↦ fiveNodeExternalReturnedCoreShape lam eta w
        (fiveNodeExternalSingleMass k s) i) =
      fun s ↦ W s (Sum.inl i) *
        ((threeStepWeightPolynomial lamA (W s)).eval
            (lamA (Sum.inl i)) *
          (threeStepWeightPolynomial lamA
            (threeStepUnnormalizedNextWeight lamA (W s))).eval
              (lamA (Sum.inl i))) ^ 2 := by
    rfl
  rw [hfun]
  apply hshape.congr_deriv
  simp only [Pi.mul_apply, Pi.pow_apply]
  rw [hW0]
  have hlamAi : lamA (Sum.inl i) = lam i := rfl
  have hwAi : wA (Sum.inl i) = w i := by
    simp [wA]
  rw [hlamAi, hwAi]
  change
    -w i * (P.eval (lam i) * Q.eval (lam i)) ^ 2 +
        w i * (2 * (P.eval (lam i) * Q.eval (lam i)) ^ (2 - 1) *
          (p.eval (lam i) * Q.eval (lam i) +
            P.eval (lam i) * q.eval (lam i))) =
      C0 ^ 2 * (zOut (Sum.inl i) - w i)
  have hP : P = threeStepWeightPolynomial lam w := by
    simpa [P, lamA, wA] using
      threeStepWeightPolynomial_fiveNodeExternalAmbientWeight_zero
        (κ := κ) lam eta w
  have hQ : Q = threeStepWeightPolynomial lam
      (threeStepUnnormalizedNextWeight lam w) := by
    simpa [Q, rawA, lamA, wA] using
      threeStepWeightPolynomial_raw_fiveNodeExternalAmbientWeight_zero
        (κ := κ) lam eta w
  have hprod : P.eval (lam i) * Q.eval (lam i) = C0 := by
    rw [hP, hQ]
    exact hproduct i
  rw [hprod]
  simp only [Nat.reduceSubDiff, pow_one]
  have hzOut : zOut (Sum.inl i) =
      2 / C0 * w i *
        (p.eval (lam i) * Q.eval (lam i) +
          P.eval (lam i) * q.eval (lam i)) := by
    change
      2 / C0 * wA (Sum.inl i) *
          ((threeStepWeightPolynomialVariation lamA wA insertion).eval
                (lamA (Sum.inl i)) *
              (threeStepWeightPolynomial lamA rawA).eval
                (lamA (Sum.inl i)) +
            (threeStepWeightPolynomial lamA wA).eval
                (lamA (Sum.inl i)) *
              (threeStepWeightPolynomialVariation lamA rawA zrawA).eval
                (lamA (Sum.inl i))) = _
    rw [hwAi, hlamAi]
  rw [hzOut]
  change
    -w i * C0 ^ 2 +
        w i * (2 * C0 * (p.eval (lam i) * Q.eval (lam i) +
          P.eval (lam i) * q.eval (lam i))) =
      C0 ^ 2 *
        (2 / C0 * w i *
          (p.eval (lam i) * Q.eval (lam i) +
            P.eval (lam i) * q.eval (lam i)) - w i)
  field_simp [hC0]
  ring

/-! ## Scale-free returned normal and its actual first jet -/

/-- Remove the harmless fixed-pair scale `C0²` from the unnormalized
returned core shape. This makes the zero-external-mass base point the incoming five-node weight. -/
def fiveNodeExternalReturnedCoreRescaled
    (lam : Fin 5 → ℝ) (eta : κ → ℝ)
    (w : Fin 5 → ℝ) (C0 : ℝ) (E : κ → ℝ) : Fin 5 → ℝ :=
  fun i ↦ (C0 ^ 2)⁻¹ *
    fiveNodeExternalReturnedCoreShape lam eta w E i

/-- The boundary-regular returned normal after removing the fixed positive
common return scale. -/
def fiveNodeExternalReturnedRescaledRegularNormal
    (lam : Fin 5 → ℝ) (eta : κ → ℝ)
    (w : Fin 5 → ℝ) (C0 : ℝ) (E : κ → ℝ) : ℝ :=
  fiveNodeCanonicalRegularNormal lam
    (fiveNodeExternalReturnedCoreRescaled lam eta w C0 E)

theorem fiveNodeExternalReturnedCoreRescaled_zero_of_product
    {lam w : Fin 5 → ℝ} {eta : κ → ℝ} {C0 : ℝ}
    (hC0 : C0 ≠ 0)
    (hproduct : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0) :
    fiveNodeExternalReturnedCoreRescaled lam eta w C0 0 = w := by
  funext i
  rw [fiveNodeExternalReturnedCoreRescaled,
    fiveNodeExternalReturnedCoreShape_zero_of_product hproduct]
  field_simp [hC0]

/-- After the fixed scale is removed, the exact one-coordinate derivative
is the Uvarov returned direction minus the radial probability-normalization
direction. -/
theorem hasDerivAt_fiveNodeExternalReturnedCoreRescaled_singleMass
    {lam w : Fin 5 → ℝ} {eta : κ → ℝ} {C0 : ℝ} (k : κ)
    (hC0 : C0 ≠ 0)
    (hdetP : (finiteMomentGram 3 lam w).det ≠ 0)
    (hdetQ : (finiteMomentGram 3 lam
      (threeStepUnnormalizedNextWeight lam w)).det ≠ 0)
    (hproduct : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0) :
    let lamA := fiveNodeExternalAmbientSpectrum lam eta
    let wA := fiveNodeExternalAmbientWeight w 0
    let insertion := threeStepExternalInsertionDirection wA (Sum.inr k)
    let zOut := threeStepExternalReturnedCoreDirection
      lamA wA insertion C0
    HasDerivAt
      (fun s ↦ fiveNodeExternalReturnedCoreRescaled lam eta w C0
        (fiveNodeExternalSingleMass k s))
      (fun i ↦ zOut (Sum.inl i) - w i) 0 := by
  dsimp only
  let lamA := fiveNodeExternalAmbientSpectrum lam eta
  let wA := fiveNodeExternalAmbientWeight (κ := κ) w 0
  let insertion := threeStepExternalInsertionDirection wA (Sum.inr k)
  let zOut := threeStepExternalReturnedCoreDirection lamA wA insertion C0
  have hshape :=
    hasDerivAt_fiveNodeExternalReturnedCoreShape_singleMass
      (lam := lam) (w := w) (eta := eta) (C0 := C0) k
      hC0 hdetP hdetQ hproduct
  apply hasDerivAt_pi.2
  intro i
  have hi : HasDerivAt
      (fun s ↦ fiveNodeExternalReturnedCoreShape lam eta w
        (fiveNodeExternalSingleMass k s) i)
      (C0 ^ 2 * (zOut (Sum.inl i) - w i)) 0 := by
    simpa [lamA, wA, insertion, zOut] using
      (hasFDerivAt_pi'.1 hshape.hasFDerivAt i).hasDerivAt
  have hiScaled := hi.const_mul (C0 ^ 2)⁻¹
  change HasDerivAt
    (fun s ↦ (C0 ^ 2)⁻¹ *
      fiveNodeExternalReturnedCoreShape lam eta w
        (fiveNodeExternalSingleMass k s) i)
    (zOut (Sum.inl i) - w i) 0
  apply hiScaled.congr_deriv
  field_simp [hC0]

/-- At a zero of the canonical regular normal, its radial derivative
vanishes.  This is the infinitesimal form of its exact degree-one
homogeneity in the weights. -/
theorem fderiv_fiveNodeCanonicalRegularNormal_radial_eq_zero
    {lam w : Fin 5 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (heval : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) ≠ 0)
    (hzero : fiveNodeCanonicalRegularNormal lam w = 0) :
    (fderiv ℝ (fiveNodeCanonicalRegularNormal lam) w) w = 0 := by
  let line : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * w i
  have hdet : (finiteMomentGram 3 lam w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hw
  have hline : HasDerivAt line w 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (w i)) using 1
    simp
  have hdiff : DifferentiableAt ℝ
      (fiveNodeCanonicalRegularNormal lam) w :=
    (contDiffAt_fiveNodeCanonicalRegularNormal hdet heval).differentiableAt
      (by simp)
  have hcomp : HasDerivAt
      (fun s ↦ fiveNodeCanonicalRegularNormal lam (line s))
      ((fderiv ℝ (fiveNodeCanonicalRegularNormal lam) w) w) 0 := by
    exact hdiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hline (by simp [line])
  have hcpos : ∀ᶠ s in nhds (0 : ℝ), 0 < 1 + s := by
    filter_upwards [eventually_gt_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
    linarith
  have heq :
      (fun s ↦ fiveNodeCanonicalRegularNormal lam (line s)) =ᶠ[nhds 0]
        (fun _ ↦ 0) := by
    filter_upwards [hcpos] with s hs
    have hscaledPos : ∀ i, 0 < (1 + s) * w i := fun i ↦
      mul_pos hs (hw i)
    have hdetScaled :
        (finiteMomentGram 3 lam (fun i ↦ (1 + s) * w i)).det ≠ 0 :=
      finiteMomentGram_three_det_ne_zero_of_positive_five
        hlam hscaledPos
    have hlineEq : line s = fun i ↦ (1 + s) * w i := by
      funext i
      dsimp [line]
      ring
    rw [hlineEq, fiveNodeCanonicalRegularNormal_const_mul
      hs.ne' hdet hdetScaled, hzero, mul_zero]
  have hconst : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 :=
    hasDerivAt_const (x := (0 : ℝ)) 0
  exact (hcomp.congr_of_eventuallyEq heq.symm).unique hconst

/-- Removing the radial probability-normalization term does not change the
canonical normal first derivative at a fixed-sheet zero. -/
theorem fderiv_fiveNodeCanonicalRegularNormal_sub_radial
    {lam w z : Fin 5 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (heval : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) ≠ 0)
    (hzero : fiveNodeCanonicalRegularNormal lam w = 0) :
    (fderiv ℝ (fiveNodeCanonicalRegularNormal lam) w)
        (fun i ↦ z i - w i) =
      (fderiv ℝ (fiveNodeCanonicalRegularNormal lam) w) z := by
  change (fderiv ℝ (fiveNodeCanonicalRegularNormal lam) w) (z - w) = _
  rw [map_sub,
    fderiv_fiveNodeCanonicalRegularNormal_radial_eq_zero
      hlam hw heval hzero, sub_zero]

/-! ## The actual pivot first jet -/

/-- Exact derivative of the reciprocal-weight pivot along an arbitrary
affine weight line.  This is the calculus half of the remaining conormal
bridge to the affine completion response. -/
theorem hasDerivAt_fiveNodePivot_affineLine
    {lam w z : Fin 5 → ℝ}
    (hw : ∀ i, w i ≠ 0)
    (hden : (∑ i : Fin 5, fiveNodeNodalWeight lam i ^ 2 / w i) ≠ 0) :
    HasDerivAt
      (fun s : ℝ ↦ fiveNodePivot lam (fun i ↦ w i + s * z i))
      (((∑ i : Fin 5,
          -(fiveNodeNodalWeight lam i ^ 2 * lam i * z i) / w i ^ 2) *
            (∑ i : Fin 5, fiveNodeNodalWeight lam i ^ 2 / w i) -
          (∑ i : Fin 5,
            fiveNodeNodalWeight lam i ^ 2 * lam i / w i) *
            (∑ i : Fin 5,
              -(fiveNodeNodalWeight lam i ^ 2 * z i) / w i ^ 2)) /
        (∑ i : Fin 5, fiveNodeNodalWeight lam i ^ 2 / w i) ^ 2) 0 := by
  let W : ℝ → Fin 5 → ℝ := fun s i ↦ w i + s * z i
  let N : ℝ → ℝ := fun s ↦
    ∑ i : Fin 5, fiveNodeNodalWeight lam i ^ 2 * lam i / W s i
  let D : ℝ → ℝ := fun s ↦
    ∑ i : Fin 5, fiveNodeNodalWeight lam i ^ 2 / W s i
  have hline (i : Fin 5) : HasDerivAt (fun s ↦ W s i) (z i) 0 := by
    simpa [W] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)).const_add (w i)
  have hnumTerm (i : Fin 5) : HasDerivAt
      (fun s ↦ fiveNodeNodalWeight lam i ^ 2 * lam i / W s i)
      (-(fiveNodeNodalWeight lam i ^ 2 * lam i * z i) / w i ^ 2) 0 := by
    have h := (hasDerivAt_const (x := (0 : ℝ))
      (fiveNodeNodalWeight lam i ^ 2 * lam i)).div
        (hline i) (by simpa [W] using hw i)
    apply h.congr_deriv
    simp [W]
  have hdenTerm (i : Fin 5) : HasDerivAt
      (fun s ↦ fiveNodeNodalWeight lam i ^ 2 / W s i)
      (-(fiveNodeNodalWeight lam i ^ 2 * z i) / w i ^ 2) 0 := by
    have h := (hasDerivAt_const (x := (0 : ℝ))
      (fiveNodeNodalWeight lam i ^ 2)).div
        (hline i) (by simpa [W] using hw i)
    apply h.congr_deriv
    simp [W]
  have hN : HasDerivAt N
      (∑ i : Fin 5,
        -(fiveNodeNodalWeight lam i ^ 2 * lam i * z i) / w i ^ 2) 0 := by
    have hraw := HasDerivAt.sum
      (u := (Finset.univ : Finset (Fin 5)))
      (fun i _ ↦ hnumTerm i)
    have hfun : (∑ i : Fin 5, fun s ↦
        fiveNodeNodalWeight lam i ^ 2 * lam i / W s i) = N := by
      funext s
      simp [N]
    rw [← hfun]
    exact hraw
  have hD : HasDerivAt D
      (∑ i : Fin 5,
        -(fiveNodeNodalWeight lam i ^ 2 * z i) / w i ^ 2) 0 := by
    have hraw := HasDerivAt.sum
      (u := (Finset.univ : Finset (Fin 5)))
      (fun i _ ↦ hdenTerm i)
    have hfun : (∑ i : Fin 5, fun s ↦
        fiveNodeNodalWeight lam i ^ 2 / W s i) = D := by
      funext s
      simp [D]
    rw [← hfun]
    exact hraw
  have hD0 : D 0 ≠ 0 := by
    simpa [D, W] using hden
  have hquot := hN.div hD hD0
  have hfun :
      (fun s : ℝ ↦ fiveNodePivot lam (fun i ↦ w i + s * z i)) =
        N / D := by
    funext s
    rfl
  rw [hfun]
  change HasDerivAt (N / D) _ 0
  apply hquot.congr_deriv
  simp [N, D, W]

/-- Exact derivative of the two-block returned reciprocal-moment
normal in one external squared-mass coordinate. No broad multivariable
Taylor expansion is used: the only discarded term is the exact radial
normalization direction. -/
def fiveNodeActualExternalReturnedNormalCoefficient
    (lam : Fin 5 → ℝ) (eta : κ → ℝ)
    (w : Fin 5 → ℝ) (C0 : ℝ) (k : κ) : ℝ :=
  let lamA := fiveNodeExternalAmbientSpectrum lam eta
  let wA := fiveNodeExternalAmbientWeight w 0
  let insertion := threeStepExternalInsertionDirection wA (Sum.inr k)
  let zOutA := threeStepExternalReturnedCoreDirection
    lamA wA insertion C0
  let zOut : Fin 5 → ℝ := (fun i ↦ zOutA (Sum.inl i))
  (-threeStepWeightEnergy lam w) * (∑ i : Fin 5,
    fiveNodeNodalWeight lam i *
      (threeStepWeightPolynomialVariation lam w zOut).eval (lam i) /
        (threeStepWeightPolynomial lam w).eval (lam i) ^ 2)

theorem hasDerivAt_fiveNodeExternalReturnedRescaledRegularNormal_singleMass
    {lam w : Fin 5 → ℝ} {eta : κ → ℝ} {C0 : ℝ} (k : κ)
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
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0) :
    let lamA := fiveNodeExternalAmbientSpectrum lam eta
    let wA := fiveNodeExternalAmbientWeight w 0
    let insertion := threeStepExternalInsertionDirection wA (Sum.inr k)
    let zOutA := threeStepExternalReturnedCoreDirection
      lamA wA insertion C0
    let zOut : Fin 5 → ℝ := fun i ↦ zOutA (Sum.inl i)
    HasDerivAt
      (fun s ↦ fiveNodeExternalReturnedRescaledRegularNormal
        lam eta w C0 (fiveNodeExternalSingleMass k s))
      (-threeStepWeightEnergy lam w * ∑ i : Fin 5,
        fiveNodeNodalWeight lam i *
          (threeStepWeightPolynomialVariation lam w zOut).eval (lam i) /
            (threeStepWeightPolynomial lam w).eval (lam i) ^ 2) 0 := by
  dsimp only
  let lamA := fiveNodeExternalAmbientSpectrum lam eta
  let wA := fiveNodeExternalAmbientWeight (κ := κ) w 0
  let insertion := threeStepExternalInsertionDirection wA (Sum.inr k)
  let zOutA := threeStepExternalReturnedCoreDirection lamA wA insertion C0
  let zOut : Fin 5 → ℝ := fun i ↦ zOutA (Sum.inl i)
  let curve : ℝ → Fin 5 → ℝ := fun s ↦
    fiveNodeExternalReturnedCoreRescaled lam eta w C0
      (fiveNodeExternalSingleMass k s)
  have hdetP : (finiteMomentGram 3 lam w).det ≠ 0 :=
    finiteMomentGram_three_det_ne_zero_of_positive_five hlam hw
  have hcurve : HasDerivAt curve (fun i ↦ zOut i - w i) 0 := by
    simpa [curve, lamA, wA, insertion, zOutA, zOut] using
      hasDerivAt_fiveNodeExternalReturnedCoreRescaled_singleMass
        (lam := lam) (w := w) (eta := eta) (C0 := C0) k
        hC0 hdetP hdetQ hproduct
  have hcurve0 : curve 0 = w := by
    have hmass0 : fiveNodeExternalSingleMass k 0 = 0 := by
      funext j
      simp [fiveNodeExternalSingleMass]
    rw [show curve 0 = fiveNodeExternalReturnedCoreRescaled
        lam eta w C0 0 by simp [curve, hmass0]]
    exact
      fiveNodeExternalReturnedCoreRescaled_zero_of_product
        (lam := lam) (w := w) (eta := eta) hC0 hproduct
  have hdiff : DifferentiableAt ℝ
      (fiveNodeCanonicalRegularNormal lam) w :=
    (contDiffAt_fiveNodeCanonicalRegularNormal hdetP heval).differentiableAt
      (by simp)
  have hcomp : HasDerivAt
      (fun s ↦ fiveNodeCanonicalRegularNormal lam (curve s))
      ((fderiv ℝ (fiveNodeCanonicalRegularNormal lam) w)
        (fun i ↦ zOut i - w i)) 0 := by
    exact hdiff.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hcurve hcurve0.symm
  have hzero : fiveNodeCanonicalRegularNormal lam w = 0 := by
    rw [fiveNodeCanonicalRegularNormal_eq, hsum, mul_zero]
  have hremove := fderiv_fiveNodeCanonicalRegularNormal_sub_radial
    hlam hw heval hzero (z := zOut)
  have hformula :=
    fderiv_fiveNodeCanonicalRegularNormal_apply_of_sum_eq_zero
      hdetP heval hsum (z := zOut)
  change HasDerivAt
    (fun s ↦ fiveNodeCanonicalRegularNormal lam (curve s)) _ 0
  apply hcomp.congr_deriv
  rw [hremove, hformula]

/-- Named derivative form for the actual scalar coefficient. -/
theorem hasDerivAt_fiveNodeExternalReturnedRescaledRegularNormal_singleMass_coefficient
    {lam w : Fin 5 → ℝ} {eta : κ → ℝ} {C0 : ℝ} (k : κ)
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
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0) :
    HasDerivAt
      (fun s ↦ fiveNodeExternalReturnedRescaledRegularNormal
        lam eta w C0 (fiveNodeExternalSingleMass k s))
      (fiveNodeActualExternalReturnedNormalCoefficient lam eta w C0 k) 0 := by
  simpa [fiveNodeActualExternalReturnedNormalCoefficient] using
    hasDerivAt_fiveNodeExternalReturnedRescaledRegularNormal_singleMass
      (lam := lam) (w := w) (eta := eta) (C0 := C0) k
      hlam hw hC0 hdetQ heval hsum hproduct

/-! ## Exact five-node conormal algebra -/

/-- Barycentric evaluation of a reciprocal nodal-weight sum. -/
theorem fiveNode_nodalWeight_eval_div_sub_sum
    {lam : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta : ℝ} (hgap : ∀ i, theta ≠ lam i)
    {R : ℝ[X]} (hR : R.natDegree < 5) :
    ∑ i : Fin 5, fiveNodeNodalWeight lam i * R.eval (lam i) /
        (lam i - theta) =
      -R.eval theta / (Lagrange.nodal Finset.univ lam).eval theta := by
  have hdegree : R.degree < (5 : WithBot ℕ) :=
    Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hR)
  have hinterp := Lagrange.eq_interpolate
    (s := (Finset.univ : Finset (Fin 5))) (v := lam)
    hlam.injOn (by simpa using hdegree)
  have hbary := Lagrange.eval_interpolate_not_at_node
    (s := (Finset.univ : Finset (Fin 5))) (v := lam)
    (r := fun i ↦ R.eval (lam i)) (x := theta)
    (by intro i _; exact hgap i)
  rw [← hinterp] at hbary
  have hD : (Lagrange.nodal Finset.univ lam).eval theta ≠ 0 :=
    Lagrange.eval_nodal_not_at_node (by intro i _; exact hgap i)
  have hquot :
      (∑ i : Fin 5, fiveNodeNodalWeight lam i *
          (theta - lam i)⁻¹ * R.eval (lam i)) =
        R.eval theta / (Lagrange.nodal Finset.univ lam).eval theta := by
    apply (eq_div_iff hD).2
    rw [mul_comm]
    exact hbary.symm
  calc
    ∑ i : Fin 5, fiveNodeNodalWeight lam i * R.eval (lam i) /
          (lam i - theta) =
        -(∑ i : Fin 5, fiveNodeNodalWeight lam i *
          (theta - lam i)⁻¹ * R.eval (lam i)) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hinv : (lam i - theta)⁻¹ = -(theta - lam i)⁻¹ := by
        rw [show lam i - theta = -(theta - lam i) by ring, inv_neg]
      rw [div_eq_mul_inv, hinv]
      ring
    _ = _ := by rw [hquot, neg_div]

/-- The exact five-node conormal identity for the return map. Three cancelled
moments force the numerator remainder to be affine; barycentric interpolation
then evaluates both reciprocal sums. -/
theorem fiveNode_returnedNormalCoefficient_eq_quotientResponse
    {lam w : Fin 5 → ℝ} (hlam : Function.Injective lam)
    {theta C0 : ℝ} (hC0 : C0 ≠ 0)
    {P Q p q : ℝ[X]}
    (hgap : ∀ i, theta ≠ lam i)
    (hQdeg : Q.natDegree ≤ 3)
    (hqdeg : q.natDegree ≤ 2)
    (hproduct : ∀ i, P.eval (lam i) * Q.eval (lam i) = C0)
    (hrecovery : ∀ i,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) * Q.eval (lam i))
    (hmoment : ∀ j : Fin 3,
      ∑ i : Fin 5,
        fiveNodeNodalWeight lam i * (lam i - theta) *
            (P * q + Q * p).eval (lam i) * lam i ^ (j : ℕ) = 0) :
    -C0 * ∑ i : Fin 5,
        fiveNodeNodalWeight lam i * p.eval (lam i) / P.eval (lam i) ^ 2 =
      fiveNodeMomentCurvature lam w theta *
          (Lagrange.nodal Finset.univ lam).eval theta / C0 *
        ((((X - C theta) * (P * q + Q * p)) /ₘ
          Lagrange.nodal Finset.univ lam).eval theta) := by
  let c : Fin 5 → ℝ := fun i ↦ fiveNodeNodalWeight lam i
  let D : ℝ[X] := Lagrange.nodal Finset.univ lam
  let F : ℝ[X] := P * q + Q * p
  let G : ℝ[X] := (X - C theta) * F
  let U : ℝ[X] := G /ₘ D
  let R : ℝ[X] := G %ₘ D
  let v : Fin 5 → ℝ := fun i ↦ c i * (lam i - theta) * F.eval (lam i)
  have hcne (i : Fin 5) : c i ≠ 0 :=
    fiveNode_nodalWeight_ne_zero hlam i
  have hPne (i : Fin 5) : P.eval (lam i) ≠ 0 := by
    intro hzero
    have hi := hproduct i
    rw [hzero, zero_mul] at hi
    exact hC0 hi.symm
  have hDne : D.eval theta ≠ 0 :=
    Lagrange.eval_nodal_not_at_node (by intro i _; exact hgap i)
  have hvmoment : ∀ j : Fin 3,
      ∑ i : Fin 5, v i * lam i ^ (j : ℕ) = 0 := by
    intro j
    simpa [v, c, F] using hmoment j
  obtain ⟨b, hb⟩ := five_point_annihilator_affine hlam hvmoment
  let a : ℝ := ∑ i : Fin 5, v i * lam i ^ 3
  let L : ℝ[X] := C a * X + C b
  have hGnode (i : Fin 5) : G.eval (lam i) = L.eval (lam i) := by
    have hbi := hb i
    have hbi' : c i * ((lam i - theta) * F.eval (lam i)) =
        c i * (a * lam i + b) := by
      calc
        c i * ((lam i - theta) * F.eval (lam i)) = v i := by
          simp [v]
          ring
        _ = Lagrange.nodalWeight Finset.univ lam i *
            ((∑ j : Fin 5, v j * lam j ^ 3) * lam i + b) := hbi
        _ = c i * (a * lam i + b) := by rfl
    have hcancel : (lam i - theta) * F.eval (lam i) =
        a * lam i + b := by
      rcases mul_eq_mul_left_iff.mp hbi' with h | h
      · exact h
      · exact (hcne i h).elim
    simp [G, L]
    exact hcancel
  have hRnode (i : Fin 5) : R.eval (lam i) = G.eval (lam i) := by
    have hroot : D.eval (lam i) = 0 :=
      Lagrange.eval_nodal_at_node (Finset.mem_univ i)
    simpa [R] using
      (Polynomial.eval₂_modByMonic_eq_self_of_root
        (f := RingHom.id ℝ) (p := G) (q := D) (x := lam i) hroot)
  have hRdegree : R.degree < (5 : WithBot ℕ) := by
    have hraw := Polynomial.degree_modByMonic_lt G
      (Lagrange.nodal_monic (s := (Finset.univ : Finset (Fin 5))) (v := lam))
    simpa [R, D, Lagrange.degree_nodal] using hraw
  have hLdegree : L.degree < (5 : WithBot ℕ) := by
    have hnat : L.natDegree < 5 :=
      (Polynomial.natDegree_linear_le (a := a) (b := b)).trans_lt (by omega)
    exact Polynomial.degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hnat)
  have hRinterp := Lagrange.eq_interpolate
    (s := (Finset.univ : Finset (Fin 5))) (v := lam)
    hlam.injOn (by simpa using hRdegree)
  have hLinterp := Lagrange.eq_interpolate
    (s := (Finset.univ : Finset (Fin 5))) (v := lam)
    hlam.injOn (by simpa using hLdegree)
  have hRL : R = L := by
    rw [hRinterp, hLinterp]
    congr 1
    funext i
    rw [hRnode i, hGnode i]
  have hUeval : U.eval theta = -L.eval theta / D.eval theta := by
    have hdivision := Polynomial.modByMonic_add_div G D
    change R + D * U = G at hdivision
    have heval := congrArg (fun S : ℝ[X] ↦ S.eval theta) hdivision
    have hzeroG : G.eval theta = 0 := by simp [G]
    simp only [Polynomial.eval_add, Polynomial.eval_mul] at heval
    rw [hRL, hzeroG] at heval
    apply (eq_div_iff hDne).2
    linarith
  have hBaryQ :
      ∑ i : Fin 5, c i * Q.eval (lam i) / (lam i - theta) =
        -Q.eval theta / D.eval theta := by
    simpa [c, D] using fiveNode_nodalWeight_eval_div_sub_sum
      hlam hgap (R := Q) (hQdeg.trans_lt (by omega))
  have hcurvature :
      fiveNodeMomentCurvature lam w theta =
        -Q.eval theta / D.eval theta := by
    unfold fiveNodeMomentCurvature
    rw [← hBaryQ]
    apply Finset.sum_congr rfl
    intro i _
    rw [hrecovery i]
    have hne : lam i - theta ≠ 0 := sub_ne_zero.mpr (hgap i).symm
    field_simp [hne]
    ring
  have hqsum : ∑ i : Fin 5, c i * q.eval (lam i) = 0 := by
    simpa [c] using
      fiveNode_nodalWeight_eval_sum_zero_of_natDegree_le_two hlam hqdeg
  have hFnode (i : Fin 5) :
      Q.eval (lam i) * F.eval (lam i) =
        C0 * q.eval (lam i) + Q.eval (lam i) ^ 2 * p.eval (lam i) := by
    calc
      Q.eval (lam i) * F.eval (lam i) =
          (P.eval (lam i) * Q.eval (lam i)) * q.eval (lam i) +
            Q.eval (lam i) ^ 2 * p.eval (lam i) := by
        simp [F]
        ring
      _ = _ := by rw [hproduct i]
  have hsumPQ :
      (∑ i : Fin 5, c i * p.eval (lam i) * Q.eval (lam i) ^ 2) =
        ∑ i : Fin 5, c i * Q.eval (lam i) * F.eval (lam i) := by
    calc
      (∑ i : Fin 5, c i * p.eval (lam i) * Q.eval (lam i) ^ 2) =
          (∑ i : Fin 5, c i * Q.eval (lam i) * F.eval (lam i)) -
            C0 * (∑ i : Fin 5, c i * q.eval (lam i)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        linear_combination -c i * hFnode i
      _ = _ := by rw [hqsum, mul_zero, sub_zero]
  have hFLnode (i : Fin 5) :
      F.eval (lam i) = L.eval (lam i) / (lam i - theta) := by
    have h := hGnode i
    simp [G] at h
    apply (eq_div_iff (sub_ne_zero.mpr (hgap i).symm)).2
    simpa [mul_comm] using h
  have hQLdeg : (Q * L).natDegree < 5 := by
    calc
      (Q * L).natDegree ≤ Q.natDegree + L.natDegree :=
        Polynomial.natDegree_mul_le
      _ ≤ 3 + 1 := Nat.add_le_add hQdeg Polynomial.natDegree_linear_le
      _ < 5 := by omega
  have hBaryQL :
      ∑ i : Fin 5, c i * (Q * L).eval (lam i) / (lam i - theta) =
        -(Q * L).eval theta / D.eval theta := by
    simpa [c, D] using fiveNode_nodalWeight_eval_div_sub_sum
      hlam hgap (R := Q * L) hQLdeg
  have hsumResponse :
      (∑ i : Fin 5, c i * Q.eval (lam i) * F.eval (lam i)) =
        Q.eval theta * U.eval theta := by
    calc
      (∑ i : Fin 5, c i * Q.eval (lam i) * F.eval (lam i)) =
          ∑ i : Fin 5, c i * (Q * L).eval (lam i) / (lam i - theta) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hFLnode i]
        simp
        ring
      _ = -(Q * L).eval theta / D.eval theta := hBaryQL
      _ = Q.eval theta * U.eval theta := by
        rw [hUeval]
        simp
        ring
  have hreciprocal (i : Fin 5) :
      c i * p.eval (lam i) / P.eval (lam i) ^ 2 =
        c i * p.eval (lam i) * Q.eval (lam i) ^ 2 / C0 ^ 2 := by
    have hp := hproduct i
    field_simp [hPne i, hC0]
    rw [← hp]
    ring
  rw [hcurvature]
  change
    -C0 * ∑ i : Fin 5,
        c i * p.eval (lam i) / P.eval (lam i) ^ 2 =
      (-Q.eval theta / D.eval theta) * D.eval theta / C0 * U.eval theta
  rw [show (∑ i : Fin 5,
      c i * p.eval (lam i) / P.eval (lam i) ^ 2) =
        (∑ i : Fin 5,
          c i * p.eval (lam i) * Q.eval (lam i) ^ 2) / C0 ^ 2 by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    exact hreciprocal i]
  rw [hsumPQ, hsumResponse]
  field_simp [hC0, hDne]

/-- Cubic first variations commute with the finite external zero extension. -/
theorem threeStepWeightPolynomialVariation_fiveNodeExternalAmbientWeight_zero
    {lam w z : Fin 5 → ℝ} (eta : κ → ℝ)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    threeStepWeightPolynomialVariation
        (fiveNodeExternalAmbientSpectrum lam eta)
        (fiveNodeExternalAmbientWeight w 0)
        (fiveNodeExternalAmbientWeight z 0) =
      threeStepWeightPolynomialVariation lam w z := by
  apply Polynomial.funext
  intro t
  have hdetAmbient :
      (finiteMomentGram 3 (fiveNodeExternalAmbientSpectrum lam eta)
        (fiveNodeExternalAmbientWeight w 0)).det ≠ 0 := by
    simpa [finiteMomentGram_fiveNodeExternalAmbientWeight_zero] using hdet
  have hamb := hasDerivAt_threeStepWeightPolynomial_eval_affineLine
    (lam := fiveNodeExternalAmbientSpectrum lam eta)
    (w := fiveNodeExternalAmbientWeight w 0)
    (z := fiveNodeExternalAmbientWeight z 0) hdetAmbient t
  have hcore := hasDerivAt_threeStepWeightPolynomial_eval_affineLine
    (lam := lam) (w := w) (z := z) hdet t
  have hcurves :
      (fun s : ℝ ↦
        (threeStepWeightPolynomial (fiveNodeExternalAmbientSpectrum lam eta)
          (fun i ↦ fiveNodeExternalAmbientWeight (κ := κ) w 0 i +
            s * fiveNodeExternalAmbientWeight (κ := κ) z 0 i)).eval t) =
      (fun s : ℝ ↦
        (threeStepWeightPolynomial lam
          (fun i ↦ w i + s * z i)).eval t) := by
    funext s
    have hline :
        (fun i : Sum (Fin 5) κ ↦
          fiveNodeExternalAmbientWeight (κ := κ) w 0 i +
            s * fiveNodeExternalAmbientWeight (κ := κ) z 0 i) =
          fiveNodeExternalAmbientWeight (κ := κ)
            (fun i ↦ w i + s * z i) 0 := by
      funext i
      cases i <;> simp
    rw [hline, threeStepWeightPolynomial_fiveNodeExternalAmbientWeight_zero]
  rw [hcurves] at hamb
  exact hamb.unique hcore

/-- The actual returned-core cubic variation used by the scalar coefficient. -/
def fiveNodeActualExternalReturnedCorePolynomialVariation
    (lam : Fin 5 → ℝ) (eta : κ → ℝ)
    (w : Fin 5 → ℝ) (C0 : ℝ) (k : κ) : ℝ[X] :=
  let lamA := fiveNodeExternalAmbientSpectrum lam eta
  let wA := fiveNodeExternalAmbientWeight w 0
  let insertion := threeStepExternalInsertionDirection wA (Sum.inr k)
  let zOutA := threeStepExternalReturnedCoreDirection lamA wA insertion C0
  threeStepWeightPolynomialVariation lam w (fun i ↦ zOutA (Sum.inl i))

/-- Once the actual returned polynomial jet has its three cancelled moments
and its checked completion quotient, the scalar conormal equality is exact. -/
theorem fiveNodeActualExternalReturnedNormalCoefficient_eq_response
    {lam w : Fin 5 → ℝ} {eta : κ → ℝ} {C0 theta : ℝ} (k : κ)
    (hlam : Function.Injective lam) (hC0 : C0 ≠ 0)
    (henergy : threeStepWeightEnergy lam w = C0)
    (hgap : ∀ i, theta ≠ lam i)
    (hproduct : ∀ i,
      (threeStepWeightPolynomial lam w).eval (lam i) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i) = C0)
    (hrecovery : ∀ i,
      w i = fiveNodeNodalWeight lam i * (lam i - theta) *
        (threeStepWeightPolynomial lam
          (threeStepUnnormalizedNextWeight lam w)).eval (lam i))
    {q response : ℝ[X]}
    (hqdeg : q.natDegree ≤ 2)
    (hmoment : ∀ j : Fin 3,
      ∑ i : Fin 5,
        fiveNodeNodalWeight lam i * (lam i - theta) *
          ((threeStepWeightPolynomial lam w) * q +
            (threeStepWeightPolynomial lam
              (threeStepUnnormalizedNextWeight lam w)) *
              (fiveNodeActualExternalReturnedCorePolynomialVariation
                lam eta w C0 k)).eval (lam i) * lam i ^ (j : ℕ) = 0)
    (hresponse :
      (((X - C theta) *
          ((threeStepWeightPolynomial lam w) * q +
            (threeStepWeightPolynomial lam
              (threeStepUnnormalizedNextWeight lam w)) *
              (fiveNodeActualExternalReturnedCorePolynomialVariation
                lam eta w C0 k))) /ₘ
        Lagrange.nodal Finset.univ lam) = response) :
    fiveNodeActualExternalReturnedNormalCoefficient lam eta w C0 k =
      fiveNodeMomentCurvature lam w theta *
          (Lagrange.nodal Finset.univ lam).eval theta / C0 *
        response.eval theta := by
  let P := threeStepWeightPolynomial lam w
  let Q := threeStepWeightPolynomial lam
    (threeStepUnnormalizedNextWeight lam w)
  let p := fiveNodeActualExternalReturnedCorePolynomialVariation
    lam eta w C0 k
  have hQdeg : Q.natDegree ≤ 3 :=
    (threeStepWeightPolynomial_isMonicOfDegree lam
      (threeStepUnnormalizedNextWeight lam w)).natDegree_eq.le
  have hmain := fiveNode_returnedNormalCoefficient_eq_quotientResponse
    (P := P) (Q := Q) (p := p) (q := q)
    hlam hC0 hgap hQdeg hqdeg
    (by simpa [P, Q] using hproduct)
    (by simpa [Q] using hrecovery)
    (by simpa [P, Q, p] using hmoment)
  change
    -threeStepWeightEnergy lam w * ∑ i : Fin 5,
      fiveNodeNodalWeight lam i * p.eval (lam i) / P.eval (lam i) ^ 2 = _
  rw [henergy]
  rw [hmain]
  rw [show (((X - C theta) * (P * q + Q * p)) /ₘ
      Lagrange.nodal Finset.univ lam) = response by
    simpa [P, Q, p] using hresponse]

/-- Lower-pivot sign, with the single still-needed conormal equality
displayed explicitly. Once the actual coefficient is identified with the
affine response, its sign is opposite to the external node's side. -/
theorem fiveNodeActualExternalReturnedNormalCoefficient_lower_sign
    {lam w : Fin 5 → ℝ} {eta : κ → ℝ} {C0 : ℝ} {k : κ}
    {rho sigma a b c A B f curvature Dtheta : ℝ}
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC0 : 0 < C0) (hcurvature : 0 < curvature)
    (hDtheta : Dtheta < 0) (hh : eta k ≠ rho)
    (hneutral :
      (fiveNodeAffinePhaseCubic rho sigma a b c).eval (eta k) *
        (fiveNodeAffinePhaseCubic rho sigma A B f).eval (eta k) = -C0)
    (hconormal :
      fiveNodeActualExternalReturnedNormalCoefficient lam eta w C0 k =
        curvature * Dtheta / C0 *
          (fiveNodeAffineExternalResponse
            rho sigma a b c A B f (eta k)).eval rho) :
    (rho < eta k →
        fiveNodeActualExternalReturnedNormalCoefficient lam eta w C0 k < 0) ∧
      (eta k < rho →
        0 < fiveNodeActualExternalReturnedNormalCoefficient
          lam eta w C0 k) := by
  have hresponse := fiveNodeAffineExternalResponse_eval_rho_sign
    hrhosigma hb hc hc1 hB hf hf1 hC0 hh hneutral
  have hprefactor : curvature * Dtheta / C0 < 0 :=
    div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg hcurvature hDtheta) hC0
  constructor
  · intro hright
    rw [hconormal]
    exact mul_neg_of_neg_of_pos hprefactor (hresponse.1 hright)
  · intro hleft
    rw [hconormal]
    exact mul_pos_of_neg_of_neg hprefactor (hresponse.2 hleft)

/-- Upper-pivot counterpart of the preceding actual-coefficient sign
bridge. -/
theorem fiveNodeActualExternalReturnedNormalCoefficient_upper_sign
    {lam w : Fin 5 → ℝ} {eta : κ → ℝ} {C0 : ℝ} {k : κ}
    {rho sigma a b c A B f curvature Dtheta : ℝ}
    (hrhosigma : rho < sigma)
    (hb : 0 < b) (hc : 0 < c) (hc1 : c < 1)
    (hB : 0 < B) (hf : 0 < f) (hf1 : f < 1)
    (hC0 : 0 < C0) (hcurvature : 0 < curvature)
    (hDtheta : 0 < Dtheta) (hh : eta k ≠ sigma)
    (hneutral :
      (fiveNodeAffinePhaseCubic rho sigma a b c).eval (eta k) *
        (fiveNodeAffinePhaseCubic rho sigma A B f).eval (eta k) = -C0)
    (hconormal :
      fiveNodeActualExternalReturnedNormalCoefficient lam eta w C0 k =
        curvature * Dtheta / C0 *
          (fiveNodeAffineExternalResponse
            rho sigma a b c A B f (eta k)).eval sigma) :
    (sigma < eta k →
        fiveNodeActualExternalReturnedNormalCoefficient lam eta w C0 k < 0) ∧
      (eta k < sigma →
        0 < fiveNodeActualExternalReturnedNormalCoefficient
          lam eta w C0 k) := by
  have hresponse := fiveNodeAffineExternalResponse_eval_sigma_sign
    hrhosigma hb hc hc1 hB hf hf1 hC0 hh hneutral
  have hprefactor : 0 < curvature * Dtheta / C0 :=
    div_pos (mul_pos hcurvature hDtheta) hC0
  constructor
  · intro hright
    rw [hconormal]
    exact mul_neg_of_pos_of_neg hprefactor (hresponse.2 hright)
  · intro hleft
    rw [hconormal]
    exact mul_pos hprefactor (hresponse.1 hleft)

/-! ## A coefficientwise one-sided barrier

The next two lemmas are the exact finite-coordinate comparison needed after
the fixed-sheet Uvarov signs have been made uniform on a common regular
tube.  They do not use a multivariable Taylor expansion.
Turning on the coordinates one at a time retains the full linear gain in
the neutral coordinates and the full worst-case loss in the stable ones. -/

/-- Quantitative finite-coordinate comparison.  If the slice obtained by
subtracting `kappa i * t` is monotone, then turning on all coordinates gains
at least the sum of the corresponding linear increments. -/
theorem finiteCoordinate_sum_mul_sub_le_sub_of_adjusted_monotoneOn
    {f : (κ → ℝ) → ℝ} {x y kappa : κ → ℝ}
    (hxy : ∀ i, x i ≤ y i)
    (hmono : ∀ (S : Finset κ) (i : κ), i ∉ S →
      MonotoneOn
        (fun t ↦
          f (Function.update (finiteCoordinatePath x y S) i t) -
            kappa i * t)
        (Icc (x i) (y i))) :
    (∑ i, kappa i * (y i - x i)) ≤ f y - f x := by
  have hpath : ∀ S : Finset κ,
      (∑ i ∈ S, kappa i * (y i - x i)) ≤
        f (finiteCoordinatePath x y S) - f x := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
        have hstep := hmono S i hi
          (left_mem_Icc.mpr (hxy i))
          (right_mem_Icc.mpr (hxy i)) (hxy i)
        have hleft :
            Function.update (finiteCoordinatePath x y S) i (x i) =
              finiteCoordinatePath x y S := by
          funext j
          by_cases hji : j = i
          · subst j
            simp [finiteCoordinatePath, hi]
          · simp [hji]
        change
          f (Function.update (finiteCoordinatePath x y S) i (x i)) -
                kappa i * x i ≤
            f (Function.update (finiteCoordinatePath x y S) i (y i)) -
                kappa i * y i at hstep
        rw [hleft, ← finiteCoordinatePath_insert x y S hi] at hstep
        rw [Finset.sum_insert hi]
        linarith
  simpa using hpath Finset.univ

/-- Componentwise barrier with stable-mode absorption. Coordinates
in `neutral` have oriented slope at least `k0`; every other coordinate may
have slope as low as `-L`. If the total stable loss is dominated by the
neutral gain, an oriented nonnegative unforced value stays nonnegative. -/
theorem finiteCoordinate_oriented_nonneg_of_neutral_dominates_stable
    {f : (κ → ℝ) → ℝ} {E : κ → ℝ} (neutral : Finset κ)
    {k0 L : ℝ}
    (hE : ∀ i, 0 ≤ E i)
    (hzero : 0 ≤ f 0)
    (hmono : ∀ (S : Finset κ) (i : κ), i ∉ S →
      MonotoneOn
        (fun t ↦
          f (Function.update (finiteCoordinatePath (0 : κ → ℝ) E S) i t) -
            (if i ∈ neutral then k0 else -L) * t)
        (Icc 0 (E i)))
    (habsorb :
      L * (∑ i, if i ∈ neutral then 0 else E i) ≤
        k0 * (∑ i, if i ∈ neutral then E i else 0)) :
    0 ≤ f E := by
  let kappa : κ → ℝ := fun i ↦ if i ∈ neutral then k0 else -L
  have hbound : (∑ i, kappa i * E i) ≤ f E - f 0 := by
    have h :=
      finiteCoordinate_sum_mul_sub_le_sub_of_adjusted_monotoneOn
        (f := f) (x := (0 : κ → ℝ)) (y := E) (kappa := kappa)
        (fun i ↦ hE i) (by simpa [kappa] using hmono)
    simpa [kappa] using h
  have hsum :
      (∑ i, kappa i * E i) =
        k0 * (∑ i, if i ∈ neutral then E i else 0) -
          L * (∑ i, if i ∈ neutral then 0 else E i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ neutral <;> simp [kappa, hi]
  have hforce : 0 ≤ ∑ i, kappa i * E i := by
    rw [hsum]
    linarith
  linarith

/-- Derivative-sign version of the preceding componentwise barrier.  This
is the direct consumer of a common regular tube on which the neutral
Uvarov derivatives have a positive lower bound and the remaining
derivatives have a uniform absolute bound. -/
theorem finiteCoordinate_oriented_nonneg_of_adjusted_deriv_nonneg
    {f : (κ → ℝ) → ℝ} {E : κ → ℝ} (neutral : Finset κ)
    {k0 L : ℝ}
    (hE : ∀ i, 0 ≤ E i)
    (hzero : 0 ≤ f 0)
    (hcontinuous : ∀ (S : Finset κ) (i : κ), i ∉ S →
      ContinuousOn
        (fun t ↦
          f (Function.update (finiteCoordinatePath (0 : κ → ℝ) E S) i t) -
            (if i ∈ neutral then k0 else -L) * t)
        (Icc 0 (E i)))
    (hdifferentiable : ∀ (S : Finset κ) (i : κ), i ∉ S →
      DifferentiableOn ℝ
        (fun t ↦
          f (Function.update (finiteCoordinatePath (0 : κ → ℝ) E S) i t) -
            (if i ∈ neutral then k0 else -L) * t)
        (interior (Icc 0 (E i))))
    (hderiv : ∀ (S : Finset κ) (i : κ), i ∉ S →
      ∀ t, t ∈ interior (Icc 0 (E i)) →
        0 ≤ deriv
          (fun s ↦
            f (Function.update (finiteCoordinatePath (0 : κ → ℝ) E S) i s) -
              (if i ∈ neutral then k0 else -L) * s) t)
    (habsorb :
      L * (∑ i, if i ∈ neutral then 0 else E i) ≤
        k0 * (∑ i, if i ∈ neutral then E i else 0)) :
    0 ≤ f E := by
  apply finiteCoordinate_oriented_nonneg_of_neutral_dominates_stable
    neutral hE hzero
  · intro S i hi
    exact monotoneOn_of_deriv_nonneg (convex_Icc 0 (E i))
      (hcontinuous S i hi) (hdifferentiable S i hi) (hderiv S i hi)
  · exact habsorb

end

end ProofProject
