module

public import ProofProject.SixNodeExternalFiniteMassSmoothBarrier

@[expose] public section


/-!
# Joint core/endpoint/external continuation for the six-node barrier

The completion state and its endpoint vary along the compact fixed
component.  This module promotes the finite-external endpoint map to the
joint parameter space and proves the continuity needed for one uniform
external-response margin on a common tube.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- Core weight and endpoint parameter. -/
abbrev SixNodeExternalReturnBase := (Fin 6 → ℝ) × ℝ

/-- Joint core/endpoint/external-mass parameter. -/
abbrev SixNodeExternalReturnPoint (κ : Type*) :=
  SixNodeExternalReturnBase × (κ → ℝ)

/-- The full returned endpoint normal as one function of the moving core,
moving endpoint, and all finite external squared masses. -/
def sixNodeExternalReturnedNormalJointEval
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (p : SixNodeExternalReturnPoint κ) : ℝ :=
  sixNodeExternalReturnedNormalChartEval
    lam eta p.1.1 p.1.2 p.2

/-- The returned core chart on the joint parameter space. -/
def sixNodeExternalReturnedCoreJointChart
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (p : SixNodeExternalReturnPoint κ) : Fin 6 → ℝ :=
  sixNodeExternalReturnedCoreChart lam eta p.1.1 p.2

/-- All denominators needed for joint smoothness.  The first two clauses
control the moving normalization by the base energy; the remaining five
are the finite-external regularity clauses. -/
def SixNodeExternalReturnedJointRegular
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    (p : SixNodeExternalReturnPoint κ) : Prop :=
  (finiteMomentGram 3 lam p.1.1).det ≠ 0 ∧
    threeStepWeightEnergy lam p.1.1 ≠ 0 ∧
    SixNodeExternalReturnedRegular lam eta p.1.1 p.2

/-- The ambient probability-preserving insertion is jointly smooth in the
moving core weight and all external masses. -/
theorem contDiff_sixNodeExternalAmbientWeight_joint :
    ContDiff ℝ ⊤
      (fun p : (Fin 6 → ℝ) × (κ → ℝ) ↦
        sixNodeExternalAmbientWeight p.1 p.2) := by
  rw [contDiff_pi]
  intro x
  cases x with
  | inl i =>
      simp only [sixNodeExternalAmbientWeight]
      fun_prop
  | inr k =>
      simp only [sixNodeExternalAmbientWeight]
      fun_prop

/-- The normalized returned core is jointly smooth in core, endpoint
(trivially), and external mass on the joint regular locus. -/
theorem contDiffAt_sixNodeExternalReturnedCoreJointChart
    (lam : Fin 6 → ℝ) (eta : κ → ℝ)
    {p : SixNodeExternalReturnPoint κ}
    (hregular : SixNodeExternalReturnedJointRegular lam eta p) :
    ContDiffAt ℝ ⊤
      (sixNodeExternalReturnedCoreJointChart lam eta) p := by
  let lamA := sixNodeExternalAmbientSpectrum lam eta
  let weightA : SixNodeExternalReturnPoint κ →
      Sum (Fin 6) κ → ℝ := fun q ↦
    sixNodeExternalAmbientWeight q.1.1 q.2
  let shapeA : (Sum (Fin 6) κ → ℝ) → Sum (Fin 6) κ → ℝ :=
    threeStepUnnormalizedReturnShape lamA
  have hweight : ContDiffAt ℝ ⊤ weightA p := by
    have hpair : ContDiffAt ℝ ⊤
        (fun q : SixNodeExternalReturnPoint κ ↦ (q.1.1, q.2)) p := by
      fun_prop
    exact contDiff_sixNodeExternalAmbientWeight_joint.contDiffAt.comp p hpair
  have hshape : ContDiffAt ℝ ⊤ shapeA (weightA p) :=
    contDiffAt_threeStepUnnormalizedReturnShape lamA
      hregular.2.2.1 hregular.2.2.2.1
  have hreturned : ContDiffAt ℝ ⊤ (shapeA ∘ weightA) p :=
    hshape.comp p hweight
  have hbase : ContDiffAt ℝ ⊤
      (fun q : SixNodeExternalReturnPoint κ ↦ q.1.1) p := by
    fun_prop
  have henergy : ContDiffAt ℝ ⊤
      (fun q : SixNodeExternalReturnPoint κ ↦
        threeStepWeightEnergy lam q.1.1) p := by
    change ContDiffAt ℝ ⊤
      ((fun v : Fin 6 → ℝ ↦ threeStepWeightEnergy lam v) ∘
        (fun q : SixNodeExternalReturnPoint κ ↦ q.1.1)) p
    exact ContDiffAt.comp p
      (contDiffAt_threeStepWeightEnergy lam hregular.1) hbase
  rw [contDiffAt_pi]
  intro i
  have hnum : ContDiffAt ℝ ⊤
      (fun q : SixNodeExternalReturnPoint κ ↦
        shapeA (weightA q) (Sum.inl i)) p := by
    simpa only [Function.comp_apply, Function.comp_def] using
      (contDiffAt_apply ℝ (fun _ ↦ ℝ) (Sum.inl i) (shapeA (weightA p))).comp p
        hreturned
  change ContDiffAt ℝ ⊤
    (fun q : SixNodeExternalReturnPoint κ ↦
      shapeA (weightA q) (Sum.inl i) /
        threeStepWeightEnergy lam q.1.1 ^ 2) p
  exact hnum.div (henergy.pow 2) (pow_ne_zero 2 hregular.2.1)

/-- Joint evaluation of the explicit normal at a moving endpoint is smooth
on the algebraic factor-chart regular locus. -/
theorem contDiffAt_sixNodeExplicitFactorNormal_jointEval
    {p : SixNodeExternalReturnBase} {lam : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam p.1).det ≠ 0)
    (hH : threeStepWeightEnergy lam p.1 ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam p.1)).det ≠ 0) :
    ContDiffAt ℝ ⊤
      (fun q : SixNodeExternalReturnBase ↦
        (sixNodeExplicitFactorNormal lam q.1).eval q.2) p := by
  have hweight : ContDiffAt ℝ ⊤
      (fun q : SixNodeExternalReturnBase ↦ q.1) p := by fun_prop
  have ht : ContDiffAt ℝ ⊤
      (fun q : SixNodeExternalReturnBase ↦ q.2) p := by fun_prop
  have hG (n : ℕ) : ContDiffAt ℝ ⊤
      (fun q : SixNodeExternalReturnBase ↦
        (sixNodeExplicitFactorProduct lam q.1).coeff n) p :=
    (contDiffAt_sixNodeExplicitFactorProduct_coeff
      hlam hdet hH hdetNext n).comp p hweight
  have hq₂ := hG 8
  have hq₁ : ContDiffAt ℝ ⊤
      (fun q : SixNodeExternalReturnBase ↦
        (sixNodeExplicitFactorProduct lam q.1).coeff 7 -
          (sixNodeNodalPolynomial lam).coeff 5 *
            (sixNodeExplicitFactorProduct lam q.1).coeff 8) p :=
    (hG 7).sub (contDiffAt_const.mul hq₂)
  have hq₀ : ContDiffAt ℝ ⊤
      (fun q : SixNodeExternalReturnBase ↦
        (sixNodeExplicitFactorProduct lam q.1).coeff 6 -
          (sixNodeNodalPolynomial lam).coeff 5 *
            ((sixNodeExplicitFactorProduct lam q.1).coeff 7 -
              (sixNodeNodalPolynomial lam).coeff 5 *
                (sixNodeExplicitFactorProduct lam q.1).coeff 8) -
          (sixNodeNodalPolynomial lam).coeff 4 *
            (sixNodeExplicitFactorProduct lam q.1).coeff 8) p :=
    ((hG 6).sub (contDiffAt_const.mul hq₁)).sub
      (contDiffAt_const.mul hq₂)
  have hquot : ContDiffAt ℝ ⊤
      (fun q : SixNodeExternalReturnBase ↦
        (sixNodeExplicitFactorQuotient lam q.1).eval q.2) p := by
    unfold sixNodeExplicitFactorQuotient sixNodeMonicSexticTopQuotient
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    exact ((hq₂.mul (ht.pow 2)).add (hq₁.mul ht)).add hq₀
  have hrecovered : ContDiffAt ℝ ⊤
      (fun q : SixNodeExternalReturnBase ↦
        (sixNodeExplicitRecoveredQuadratic lam q.1).eval q.2) p := by
    unfold sixNodeExplicitRecoveredQuadratic
    simp only [Lagrange.interpolate_apply, Polynomial.eval_finsetSum,
      Polynomial.eval_mul, Polynomial.eval_C]
    apply ContDiffAt.sum
    intro j _
    have hvalue : ContDiffAt ℝ ⊤
        (fun q : SixNodeExternalReturnBase ↦
          sixNodeRecoveredNodalValue lam q.1
            (sixNodeRecoveryIndex j)) p :=
      (contDiffAt_sixNodeRecoveredNodalValue hlam hdet hH
        (sixNodeRecoveryIndex j)).comp p hweight
    have hbasis : ContDiffAt ℝ ⊤
        (fun q : SixNodeExternalReturnBase ↦
          (Lagrange.basis Finset.univ
            (lam ∘ sixNodeRecoveryIndex) j).eval q.2) p := by
      let B := Lagrange.basis Finset.univ
        (lam ∘ sixNodeRecoveryIndex) j
      have hB : ContDiffAt ℝ ⊤ (fun x : ℝ ↦ B.eval x) p.2 := by
        simpa [Polynomial.aeval_def] using
          (Polynomial.contDiff_aeval (R := ℝ) (𝕜 := ℝ) B ⊤).contDiffAt
      change ContDiffAt ℝ ⊤
        ((fun x : ℝ ↦ B.eval x) ∘
          (fun q : SixNodeExternalReturnBase ↦ q.2)) p
      exact hB.comp p ht
    exact hvalue.mul hbasis
  unfold sixNodeExplicitFactorNormal
  simpa only [Polynomial.eval_sub] using hquot.sub hrecovered

end

end ProofProject
