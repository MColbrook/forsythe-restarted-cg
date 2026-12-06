module

public import ProofProject.TwoRestartPhysicalFullLogRemainder

@[expose] public section


/-!
# Weighted order of the cancelled external logarithmic remainder

This module treats the formal calculus from the nonlinear-chart jet. Once
the actual multiplier has the source core derivative on a moving fixed
sheet, the cancelled logarithmic remainder has no weight-one term and hence
has anisotropic order two.
-/

namespace ProofProject

noncomputable section

open Asymptotics Filter Polynomial
open scoped BigOperators

local notation "State" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "CoreDisplacement" => (fun r : ℕ ↦ (Fin r → ℝ))
local notation "ExternalDisplacement" => (Fin 2 → ℝ)
local notation "WeightedDisplacement" =>
  (fun r : ℕ ↦ (CoreDisplacement r × ExternalDisplacement))

/-- The polynomial variation represented by `B` is linear in `B`. -/
theorem scalarHopfHVariation_smul
    {r : ℕ} (hr : 2 ≤ r) (s : ℝ) (B : Fin (r - 1) → ℝ) :
    scalarHopfHVariation hr (s • B) =
      C s * scalarHopfHVariation hr B := by
  unfold scalarHopfHVariation
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The `D` functional is linear in the packed `B` direction. -/
theorem scalarHopfDApply_smul
    {r : ℕ} (hr : 2 ≤ r)
    (coreRoot : ℝ → Fin (r + 2) → ℝ)
    (externalRoot : ℝ → Fin 2 → ℝ) (C0 q : ℝ) (g : Fin 2)
    (s : ℝ) (B : Fin (r - 1) → ℝ) :
    scalarHopfDApply hr coreRoot externalRoot C0 q g (s • B) =
      s * scalarHopfDApply hr coreRoot externalRoot C0 q g B := by
  unfold scalarHopfDApply
  rw [scalarHopfHVariation_smul]
  simp only [eval_mul, eval_C, Pi.smul_apply, smul_eq_mul]
  ring

@[simp] theorem twoRestartCurrentCoreBDisplacement_smul
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (s : ℝ) (x : CoreDisplacement r) :
    twoRestartCurrentCoreBDisplacement source (s • x) =
      s • twoRestartCurrentCoreBDisplacement source x := by
  funext j
  simp [twoRestartCurrentCoreBDisplacement]

/-- Pointwise cancellation of the full weight-one core derivative.  The
only nonlinear-chart input is the displayed actual-multiplier jet. -/
theorem twoRestartCurrentPhysicalFullLogMultiplierRemainder_coreFirstZero
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (qa : ℝ × ℝ) (g : Fin 2)
    (hrem : AnalyticAt ℝ
      (twoRestartCurrentPhysicalFullLogMultiplierRemainder
        configuration qa g) (0 : WeightedDisplacement r))
    (hactual : AnalyticAt ℝ
      (fun z : State r ↦ twoRestartCurrentPhysicalExternalMultiplier
        configuration.source configuration.phase_coprime qa.1 z g)
      (twoRestartCurrentFixedSheetState
        configuration.source qa.1 qa.2))
    (hone : twoRestartCurrentPhysicalExternalMultiplier
      configuration.source configuration.phase_coprime qa.1
      (twoRestartCurrentFixedSheetState
        configuration.source qa.1 qa.2) g = 1)
    (hjet : ∀ x : CoreDisplacement r,
      (fderiv ℝ
        (fun z : State r ↦ twoRestartCurrentPhysicalExternalMultiplier
          configuration.source configuration.phase_coprime qa.1 z g)
        (twoRestartCurrentFixedSheetState
          configuration.source qa.1 qa.2))
          (scalarHopfStateJoin configuration.source.restart_ge_two 0
            (x ⟨0, by have hr := configuration.source.restart_ge_four; omega⟩)
            (twoRestartCurrentCoreBDisplacement configuration.source x) 0) =
        scalarHopfEll configuration.source.germ.coreRoot
            configuration.source.germ.externalRoot configuration.source.C0
            qa.1 qa.2 g *
              x ⟨0, by have hr := configuration.source.restart_ge_four; omega⟩ +
          scalarHopfDApply configuration.source.restart_ge_two
            configuration.source.germ.coreRoot
            configuration.source.germ.externalRoot configuration.source.C0
            qa.1 g
              (twoRestartCurrentCoreBDisplacement configuration.source x)) :
    ∀ x : CoreDisplacement r,
      (fderiv ℝ
        (twoRestartCurrentPhysicalFullLogMultiplierRemainder
          configuration qa g) 0) (x, 0) = 0 := by
  intro x
  let source := configuration.source
  let i0 : Fin r :=
    ⟨0, by have hr := source.restart_ge_four; omega⟩
  let B := twoRestartCurrentCoreBDisplacement source x
  let normal : State r :=
    scalarHopfStateJoin source.restart_ge_two 0 (x i0) B 0
  let wline : ℝ → WeightedDisplacement r := fun s ↦ (s • x, 0)
  let stateLine : ℝ → State r := fun s ↦
    twoRestartCurrentParametricPhysicalState source qa (wline s)
  have hwline : HasDerivAt wline (x, 0) 0 := by
    have hx : HasDerivAt (fun s : ℝ ↦ s • x) x 0 := by
      simpa using (hasDerivAt_id (x := (0 : ℝ))).smul_const x
    exact hx.prodMk (hasDerivAt_const 0 0)
  have hwlineZero : wline 0 = 0 := by simp [wline]
  have hstate : HasDerivAt stateLine normal 0 := by
    let blocks : ℝ →
        ((ℝ × ℝ) × ((Fin (r - 1) → ℝ) × (Fin 2 → ℝ))) := fun s ↦
      ((qa.2, (s • x) i0),
        ((fun j ↦ source.germ.criticalB qa.1 j +
          (s • x) ⟨(j : ℕ) + 1,
            by have hr := source.restart_ge_four; omega⟩), 0))
    have hA : HasDerivAt (fun _ : ℝ ↦ qa.2) 0 0 :=
      hasDerivAt_const 0 qa.2
    have hU : HasDerivAt (fun s : ℝ ↦ (s • x) i0) (x i0) 0 := by
      simpa [Pi.smul_apply, smul_eq_mul] using
        (hasDerivAt_id (x := (0 : ℝ))).mul_const (x i0)
    have hB : HasDerivAt (fun s : ℝ ↦ fun j : Fin (r - 1) ↦
        source.germ.criticalB qa.1 j +
          (s • x) ⟨(j : ℕ) + 1,
            by have hr := source.restart_ge_four; omega⟩) B 0 := by
      apply hasDerivAt_pi.2
      intro j
      have h := ((hasDerivAt_id (x := (0 : ℝ))).mul_const
        (x ⟨(j : ℕ) + 1,
          by have hr := source.restart_ge_four; omega⟩)).const_add
            (source.germ.criticalB qa.1 j)
      simpa [Pi.smul_apply, smul_eq_mul, B,
        twoRestartCurrentCoreBDisplacement] using h
    have hext : HasDerivAt (fun _ : ℝ ↦ (0 : Fin 2 → ℝ)) 0 0 :=
      hasDerivAt_const 0 0
    have hblocks : HasDerivAt blocks ((0, x i0), (B, 0)) 0 := by
      simpa only [blocks] using (hA.prodMk hU).prodMk (hB.prodMk hext)
    change HasDerivAt
      ((scalarHopfStateJoinCLM source.restart_ge_two) ∘ blocks) normal 0
    have h := (scalarHopfStateJoinCLM source.restart_ge_two).hasFDerivAt
      |>.comp_hasDerivAt 0 hblocks
    simpa [normal, scalarHopfStateJoinCLM_apply] using h
  have hstateZero : stateLine 0 =
      twoRestartCurrentFixedSheetState source qa.1 qa.2 := by
    change twoRestartCurrentParametricPhysicalState source qa
      (wline 0) = _
    rw [hwlineZero]
    exact twoRestartCurrentParametricPhysicalState_zero source qa
  have hmul : HasDerivAt
      ((fun z : State r ↦ twoRestartCurrentPhysicalExternalMultiplier
        source configuration.phase_coprime qa.1 z g) ∘ stateLine)
      (scalarHopfEll source.germ.coreRoot source.germ.externalRoot
          source.C0 qa.1 qa.2 g * x i0 +
        scalarHopfDApply source.restart_ge_two source.germ.coreRoot
          source.germ.externalRoot source.C0 qa.1 g B) 0 := by
    have h := hactual.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hstate hstateZero.symm
    rw [hjet x] at h
    simpa only [source, normal, i0, B] using h
  have hlog : HasDerivAt
      (fun s ↦ Real.log
        (twoRestartCurrentPhysicalExternalMultiplier
          source configuration.phase_coprime qa.1 (stateLine s) g))
      (scalarHopfEll source.germ.coreRoot source.germ.externalRoot
          source.C0 qa.1 qa.2 g * x i0 +
        scalarHopfDApply source.restart_ge_two source.germ.coreRoot
          source.germ.externalRoot source.C0 qa.1 g B) 0 := by
    have hcompzero :
        ((fun z : State r ↦ twoRestartCurrentPhysicalExternalMultiplier
          source configuration.phase_coprime qa.1 z g) ∘ stateLine) 0 = 1 := by
      simp only [Function.comp_apply]
      rw [hstateZero]
      exact hone
    have h := hmul.log (by rw [hcompzero]; norm_num)
    rw [hcompzero, div_one] at h
    simpa only [Function.comp_apply] using h
  have hU : HasDerivAt
      (fun s : ℝ ↦ scalarHopfEll source.germ.coreRoot
        source.germ.externalRoot source.C0 qa.1 qa.2 g * ((s • x) i0))
      (scalarHopfEll source.germ.coreRoot source.germ.externalRoot
        source.C0 qa.1 qa.2 g * x i0) 0 := by
    simpa [Pi.smul_apply, smul_eq_mul] using
      (((hasDerivAt_id (x := (0 : ℝ))).mul_const (x i0)).const_mul
        (scalarHopfEll source.germ.coreRoot source.germ.externalRoot
          source.C0 qa.1 qa.2 g))
  have hDscale (s : ℝ) :
      scalarHopfDApply source.restart_ge_two source.germ.coreRoot
          source.germ.externalRoot source.C0 qa.1 g
          (twoRestartCurrentCoreBDisplacement source (s • x)) =
        s * scalarHopfDApply source.restart_ge_two source.germ.coreRoot
          source.germ.externalRoot source.C0 qa.1 g B := by
    rw [twoRestartCurrentCoreBDisplacement_smul,
      scalarHopfDApply_smul]
  have hD : HasDerivAt
      (fun s : ℝ ↦ scalarHopfDApply source.restart_ge_two
        source.germ.coreRoot source.germ.externalRoot source.C0 qa.1 g
          (twoRestartCurrentCoreBDisplacement source (s • x)))
      (scalarHopfDApply source.restart_ge_two source.germ.coreRoot
        source.germ.externalRoot source.C0 qa.1 g B) 0 := by
    rw [show (fun s : ℝ ↦ scalarHopfDApply source.restart_ge_two
        source.germ.coreRoot source.germ.externalRoot source.C0 qa.1 g
          (twoRestartCurrentCoreBDisplacement source (s • x))) =
        fun s ↦ s * scalarHopfDApply source.restart_ge_two source.germ.coreRoot
          source.germ.externalRoot source.C0 qa.1 g B by
      funext s
      exact hDscale s]
    simpa only [id_eq, one_mul] using
      (hasDerivAt_id (x := (0 : ℝ))).mul_const
        (scalarHopfDApply source.restart_ge_two source.germ.coreRoot
          source.germ.externalRoot source.C0 qa.1 g B)
  have hexplicit : HasDerivAt
      (fun s ↦ twoRestartCurrentPhysicalFullLogMultiplierRemainder
        configuration qa g (wline s)) 0 0 := by
    have h := (hlog.sub hU).sub hD
    have hz :
        scalarHopfEll source.germ.coreRoot source.germ.externalRoot
              source.C0 qa.1 qa.2 g * x i0 +
            scalarHopfDApply source.restart_ge_two source.germ.coreRoot
              source.germ.externalRoot source.C0 qa.1 g B -
            scalarHopfEll source.germ.coreRoot source.germ.externalRoot
              source.C0 qa.1 qa.2 g * x i0 -
            scalarHopfDApply source.restart_ge_two source.germ.coreRoot
              source.germ.externalRoot source.C0 qa.1 g B = 0 := by ring
    have h' := h.congr_deriv hz
    change HasDerivAt
      (((fun s ↦ Real.log
          (twoRestartCurrentPhysicalExternalMultiplier
            source configuration.phase_coprime qa.1
              (stateLine s) g)) -
        (fun s ↦ scalarHopfEll source.germ.coreRoot
          source.germ.externalRoot source.C0 qa.1 qa.2 g *
            (s • x) i0)) -
        (fun s ↦ scalarHopfDApply source.restart_ge_two
          source.germ.coreRoot source.germ.externalRoot source.C0 qa.1 g
            (twoRestartCurrentCoreBDisplacement source (s • x)))) 0 0
    exact h'
  have hchain : HasDerivAt
      (fun s ↦ twoRestartCurrentPhysicalFullLogMultiplierRemainder
        configuration qa g (wline s))
      ((fderiv ℝ
        (twoRestartCurrentPhysicalFullLogMultiplierRemainder
          configuration qa g) 0) (x, 0)) 0 :=
    hrem.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
      0 hwline hwlineZero.symm
  exact hchain.unique hexplicit

/-- The cancelled full logarithmic remainder has anisotropic order two. -/
theorem twoRestartCurrentPhysicalFullLogMultiplierRemainder_weightedOrder
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (qa : ℝ × ℝ) (g : Fin 2)
    (hrem : AnalyticAt ℝ
      (twoRestartCurrentPhysicalFullLogMultiplierRemainder
        configuration qa g) (0 : WeightedDisplacement r))
    (hzero : twoRestartCurrentPhysicalFullLogMultiplierRemainder
      configuration qa g 0 = 0)
    (hcore : ∀ x : CoreDisplacement r,
      (fderiv ℝ
        (twoRestartCurrentPhysicalFullLogMultiplierRemainder
          configuration qa g) 0) (x, 0) = 0)
    (x : CoreDisplacement r) (e : ExternalDisplacement) :
    (fun t : ℝ ↦
      twoRestartCurrentPhysicalFullLogMultiplierRemainder
        configuration qa g (t • x, t ^ 2 • e)) =O[nhds 0]
      (fun t : ℝ ↦ t ^ 2) := by
  exact weightedQuadraticAlongScaling_of_coreFirstZero
    (twoRestartCurrentPhysicalFullLogMultiplierRemainder
      configuration qa g) hrem.contDiffAt hzero hcore x e

end

end ProofProject
