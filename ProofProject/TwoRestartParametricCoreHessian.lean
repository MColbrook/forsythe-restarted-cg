module

public import ProofProject.TwoRestartParametricCoreCubic

@[expose] public section


/-!
# The pure-normal Hessian of the core return

This module identifies the distinguished second derivative of the moving
core increment with the corresponding second derivative of the joint physical return. The moving fixed-sheet insertion is affine in the
distinguished normal variable, so its identity contribution has zero second
derivative.
-/

namespace ProofProject

noncomputable section

local notation "State" => (fun r : ℕ ↦ (Fin (r + 3) → ℝ))
local notation "CoreDisplacement" => (fun r : ℕ ↦ (Fin r → ℝ))

private theorem spectral_iteratedDeriv_clm_comp_two
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → E} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    iteratedDeriv 2 (fun s ↦ L (f s)) x =
      L (iteratedDeriv 2 f x) := by
  change iteratedDeriv 2 (L ∘ f) x = _
  rw [iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left hf (by norm_num),
    iteratedDeriv_eq_iteratedFDeriv]
  rfl

/-- The pure-normal Hessian of the moving core increment is exactly the
normal-vector projection of the joint-return Hessian. -/
theorem twoRestartCurrentParametricCoreIncrement_secondFDeriv_pureNormal
    {r : ℕ} (configuration : TwoRestartRegularHopfConfiguration r)
    (qa : ℝ × ℝ)
    (hfiber : AnalyticAt ℝ
      (twoRestartCurrentParametricCoreIncrement configuration.source
        configuration.phase_coprime qa) 0)
    (hjoint : AnalyticAt ℝ
      (twoRestartCurrentIntrinsicPhysicalJointReturn
        configuration.source configuration.phase_coprime)
      (twoRestartQuadraticCoefficientBase configuration.source qa)) :
    (fderiv ℝ (fderiv ℝ
      (twoRestartCurrentParametricCoreIncrement configuration.source
        configuration.phase_coprime qa)) 0)
        (twoRestartCurrentCoreNormalBasis configuration.source)
        (twoRestartCurrentCoreNormalBasis configuration.source) =
      twoRestartNormalVectorCLM configuration.source
        ((fderiv ℝ (fderiv ℝ
          (twoRestartCurrentIntrinsicPhysicalJointReturn
            configuration.source configuration.phase_coprime))
          (twoRestartQuadraticCoefficientBase configuration.source qa))
          (twoRestartIntrinsicNormalDirection configuration.source)
          (twoRestartIntrinsicNormalDirection configuration.source)) := by
  let source := configuration.source
  let e := twoRestartCurrentCoreNormalBasis source
  let normal := twoRestartIntrinsicNormalDirection source
  let p : TwoRestartParameterState r :=
    twoRestartQuadraticCoefficientBase source qa
  let b : CoreDisplacement r :=
    twoRestartNormalVectorCLM source p.2
  let coreLine : ℝ → CoreDisplacement r := sixNodeCoordinateLine 0 e
  let jointLine : ℝ → TwoRestartParameterState r :=
    sixNodeCoordinateLine p normal
  let identityLine : ℝ → CoreDisplacement r :=
    sixNodeCoordinateLine b e
  have hstate (s : ℝ) :
      twoRestartCurrentParametricCoreState source qa (coreLine s) =
        (jointLine s).2 := by
    apply scalarHopfState_ext source.restart_ge_two
    · change qa.2 =
        scalarHopfStateA
          (scalarHopfStateJoin source.restart_ge_two qa.2 0
            (source.germ.criticalB qa.1) 0) +
          s * scalarHopfStateA
            (scalarHopfStateJoin source.restart_ge_two 0 1 0 0)
      simp
    · change (coreLine s)
          ⟨0, by have hr := source.restart_ge_four; omega⟩ =
        scalarHopfStateU
          (scalarHopfStateJoin source.restart_ge_two qa.2 0
            (source.germ.criticalB qa.1) 0) +
          s * scalarHopfStateU
            (scalarHopfStateJoin source.restart_ge_two 0 1 0 0)
      simp [coreLine, sixNodeCoordinateLine, e,
        twoRestartCurrentCoreNormalBasis]
    · funext j
      rw [show twoRestartCurrentParametricCoreState source qa
          (coreLine s) =
          scalarHopfStateJoin source.restart_ge_two qa.2
            ((coreLine s) ⟨0,
              by have hr := source.restart_ge_four; omega⟩)
            (fun j ↦ source.germ.criticalB qa.1 j +
              (coreLine s) ⟨(j : ℕ) + 1,
                by have hr := source.restart_ge_four; omega⟩) 0 by rfl,
        scalarHopfStateB_stateJoin]
      dsimp only [jointLine, sixNodeCoordinateLine, p, normal,
        twoRestartIntrinsicNormalDirection,
        twoRestartQuadraticCoefficientBase]
      change source.germ.criticalB qa.1 j +
          (coreLine s) ⟨(j : ℕ) + 1,
            by have hr := source.restart_ge_four; omega⟩ =
        scalarHopfStateB
            (scalarHopfStateJoin source.restart_ge_two qa.2 0
              (source.germ.criticalB qa.1) 0) j +
          s * scalarHopfStateB
            (scalarHopfStateJoin source.restart_ge_two 0 1 0 0) j
      simp [coreLine, sixNodeCoordinateLine, e,
        twoRestartCurrentCoreNormalBasis, Pi.single_apply]
    · funext g
      rw [show twoRestartCurrentParametricCoreState source qa
          (coreLine s) =
          scalarHopfStateJoin source.restart_ge_two qa.2
            ((coreLine s) ⟨0,
              by have hr := source.restart_ge_four; omega⟩)
            (fun j ↦ source.germ.criticalB qa.1 j +
              (coreLine s) ⟨(j : ℕ) + 1,
                by have hr := source.restart_ge_four; omega⟩) 0 by rfl,
        scalarHopfStatePhi_stateJoin]
      dsimp only [jointLine, sixNodeCoordinateLine, p, normal,
        twoRestartIntrinsicNormalDirection,
        twoRestartQuadraticCoefficientBase]
      change 0 =
        scalarHopfStatePhi
            (scalarHopfStateJoin source.restart_ge_two qa.2 0
              (source.germ.criticalB qa.1) 0) g +
          s * scalarHopfStatePhi
            (scalarHopfStateJoin source.restart_ge_two 0 1 0 0) g
      simp
  have hq (s : ℝ) : (jointLine s).1 = qa.1 := by
    simp [jointLine, p, normal,
      twoRestartIntrinsicNormalDirection,
      twoRestartQuadraticCoefficientBase,
      sixNodeCoordinateLine]
  have hreturnEq (s : ℝ) :
      twoRestartCurrentParametricCoreReturn source
          configuration.phase_coprime qa (coreLine s) =
        twoRestartCurrentIntrinsicPhysicalJointReturn source
          configuration.phase_coprime (jointLine s) := by
    unfold twoRestartCurrentParametricCoreReturn
      twoRestartCurrentIntrinsicPhysicalJointReturn
    rw [hstate, hq]
  have hidentity (s : ℝ) :
      twoRestartNormalVectorCLM source
          (twoRestartCurrentParametricCoreState source qa (coreLine s)) =
        identityLine s := by
    rw [hstate]
    change twoRestartNormalVectorCLM source
        (p.2 + s • normal.2) = b + s • e
    rw [map_add, map_smul]
    congr 1
    funext i
    let k : Fin (1 + (r - 1)) := Fin.cast
      (by have hr := source.restart_ge_four; omega) i
    have hi : i = Fin.cast
        (by have hr := source.restart_ge_four; omega) k := by
      apply Fin.ext
      rfl
    rw [hi]
    refine Fin.addCases ?_ ?_ k
    · intro i0
      fin_cases i0
      have hidx : Fin.cast
          (by have hr := source.restart_ge_four; omega)
          (Fin.castAdd (r - 1) (0 : Fin 1)) =
          (⟨0, by have hr := source.restart_ge_four; omega⟩ : Fin r) := by
        apply Fin.ext
        rfl
      have happ : Fin.append ![1] (0 : Fin (r - 1) → ℝ)
          (0 : Fin (1 + (r - 1))) = 1 := by
        rw [show (0 : Fin (1 + (r - 1))) =
            Fin.castAdd (r - 1) (0 : Fin 1) by
          apply Fin.ext
          rfl]
        simp
      simp [normal, twoRestartIntrinsicNormalDirection, e,
        twoRestartCurrentCoreNormalBasis,
        twoRestartNormalVectorCLM,
        twoRestartNormalVector, hidx, happ]
    · intro j
      have hidx_ne : Fin.cast
          (by have hr := source.restart_ge_four; omega)
          (Fin.natAdd 1 j) ≠
          (⟨0, by have hr := source.restart_ge_four; omega⟩ : Fin r) := by
        intro h
        have hv := congrArg Fin.val h
        simp at hv
      simp [normal, twoRestartIntrinsicNormalDirection, e,
        twoRestartCurrentCoreNormalBasis,
        twoRestartNormalVectorCLM,
        twoRestartNormalVector, Pi.single_apply, hidx_ne]
  have hfun :
      (fun s ↦ twoRestartCurrentParametricCoreIncrement source
        configuration.phase_coprime qa (coreLine s)) =
        fun s ↦ twoRestartNormalVectorCLM source
            (twoRestartCurrentIntrinsicPhysicalJointReturn source
              configuration.phase_coprime (jointLine s)) -
          identityLine s := by
    funext s
    unfold twoRestartCurrentParametricCoreIncrement
    rw [hreturnEq]
    change twoRestartNormalVectorCLM source
        (twoRestartCurrentIntrinsicPhysicalJointReturn source
          configuration.phase_coprime (jointLine s)) -
      twoRestartNormalVectorCLM source
        (twoRestartCurrentParametricCoreState source qa (coreLine s)) = _
    rw [hidentity]
  have hincSmooth : ContDiffAt ℝ 2
      (twoRestartCurrentParametricCoreIncrement source
        configuration.phase_coprime qa) 0 := hfiber.contDiffAt
  have hjointSmooth : ContDiffAt ℝ 2
      (twoRestartCurrentIntrinsicPhysicalJointReturn source
        configuration.phase_coprime) p := by
    simpa only [p] using hjoint.contDiffAt (n := 2)
  have hcoreLineSmooth : ContDiffAt ℝ 2 coreLine 0 :=
    contDiffAt_sixNodeCoordinateLine_two 0 e
  have hjointLineSmooth : ContDiffAt ℝ 2 jointLine 0 :=
    contDiffAt_sixNodeCoordinateLine_two p normal
  have hjointAlongSmooth : ContDiffAt ℝ 2
      (fun s ↦ twoRestartCurrentIntrinsicPhysicalJointReturn source
        configuration.phase_coprime (jointLine s)) 0 := by
    have hout : ContDiffAt ℝ 2
        (twoRestartCurrentIntrinsicPhysicalJointReturn source
          configuration.phase_coprime) (jointLine 0) := by
      simpa [jointLine, sixNodeCoordinateLine] using hjointSmooth
    change ContDiffAt ℝ 2
      ((twoRestartCurrentIntrinsicPhysicalJointReturn source
        configuration.phase_coprime) ∘ jointLine) 0
    exact hout.comp 0 hjointLineSmooth
  have hselectedSmooth : ContDiffAt ℝ 2
      (fun s ↦ twoRestartNormalVectorCLM source
        (twoRestartCurrentIntrinsicPhysicalJointReturn source
          configuration.phase_coprime (jointLine s))) 0 := by
    change ContDiffAt ℝ 2
      ((twoRestartNormalVectorCLM source) ∘
        fun s ↦ twoRestartCurrentIntrinsicPhysicalJointReturn source
          configuration.phase_coprime (jointLine s)) 0
    exact (twoRestartNormalVectorCLM source).contDiff.contDiffAt.comp 0
      hjointAlongSmooth
  have hidentitySmooth : ContDiffAt ℝ 2 identityLine 0 :=
    contDiffAt_sixNodeCoordinateLine_two b e
  have hincHessian :=
    fderiv_fderiv_apply_eq_iteratedDeriv_two_coordinateLine
      hincSmooth (v := e)
  have hjointHessian :=
    fderiv_fderiv_apply_eq_iteratedDeriv_two_coordinateLine
      hjointSmooth (v := normal)
  have hiter :
      iteratedDeriv 2
          (fun s ↦ twoRestartCurrentParametricCoreIncrement source
            configuration.phase_coprime qa (coreLine s)) 0 =
        twoRestartNormalVectorCLM source
          (iteratedDeriv 2
            (fun s ↦ twoRestartCurrentIntrinsicPhysicalJointReturn source
              configuration.phase_coprime (jointLine s)) 0) := by
    rw [hfun]
    rw [show (fun s ↦ twoRestartNormalVectorCLM source
          (twoRestartCurrentIntrinsicPhysicalJointReturn source
            configuration.phase_coprime (jointLine s)) - identityLine s) =
        (fun s ↦ twoRestartNormalVectorCLM source
          (twoRestartCurrentIntrinsicPhysicalJointReturn source
            configuration.phase_coprime (jointLine s))) - identityLine by rfl]
    rw [iteratedDeriv_sub hselectedSmooth hidentitySmooth]
    rw [spectral_iteratedDeriv_clm_comp_two
      (twoRestartNormalVectorCLM source) hjointAlongSmooth]
    rw [iteratedDeriv_two_sixNodeCoordinateLine]
    simp
  simpa only [source] using hincHessian.trans (hiter.trans
    (congrArg (twoRestartNormalVectorCLM source)
      hjointHessian.symm))

end

end ProofProject
