module

public import ProofProject.SixNodeCompletionActualWeightFiniteColon

@[expose] public section


/-!
# Tail normal forms from eventual actual scalar-colon equations

This module gives the purely sequential last step of an actual-weight
colon calculation. Eventual exact scalar equations, eventual transverse
bounds, and convergence of the two primary coefficients are restricted to
one tail and fed to the uniform normal-form constructor.
-/

namespace ProofProject

noncomputable section

open Filter

namespace SixNodePseudoOrbitFactorSequenceData

/-- Turn eventual actual-weight scalar-colon data into the shifted uniform
normal form consumed by the completion sampler. -/
theorem
    exists_shift_uniformCurrentReturnRootNormalForm_with_actualPrimaryTendsto_of_eventuallyScalarColonEquations
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (lowerPrimary upperPrimary lowerTransverse upperTransverse : ℕ → ℝ)
    (hlowerTracking : Tendsto (fun n ↦
      lowerPrimary n -
        sixNodeLowerRootPrincipalCoefficient
          lam (w n) (rho n) (sigma n)) atTop (nhds 0))
    (hupperTracking : Tendsto (fun n ↦
      upperPrimary n -
        sixNodeUpperRootPrincipalCoefficient
          lam (w n) (rho n) (sigma n)) atTop (nhds 0))
    (crossBound : ℝ) (hcrossBound : 0 ≤ crossBound)
    (hcross : ∀ᶠ n in atTop,
      |lowerTransverse n| ≤ crossBound ∧
      |upperTransverse n| ≤ crossBound)
    (hcolon : ∀ᶠ n in atTop,
      rhoReturn n - rho n =
          sixNodeLowerRootGapWeight lam (rho n) *
            (data.lowerIncomingNormal n * lowerPrimary n +
              sixNodeUpperRootGapWeight lam (sigma n) *
                data.upperIncomingNormal n ^ 2 * lowerTransverse n) ∧
        sigmaReturn n - sigma n =
          sixNodeUpperRootGapWeight lam (sigma n) *
            (data.upperIncomingNormal n * upperPrimary n +
              sixNodeLowerRootGapWeight lam (rho n) *
                data.lowerIncomingNormal n ^ 2 * upperTransverse n)) :
    ∃ N : ℕ, ∃ uniform :
        UniformCurrentReturnRootNormalForm hord (data.shift N),
      Tendsto (fun n ↦ uniform.normalForm.coefficientRho n -
          sixNodeLowerRootPrincipalCoefficient
            lam (w (N + n)) (rho (N + n)) (sigma (N + n)))
        atTop (nhds 0) ∧
      Tendsto (fun n ↦ uniform.normalForm.coefficientSigma n -
          sixNodeUpperRootPrincipalCoefficient
            lam (w (N + n)) (rho (N + n)) (sigma (N + n)))
        atTop (nhds 0) := by
  have hlowerRate : 0 < sixNodeLowerRootPrincipalRate lam / 2 :=
    div_pos (sixNodeLowerRootPrincipalRate_pos hord) (by norm_num)
  have hupperRate : 0 < sixNodeUpperRootPrincipalRate lam / 2 :=
    div_pos (sixNodeUpperRootPrincipalRate_pos hord) (by norm_num)
  have hlowerClose : ∀ᶠ n in atTop,
      |lowerPrimary n -
          sixNodeLowerRootPrincipalCoefficient
            lam (w n) (rho n) (sigma n)| ≤
        sixNodeLowerRootPrincipalRate lam / 2 := by
    have hball := hlowerTracking.eventually
      (Metric.ball_mem_nhds (0 : ℝ) hlowerRate)
    filter_upwards [hball] with n hn
    have habs : |lowerPrimary n -
        sixNodeLowerRootPrincipalCoefficient
          lam (w n) (rho n) (sigma n)| <
        sixNodeLowerRootPrincipalRate lam / 2 := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hn
    exact habs.le
  have hupperClose : ∀ᶠ n in atTop,
      |upperPrimary n -
          sixNodeUpperRootPrincipalCoefficient
            lam (w n) (rho n) (sigma n)| ≤
        sixNodeUpperRootPrincipalRate lam / 2 := by
    have hball := hupperTracking.eventually
      (Metric.ball_mem_nhds (0 : ℝ) hupperRate)
    filter_upwards [hball] with n hn
    have habs : |upperPrimary n -
        sixNodeUpperRootPrincipalCoefficient
          lam (w n) (rho n) (sigma n)| <
        sixNodeUpperRootPrincipalRate lam / 2 := by
      simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hn
    exact habs.le
  have hall : ∀ᶠ n in atTop,
      |lowerPrimary n -
          sixNodeLowerRootPrincipalCoefficient
            lam (w n) (rho n) (sigma n)| ≤
          sixNodeLowerRootPrincipalRate lam / 2 ∧
      |upperPrimary n -
          sixNodeUpperRootPrincipalCoefficient
            lam (w n) (rho n) (sigma n)| ≤
          sixNodeUpperRootPrincipalRate lam / 2 ∧
      (|lowerTransverse n| ≤ crossBound ∧
        |upperTransverse n| ≤ crossBound) ∧
      (rhoReturn n - rho n =
          sixNodeLowerRootGapWeight lam (rho n) *
            (data.lowerIncomingNormal n * lowerPrimary n +
              sixNodeUpperRootGapWeight lam (sigma n) *
                data.upperIncomingNormal n ^ 2 * lowerTransverse n) ∧
        sigmaReturn n - sigma n =
          sixNodeUpperRootGapWeight lam (sigma n) *
            (data.upperIncomingNormal n * upperPrimary n +
              sixNodeLowerRootGapWeight lam (rho n) *
                data.lowerIncomingNormal n ^ 2 * upperTransverse n)) := by
    filter_upwards [hlowerClose, hupperClose, hcross, hcolon] with n hl hu hc he
    exact ⟨hl, hu, hc, he⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hall
  let lowerPrimaryTail : ℕ → ℝ := fun n ↦ lowerPrimary (N + n)
  let upperPrimaryTail : ℕ → ℝ := fun n ↦ upperPrimary (N + n)
  let lowerTransverseTail : ℕ → ℝ := fun n ↦ lowerTransverse (N + n)
  let upperTransverseTail : ℕ → ℝ := fun n ↦ upperTransverse (N + n)
  have htail (n : ℕ) := hN (N + n) (Nat.le_add_right N n)
  have hlowerColonTail (n : ℕ) :
      rhoReturn (N + n) - rho (N + n) =
        sixNodeLowerRootGapWeight lam (rho (N + n)) *
          ((data.shift N).lowerIncomingNormal n * lowerPrimaryTail n +
            sixNodeUpperRootGapWeight lam (sigma (N + n)) *
              (data.shift N).upperIncomingNormal n ^ 2 *
                lowerTransverseTail n) := by
    simpa only [lowerPrimaryTail, lowerTransverseTail,
      shift_lowerIncomingNormal, shift_upperIncomingNormal] using
        (htail n).2.2.2.1
  have hupperColonTail (n : ℕ) :
      sigmaReturn (N + n) - sigma (N + n) =
        sixNodeUpperRootGapWeight lam (sigma (N + n)) *
          ((data.shift N).upperIncomingNormal n * upperPrimaryTail n +
            sixNodeLowerRootGapWeight lam (rho (N + n)) *
              (data.shift N).lowerIncomingNormal n ^ 2 *
                upperTransverseTail n) := by
    simpa only [upperPrimaryTail, upperTransverseTail,
      shift_lowerIncomingNormal, shift_upperIncomingNormal] using
        (htail n).2.2.2.2
  let uniform : UniformCurrentReturnRootNormalForm hord (data.shift N) :=
    uniformCurrentReturnRootNormalForm_of_actualScalarColonEquations
      hord (data.shift N)
      lowerPrimaryTail upperPrimaryTail
      lowerTransverseTail upperTransverseTail
      hlowerColonTail hupperColonTail hcrossBound
      (fun n ↦ (htail n).2.2.1.1)
      (fun n ↦ (htail n).2.2.1.2)
      (fun n ↦ (htail n).1)
      (fun n ↦ (htail n).2.1)
  refine ⟨N, uniform, ?_, ?_⟩
  · have htailTracking :=
      hlowerTracking.comp (tendsto_add_atTop_nat N)
    simpa only [uniform,
      uniformCurrentReturnRootNormalForm_of_actualScalarColonEquations,
      lowerPrimaryTail, Function.comp_def, Nat.add_comm] using htailTracking
  · have htailTracking :=
      hupperTracking.comp (tendsto_add_atTop_nat N)
    simpa only [uniform,
      uniformCurrentReturnRootNormalForm_of_actualScalarColonEquations,
      upperPrimaryTail, Function.comp_def, Nat.add_comm] using htailTracking

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
