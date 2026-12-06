module

public import ProofProject.SixNodeCompletionSignedEndpointCoefficientBound

@[expose] public section


/-!
# Direct scalar-colon construction of the six-node root normal form

Once the two scalar colon equations are known, the polynomial presentation
has served its purpose. This module constructs the normal form
directly from those equations. Besides shortening the dependency path, it
retains the identity of the primary coefficient sequences, which supplies
the bounded coefficients needed in the neutral-free geometric branch.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped BigOperators

namespace SixNodePseudoOrbitFactorSequenceData

/-- Direct quantitative normal form from the two exact scalar colon
equations and their coefficient bounds. -/
def uniformCurrentReturnRootNormalForm_of_scalarColonEquations
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam)
    (lowerPrimary upperPrimary lowerTransverse upperTransverse : ℕ → ℝ)
    (hlower : ∀ n,
      rhoReturn n - rho n =
        sixNodeLowerRootGapWeight lam (rho n) *
          (data.lowerIncomingNormal n * lowerPrimary n +
            sixNodeUpperRootGapWeight lam (sigma n) *
              data.upperIncomingNormal n ^ 2 * lowerTransverse n))
    (hupper : ∀ n,
      sigmaReturn n - sigma n =
        sixNodeUpperRootGapWeight lam (sigma n) *
          (data.upperIncomingNormal n * upperPrimary n +
            sixNodeLowerRootGapWeight lam (rho n) *
              data.lowerIncomingNormal n ^ 2 * upperTransverse n))
    {crossBound : ℝ} (hcross : 0 ≤ crossBound)
    (hlowerTransverse : ∀ n, |lowerTransverse n| ≤ crossBound)
    (hupperTransverse : ∀ n, |upperTransverse n| ≤ crossBound)
    (hlowerPrimary : ∀ n,
      |lowerPrimary n -
          sixNodeLowerRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n)| ≤
        sixNodeLowerRootPrincipalRate lam / 2)
    (hupperPrimary : ∀ n,
      |upperPrimary n -
          sixNodeUpperRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n)| ≤
        sixNodeUpperRootPrincipalRate lam / 2) :
    UniformCurrentReturnRootNormalForm hord data := by
  let normalForm : CurrentReturnRootNormalForm data := {
    coefficientRho := lowerPrimary
    coefficientSigma := upperPrimary
    crossCoeffRho := lowerTransverse
    crossCoeffSigma := upperTransverse
    lower_currentToReturn := fun n ↦ by
      rw [hlower n]
      ring
    upper_currentToReturn := fun n ↦ by
      rw [hupper n]
      ring }
  refine {
    normalForm := normalForm
    lowerRate := sixNodeLowerRootPrincipalRate lam / 2
    upperRate := sixNodeUpperRootPrincipalRate lam / 2
    crossBound := crossBound
    lowerRate_pos := div_pos (sixNodeLowerRootPrincipalRate_pos hord)
      (by norm_num)
    upperRate_pos := div_pos (sixNodeUpperRootPrincipalRate_pos hord)
      (by norm_num)
    crossBound_nonneg := hcross
    coefficientRho_le := ?_
    coefficientSigma_ge := ?_
    crossCoeffRho_bound := hlowerTransverse
    crossCoeffSigma_bound := hupperTransverse }
  · intro n
    have hprincipal :=
      (sixNodeRootPrincipalCoefficients_uniform_rates hord
        (base n).property.1 (base n).property.2.1
        (data.root0 n).2.1 (data.root0 n).2.2).1
    have hclose := (abs_le.mp (hlowerPrimary n)).2
    dsimp only [normalForm]
    linarith
  · intro n
    have hprincipal :=
      (sixNodeRootPrincipalCoefficients_uniform_rates hord
        (base n).property.1 (base n).property.2.1
        (data.root0 n).2.1 (data.root0 n).2.2).2
    have hclose := (abs_le.mp (hupperPrimary n)).1
    dsimp only [normalForm]
    linarith

/-- Four pointwise signed colon germs produce, on one common tail, a
uniform root normal form whose two primary coefficients have one common
absolute bound.  All finite shifts from coefficient persistence, exact
colon realization, and boundedness are merged here. -/
theorem
    exists_shift_uniformCurrentReturnRootNormalForm_with_abs_primary_bounds_of_pointwiseSignedEndpointGerms
    {X : Type*} [TopologicalSpace X]
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam)
    (chart : ℕ → SixNodeSignedEndpointChartIndex)
    (point : ℕ → X)
    (center : SixNodeSignedEndpointChartIndex → X)
    (hpoint : ∀ j, Tendsto
      (fun n ↦ if chart n = j then point n else center j)
      atTop (nhds (center j)))
    (lowerPrimary upperPrimary lowerTransverse upperTransverse :
      SixNodeSignedEndpointChartIndex → X → ℝ)
    (hlowerPrimaryContinuous : ∀ j,
      ContinuousAt (lowerPrimary j) (center j))
    (hupperPrimaryContinuous : ∀ j,
      ContinuousAt (upperPrimary j) (center j))
    (hlowerTransverseContinuous : ∀ j,
      ContinuousAt (lowerTransverse j) (center j))
    (hupperTransverseContinuous : ∀ j,
      ContinuousAt (upperTransverse j) (center j))
    (lowerNominal upperNominal : SixNodeSignedEndpointChartIndex → ℝ)
    (hlowerZero : ∀ j, lowerPrimary j (center j) = lowerNominal j)
    (hupperZero : ∀ j, upperPrimary j (center j) = upperNominal j)
    (hlowerReference : Tendsto
      (fun n ↦
        sixNodeLowerRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n) -
          lowerNominal (chart n))
      atTop (nhds 0))
    (hupperReference : Tendsto
      (fun n ↦
        sixNodeUpperRootPrincipalCoefficient lam
            (base n : Fin 6 → ℝ) (rho n) (sigma n) -
          upperNominal (chart n))
      atTop (nhds 0))
    (hlowerColon : ∀ᶠ n in atTop,
      rhoReturn n - rho n =
        sixNodeLowerRootGapWeight lam (rho n) *
          (data.lowerIncomingNormal n *
              lowerPrimary (chart n) (point n) +
            sixNodeUpperRootGapWeight lam (sigma n) *
              data.upperIncomingNormal n ^ 2 *
                lowerTransverse (chart n) (point n)))
    (hupperColon : ∀ᶠ n in atTop,
      sigmaReturn n - sigma n =
        sixNodeUpperRootGapWeight lam (sigma n) *
          (data.upperIncomingNormal n *
              upperPrimary (chart n) (point n) +
            sixNodeLowerRootGapWeight lam (rho n) *
              data.lowerIncomingNormal n ^ 2 *
                upperTransverse (chart n) (point n))) :
    ∃ N : ℕ, ∃ uniform :
        UniformCurrentReturnRootNormalForm hord (data.shift N),
      ∃ B₀ : ℝ, 0 ≤ B₀ ∧
        (∀ n, |uniform.normalForm.coefficientRho n| ≤ B₀) ∧
        ∀ n, |uniform.normalForm.coefficientSigma n| ≤ B₀ := by
  obtain ⟨N₁, M, hM, hbounds⟩ :=
    exists_tail_uniformBounds_of_pointwiseSignedEndpointGerms
      chart point center hpoint
      lowerPrimary upperPrimary lowerTransverse upperTransverse
      hlowerPrimaryContinuous hupperPrimaryContinuous
      hlowerTransverseContinuous hupperTransverseContinuous
      lowerNominal upperNominal hlowerZero hupperZero
      (fun n ↦ sixNodeLowerRootPrincipalCoefficient lam
        (base n : Fin 6 → ℝ) (rho n) (sigma n))
      (fun n ↦ sixNodeUpperRootPrincipalCoefficient lam
        (base n : Fin 6 → ℝ) (rho n) (sigma n))
      hlowerReference hupperReference
      (sixNodeLowerRootPrincipalRate_pos hord)
      (sixNodeUpperRootPrincipalRate_pos hord)
  obtain ⟨N₂, hcolon⟩ :=
    eventually_atTop.mp (hlowerColon.and hupperColon)
  obtain ⟨N₃, B₀, hB₀, habs⟩ :=
    exists_shift_common_abs_bound_two_pointwiseSignedEndpointGerms
      chart point center hpoint lowerPrimary upperPrimary
      hlowerPrimaryContinuous hupperPrimaryContinuous
  let N : ℕ := N₁ + N₂ + N₃
  let lowerPrimaryTail : ℕ → ℝ := fun n ↦
    lowerPrimary (chart (N + n)) (point (N + n))
  let upperPrimaryTail : ℕ → ℝ := fun n ↦
    upperPrimary (chart (N + n)) (point (N + n))
  let lowerTransverseTail : ℕ → ℝ := fun n ↦
    lowerTransverse (chart (N + n)) (point (N + n))
  let upperTransverseTail : ℕ → ℝ := fun n ↦
    upperTransverse (chart (N + n)) (point (N + n))
  have hboundsTail (n : ℕ) :
      |lowerTransverseTail n| ≤ M ∧
      |upperTransverseTail n| ≤ M ∧
      |lowerPrimaryTail n -
          sixNodeLowerRootPrincipalCoefficient lam
            (base (N + n) : Fin 6 → ℝ)
            (rho (N + n)) (sigma (N + n))| ≤
        sixNodeLowerRootPrincipalRate lam / 2 ∧
      |upperPrimaryTail n -
          sixNodeUpperRootPrincipalCoefficient lam
            (base (N + n) : Fin 6 → ℝ)
            (rho (N + n)) (sigma (N + n))| ≤
        sixNodeUpperRootPrincipalRate lam / 2 := by
    simpa only [N, lowerPrimaryTail, upperPrimaryTail,
      lowerTransverseTail, upperTransverseTail, Nat.add_assoc] using
        hbounds (N₂ + N₃ + n)
  have hcolonTailLower (n : ℕ) :
      rhoReturn (N + n) - rho (N + n) =
        sixNodeLowerRootGapWeight lam (rho (N + n)) *
          ((data.shift N).lowerIncomingNormal n * lowerPrimaryTail n +
            sixNodeUpperRootGapWeight lam (sigma (N + n)) *
              (data.shift N).upperIncomingNormal n ^ 2 *
                lowerTransverseTail n) := by
    have h := (hcolon (N + n) (by omega)).1
    simpa only [lowerPrimaryTail, lowerTransverseTail,
      shift_lowerIncomingNormal, shift_upperIncomingNormal] using h
  have hcolonTailUpper (n : ℕ) :
      sigmaReturn (N + n) - sigma (N + n) =
        sixNodeUpperRootGapWeight lam (sigma (N + n)) *
          ((data.shift N).upperIncomingNormal n * upperPrimaryTail n +
            sixNodeLowerRootGapWeight lam (rho (N + n)) *
              (data.shift N).lowerIncomingNormal n ^ 2 *
                upperTransverseTail n) := by
    have h := (hcolon (N + n) (by omega)).2
    simpa only [upperPrimaryTail, upperTransverseTail,
      shift_lowerIncomingNormal, shift_upperIncomingNormal] using h
  have habsTail (n : ℕ) :
      |lowerPrimaryTail n| ≤ B₀ ∧ |upperPrimaryTail n| ≤ B₀ := by
    simpa only [N, lowerPrimaryTail, upperPrimaryTail,
      Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        habs (N₁ + N₂ + n)
  let uniform : UniformCurrentReturnRootNormalForm hord (data.shift N) :=
    uniformCurrentReturnRootNormalForm_of_scalarColonEquations
      hord (data.shift N) (fun n ↦ base (N + n))
      lowerPrimaryTail upperPrimaryTail
      lowerTransverseTail upperTransverseTail
      hcolonTailLower hcolonTailUpper hM
      (fun n ↦ (hboundsTail n).1)
      (fun n ↦ (hboundsTail n).2.1)
      (fun n ↦ (hboundsTail n).2.2.1)
      (fun n ↦ (hboundsTail n).2.2.2)
  refine ⟨N, uniform, B₀, hB₀, ?_, ?_⟩
  · intro n
    simpa only [uniform,
      uniformCurrentReturnRootNormalForm_of_scalarColonEquations,
      lowerPrimaryTail] using (habsTail n).1
  · intro n
    simpa only [uniform,
      uniformCurrentReturnRootNormalForm_of_scalarColonEquations,
      upperPrimaryTail] using (habsTail n).2

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
