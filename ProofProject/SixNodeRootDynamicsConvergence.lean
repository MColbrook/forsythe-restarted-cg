module

public import ProofProject.SixNodeSignedRootIncrement
public import ProofProject.SixNodeOrbitRootConvergence

@[expose] public section


/-!
# Abstract convergence of the labelled six-node roots

The exact two-block root increment has two phase contributions.  A
one-crossing recurrence for the incoming root normal controls the first
contribution.  The theorem below isolates the additional input needed to
control the intermediate-phase contribution: absolute summability.

The summable perturbation gives finite total variation and convergence.
Each limit lies in the corresponding closed spectral rectangle.
-/

namespace ProofProject

noncomputable section

open Filter Set

/-- Two bounded root sequences converge if their principal signed increments
are driven by one-crossing normals and all remaining phase contributions are
absolutely summable.  The limits remain in their respective closed
rectangles. -/
theorem twoRoot_tendsto_in_rectangles_of_oneCrossing_summable_perturbation
    {rho sigma zRho zSigma multiplierRho multiplierSigma
      forcingRho forcingSigma xiRho xiSigma
      coefficientRho coefficientSigma perturbationRho perturbationSigma :
        ℕ → ℝ}
    {rhoLo rhoHi sigmaLo sigmaHi : ℝ} {N : ℕ}
    (hrho : ∀ n, rho n ∈ Icc rhoLo rhoHi)
    (hsigma : ∀ n, sigma n ∈ Icc sigmaLo sigmaHi)
    (hrecRho : ∀ n,
      zRho (n + 1) =
        multiplierRho n * zRho n + forcingRho n + xiRho n)
    (hrecSigma : ∀ n,
      zSigma (n + 1) =
        multiplierSigma n * zSigma n + forcingSigma n + xiSigma n)
    (hbarrierRho : ∀ n, N ≤ n → 0 ≤ zRho n →
      -(multiplierRho n * zRho n + forcingRho n) ≤ xiRho n)
    (hbarrierSigma : ∀ n, N ≤ n → 0 ≤ zSigma n →
      -(multiplierSigma n * zSigma n + forcingSigma n) ≤ xiSigma n)
    (hcoefficientRho : ∀ n, N ≤ n → coefficientRho n ≤ 0)
    (hcoefficientSigma : ∀ n, N ≤ n → 0 ≤ coefficientSigma n)
    (hperturbationRho : Summable (fun n ↦ |perturbationRho n|))
    (hperturbationSigma : Summable (fun n ↦ |perturbationSigma n|))
    (hstepRho : ∀ n, rho (n + 1) - rho n =
      coefficientRho n * zRho n + perturbationRho n)
    (hstepSigma : ∀ n, sigma (n + 1) - sigma n =
      coefficientSigma n * zSigma n + perturbationSigma n) :
    ∃ rhoStar sigmaStar : ℝ,
      rhoStar ∈ Icc rhoLo rhoHi ∧
      sigmaStar ∈ Icc sigmaLo sigmaHi ∧
      Tendsto rho atTop (nhds rhoStar) ∧
      Tendsto sigma atTop (nhds sigmaStar) ∧
      Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) := by
  have hrhoBelow : BddBelow (Set.range rho) := by
    refine ⟨rhoLo, ?_⟩
    rintro x ⟨n, rfl⟩
    exact (hrho n).1
  have hrhoAbove : BddAbove (Set.range rho) := by
    refine ⟨rhoHi, ?_⟩
    rintro x ⟨n, rfl⟩
    exact (hrho n).2
  have hsigmaBelow : BddBelow (Set.range sigma) := by
    refine ⟨sigmaLo, ?_⟩
    rintro x ⟨n, rfl⟩
    exact (hsigma n).1
  have hsigmaAbove : BddAbove (Set.range sigma) := by
    refine ⟨sigmaHi, ?_⟩
    rintro x ⟨n, rfl⟩
    exact (hsigma n).2
  obtain ⟨hrhoVariation, rhoStar, hrhoTendsto⟩ :=
    robust_oneCrossing_finiteVariation
      (alpha := rho) (z := zRho)
      (multiplier := multiplierRho) (forcing := forcingRho) (xi := xiRho)
      (coefficient := coefficientRho)
      (cross := perturbationRho) (error := fun _ ↦ 0)
      (budget := fun n ↦ |perturbationRho n|)
      (N := N) (C := 1)
      hrhoBelow hrhoAbove hrecRho hbarrierRho hperturbationRho
      (by intro n; simp) (by intro n; simp)
      (by intro n; simpa using hstepRho n)
      (Or.inr hcoefficientRho)
  obtain ⟨hsigmaVariation, sigmaStar, hsigmaTendsto⟩ :=
    robust_oneCrossing_finiteVariation
      (alpha := sigma) (z := zSigma)
      (multiplier := multiplierSigma) (forcing := forcingSigma)
      (xi := xiSigma) (coefficient := coefficientSigma)
      (cross := perturbationSigma) (error := fun _ ↦ 0)
      (budget := fun n ↦ |perturbationSigma n|)
      (N := N) (C := 1)
      hsigmaBelow hsigmaAbove hrecSigma hbarrierSigma hperturbationSigma
      (by intro n; simp) (by intro n; simp)
      (by intro n; simpa using hstepSigma n)
      (Or.inl hcoefficientSigma)
  have hrhoStar : rhoStar ∈ Icc rhoLo rhoHi :=
    isClosed_Icc.mem_of_tendsto hrhoTendsto (Eventually.of_forall hrho)
  have hsigmaStar : sigmaStar ∈ Icc sigmaLo sigmaHi :=
    isClosed_Icc.mem_of_tendsto hsigmaTendsto (Eventually.of_forall hsigma)
  exact ⟨rhoStar, sigmaStar, hrhoStar, hsigmaStar,
    hrhoTendsto, hsigmaTendsto, hrhoVariation, hsigmaVariation⟩

/-- Form matching the exact signed two-phase increment: the first phase is
the one-crossing principal normal, and the second phase is the summable
perturbation. -/
theorem twoRoot_tendsto_in_rectangles_of_twoPhase_signed_normal
    {rho sigma zRho₀ zRho₁ zSigma₀ zSigma₁
      multiplierRho multiplierSigma forcingRho forcingSigma xiRho xiSigma
      coefficientRho₀ coefficientRho₁
      coefficientSigma₀ coefficientSigma₁ : ℕ → ℝ}
    {rhoLo rhoHi sigmaLo sigmaHi : ℝ} {N : ℕ}
    (hrho : ∀ n, rho n ∈ Icc rhoLo rhoHi)
    (hsigma : ∀ n, sigma n ∈ Icc sigmaLo sigmaHi)
    (hrecRho : ∀ n,
      zRho₀ (n + 1) =
        multiplierRho n * zRho₀ n + forcingRho n + xiRho n)
    (hrecSigma : ∀ n,
      zSigma₀ (n + 1) =
        multiplierSigma n * zSigma₀ n + forcingSigma n + xiSigma n)
    (hbarrierRho : ∀ n, N ≤ n → 0 ≤ zRho₀ n →
      -(multiplierRho n * zRho₀ n + forcingRho n) ≤ xiRho n)
    (hbarrierSigma : ∀ n, N ≤ n → 0 ≤ zSigma₀ n →
      -(multiplierSigma n * zSigma₀ n + forcingSigma n) ≤ xiSigma n)
    (hcoefficientRho₀ : ∀ n, N ≤ n → coefficientRho₀ n ≤ 0)
    (hcoefficientSigma₀ : ∀ n, N ≤ n → 0 ≤ coefficientSigma₀ n)
    (hintermediateRho :
      Summable (fun n ↦ |coefficientRho₁ n * zRho₁ n|))
    (hintermediateSigma :
      Summable (fun n ↦ |coefficientSigma₁ n * zSigma₁ n|))
    (hstepRho : ∀ n, rho (n + 1) - rho n =
      coefficientRho₀ n * zRho₀ n +
        coefficientRho₁ n * zRho₁ n)
    (hstepSigma : ∀ n, sigma (n + 1) - sigma n =
      coefficientSigma₀ n * zSigma₀ n +
        coefficientSigma₁ n * zSigma₁ n) :
    ∃ rhoStar sigmaStar : ℝ,
      rhoStar ∈ Icc rhoLo rhoHi ∧
      sigmaStar ∈ Icc sigmaLo sigmaHi ∧
      Tendsto rho atTop (nhds rhoStar) ∧
      Tendsto sigma atTop (nhds sigmaStar) ∧
      Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) := by
  exact twoRoot_tendsto_in_rectangles_of_oneCrossing_summable_perturbation
    hrho hsigma hrecRho hrecSigma hbarrierRho hbarrierSigma
    hcoefficientRho₀ hcoefficientSigma₀
    hintermediateRho hintermediateSigma hstepRho hstepSigma

/-- Once the selected shifted orbit roots satisfy the preceding two-phase
one-crossing hypotheses, the existing recovery theorem upgrades their
convergence to convergence of both signed orbit parities. -/
theorem sixNodeOrbit_even_odd_tendsto_of_shifted_twoPhase_signed_normal
    {lam : Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    {y : ℕ → Fin 6 → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {shift : ℕ} {rho sigma : ℕ → ℝ}
    (hrho : ∀ n, rho n ∈ Icc (lam 1) (lam 2))
    (hsigma : ∀ n, sigma n ∈ Icc (lam 3) (lam 4))
    (hfactor : ∀ n,
      sixNodeExplicitRecoveredQuadratic lam
          (spectralWeight (y (2 * (shift + n)))) =
        (Polynomial.X - Polynomial.C (rho n)) *
          (Polynomial.X - Polynomial.C (sigma n)))
    {zRho₀ zRho₁ zSigma₀ zSigma₁
      multiplierRho multiplierSigma forcingRho forcingSigma xiRho xiSigma
      coefficientRho₀ coefficientRho₁
      coefficientSigma₀ coefficientSigma₁ : ℕ → ℝ}
    {N : ℕ}
    (hrecRho : ∀ n,
      zRho₀ (n + 1) =
        multiplierRho n * zRho₀ n + forcingRho n + xiRho n)
    (hrecSigma : ∀ n,
      zSigma₀ (n + 1) =
        multiplierSigma n * zSigma₀ n + forcingSigma n + xiSigma n)
    (hbarrierRho : ∀ n, N ≤ n → 0 ≤ zRho₀ n →
      -(multiplierRho n * zRho₀ n + forcingRho n) ≤ xiRho n)
    (hbarrierSigma : ∀ n, N ≤ n → 0 ≤ zSigma₀ n →
      -(multiplierSigma n * zSigma₀ n + forcingSigma n) ≤ xiSigma n)
    (hcoefficientRho₀ : ∀ n, N ≤ n → coefficientRho₀ n ≤ 0)
    (hcoefficientSigma₀ : ∀ n, N ≤ n → 0 ≤ coefficientSigma₀ n)
    (hintermediateRho :
      Summable (fun n ↦ |coefficientRho₁ n * zRho₁ n|))
    (hintermediateSigma :
      Summable (fun n ↦ |coefficientSigma₁ n * zSigma₁ n|))
    (hstepRho : ∀ n, rho (n + 1) - rho n =
      coefficientRho₀ n * zRho₀ n +
        coefficientRho₁ n * zRho₁ n)
    (hstepSigma : ∀ n, sigma (n + 1) - sigma n =
      coefficientSigma₀ n * zSigma₀ n +
        coefficientSigma₁ n * zSigma₁ n) :
    ∃ rhoStar sigmaStar : ℝ,
      rhoStar ∈ Icc (lam 1) (lam 2) ∧
      sigmaStar ∈ Icc (lam 3) (lam 4) ∧
      Tendsto rho atTop (nhds rhoStar) ∧
      Tendsto sigma atTop (nhds sigmaStar) ∧
      Summable (fun n ↦ |rho (n + 1) - rho n|) ∧
      Summable (fun n ↦ |sigma (n + 1) - sigma n|) ∧
      ∃ u v : Fin 6 → ℝ,
        Tendsto (fun n ↦ y (2 * n)) atTop (nhds u) ∧
        Tendsto (fun n ↦ y (2 * n + 1)) atTop (nhds v) := by
  obtain ⟨rhoStar, sigmaStar, hrhoStar, hsigmaStar,
      hrhoTendsto, hsigmaTendsto, hrhoVariation, hsigmaVariation⟩ :=
    twoRoot_tendsto_in_rectangles_of_twoPhase_signed_normal
      hrho hsigma hrecRho hrecSigma hbarrierRho hbarrierSigma
      hcoefficientRho₀ hcoefficientSigma₀
      hintermediateRho hintermediateSigma hstepRho hstepSigma
  obtain ⟨u, v, hu, hv⟩ :=
    sixNodeOrbit_even_odd_tendsto_of_shifted_recoveredRoots_tendsto
      hord hblock hnonzero data hcard hfactor hrhoTendsto hsigmaTendsto
  exact ⟨rhoStar, sigmaStar, hrhoStar, hsigmaStar,
    hrhoTendsto, hsigmaTendsto, hrhoVariation, hsigmaVariation,
    u, v, hu, hv⟩

end

end ProofProject
