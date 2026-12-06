module

public import ProofProject.SixNodeOrbitTailRectangle

@[expose] public section


/-!
# Root sequences on a shifted six-node orbit tail

The eventual root-rectangle theorem gives existential roots separately at
each sufficiently late even phase.  This file chooses those witnesses after
one fixed tail index.  It adds no convergence assertion: the resulting
sequences are merely labelled by their two disjoint spectral intervals and
factor the explicit recovered quadratic at every shifted time.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

/-- Choose labelled strict-rectangle roots on one shifted even tail.  The
index `2 * (N + n)` is the even subsequence of the shifted full orbit
`k ↦ y (2 * N + k)`. -/
theorem threeStepOrbit_exists_shifted_strict_rootSequences
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k, ∀ i : Fin 6, y k i ≠ 0)
    (hfull : ∃ u ∈ sequentialClusterSet (fun n ↦ y (2 * n)),
      ∀ i : Fin 6, u i ≠ 0) :
    ∃ N : ℕ, ∃ rho sigma : ℕ → ℝ,
      (∀ n, SixNodeFixedSheetCubicSigns lam
        (sixNodeCanonicalCubic lam
          (spectralWeight (y (2 * (N + n)))))) ∧
      (∀ n, rho n ∈ Ioo (lam 1) (lam 2)) ∧
      (∀ n, sigma n ∈ Ioo (lam 3) (lam 4)) ∧
      ∀ n,
        sixNodeExplicitRecoveredQuadratic lam
            (spectralWeight (y (2 * (N + n)))) =
          (X - Polynomial.C (rho n)) *
            (X - Polynomial.C (sigma n)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (threeStepOrbit_even_eventually_strict_rootRectangles
      hord hblock hnonzero hfull)
  have htail (n : ℕ) :
      SixNodeFixedSheetCubicSigns lam
          (sixNodeCanonicalCubic lam
            (spectralWeight (y (2 * (N + n))))) ∧
        ∃ rho ∈ Ioo (lam 1) (lam 2),
          ∃ sigma ∈ Ioo (lam 3) (lam 4),
            sixNodeExplicitRecoveredQuadratic lam
                (spectralWeight (y (2 * (N + n)))) =
              (X - Polynomial.C rho) * (X - Polynomial.C sigma) :=
    hN (N + n) (Nat.le_add_right N n)
  have hroots (n : ℕ) :
      ∃ rho ∈ Ioo (lam 1) (lam 2),
        ∃ sigma ∈ Ioo (lam 3) (lam 4),
          sixNodeExplicitRecoveredQuadratic lam
              (spectralWeight (y (2 * (N + n)))) =
            (X - Polynomial.C rho) * (X - Polynomial.C sigma) :=
    (htail n).2
  choose rho hrho sigma hsigma hfactor using hroots
  exact ⟨N, rho, sigma, fun n ↦ (htail n).1,
    hrho, hsigma, hfactor⟩

/-- Closed bounds and the four range-boundedness facts required by the
abstract two-root convergence theorem, still without asserting convergence
or any root recurrence. -/
theorem threeStepOrbit_exists_shifted_closed_bounded_rootSequences
    {lam : Fin 6 → ℝ} {y : ℕ → Fin 6 → ℝ}
    (hord : SixNodeStrictOrder lam)
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k, ∀ i : Fin 6, y k i ≠ 0)
    (hfull : ∃ u ∈ sequentialClusterSet (fun n ↦ y (2 * n)),
      ∀ i : Fin 6, u i ≠ 0) :
    ∃ N : ℕ, ∃ rho sigma : ℕ → ℝ,
      (∀ n, SixNodeFixedSheetCubicSigns lam
        (sixNodeCanonicalCubic lam
          (spectralWeight (y (2 * (N + n)))))) ∧
      (∀ n, rho n ∈ Icc (lam 1) (lam 2)) ∧
      (∀ n, sigma n ∈ Icc (lam 3) (lam 4)) ∧
      (∀ n,
        sixNodeExplicitRecoveredQuadratic lam
            (spectralWeight (y (2 * (N + n)))) =
          (X - Polynomial.C (rho n)) *
            (X - Polynomial.C (sigma n))) ∧
      BddBelow (Set.range rho) ∧ BddAbove (Set.range rho) ∧
      BddBelow (Set.range sigma) ∧ BddAbove (Set.range sigma) := by
  obtain ⟨N, rho, sigma, hsign, hrho, hsigma, hfactor⟩ :=
    threeStepOrbit_exists_shifted_strict_rootSequences
      hord hblock hnonzero hfull
  have hrhoClosed : ∀ n, rho n ∈ Icc (lam 1) (lam 2) := by
    intro n
    exact ⟨(hrho n).1.le, (hrho n).2.le⟩
  have hsigmaClosed : ∀ n, sigma n ∈ Icc (lam 3) (lam 4) := by
    intro n
    exact ⟨(hsigma n).1.le, (hsigma n).2.le⟩
  have hrhoBelow : BddBelow (Set.range rho) := by
    refine ⟨lam 1, ?_⟩
    rintro x ⟨n, rfl⟩
    exact (hrhoClosed n).1
  have hrhoAbove : BddAbove (Set.range rho) := by
    refine ⟨lam 2, ?_⟩
    rintro x ⟨n, rfl⟩
    exact (hrhoClosed n).2
  have hsigmaBelow : BddBelow (Set.range sigma) := by
    refine ⟨lam 3, ?_⟩
    rintro x ⟨n, rfl⟩
    exact (hsigmaClosed n).1
  have hsigmaAbove : BddAbove (Set.range sigma) := by
    refine ⟨lam 4, ?_⟩
    rintro x ⟨n, rfl⟩
    exact (hsigmaClosed n).2
  exact ⟨N, rho, sigma, hsign, hrhoClosed, hsigmaClosed, hfactor,
    hrhoBelow, hrhoAbove, hsigmaBelow, hsigmaAbove⟩

end

end ProofProject
