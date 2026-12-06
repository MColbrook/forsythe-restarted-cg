module

public import ProofProject.SixNodeCompletionClusterRecovery
public import ProofProject.SixNodeNeutralCocycleLobes

@[expose] public section


/-!
# Root-labelled six-node neutral cluster alternatives

This is the root-rectangle form of the six-node estimates. The direct cocycle
first supplies a zero face; boundary-safe quadratic recovery then identifies
that face with one of the four root endpoints.
-/

namespace ProofProject

noncomputable section

open Filter Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Ordered-root version of the three neutral lobe alternatives in the six-node estimates, with zero-based node numbering. -/
theorem ThreeStepCompletionData.exists_ordered_sixNode_neutral_cluster_root_lobe_alternatives
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6)
    {external : ι}
    (hneutral : ThreeStepCompletionNeutralIndex data external)
    {w : Fin 6 → ℝ}
    (hw : MapClusterPt w atTop
      (orderedCompletionRetraction hlam data hcard)) :
    ∃ rho ∈ Icc
        (orderedCompletionSpectrum hlam data hcard 1)
        (orderedCompletionSpectrum hlam data hcard 2),
      ∃ sigma ∈ Icc
        (orderedCompletionSpectrum hlam data hcard 3)
        (orderedCompletionSpectrum hlam data hcard 4),
        (lam external ∈ Ioo
            (orderedCompletionSpectrum hlam data hcard 0)
            (orderedCompletionSpectrum hlam data hcard 1) ∧
          (rho = orderedCompletionSpectrum hlam data hcard 2 ∨
            sigma = orderedCompletionSpectrum hlam data hcard 4)) ∨
        (lam external ∈ Ioo
            (orderedCompletionSpectrum hlam data hcard 2)
            (orderedCompletionSpectrum hlam data hcard 3) ∧
          (rho = orderedCompletionSpectrum hlam data hcard 1 ∨
            sigma = orderedCompletionSpectrum hlam data hcard 4)) ∨
        (lam external ∈ Ioo
            (orderedCompletionSpectrum hlam data hcard 4)
            (orderedCompletionSpectrum hlam data hcard 5) ∧
          (rho = orderedCompletionSpectrum hlam data hcard 1 ∨
            sigma = orderedCompletionSpectrum hlam data hcard 3)) := by
  obtain ⟨rho, hrho, sigma, hsigma, _h0, h1, h2, h3, h4, _h5⟩ :=
    data.exists_ordered_sixNode_cluster_rootPair_endpoint_iff
      hlam hblock hnonzero hcard hw
  have hlobes := sixNode_neutral_cluster_lobe_alternatives
    hlam hblock hnonzero data hcard hneutral hw
  refine ⟨rho, hrho, sigma, hsigma, ?_⟩
  rcases hlobes with hleft | hmiddle | hright
  · rcases hleft.2 with hw2 | hw4
    · exact Or.inl ⟨hleft.1, Or.inl (h2.mp hw2)⟩
    · exact Or.inl ⟨hleft.1, Or.inr (h4.mp hw4)⟩
  · rcases hmiddle.2 with hw1 | hw4
    · exact Or.inr (Or.inl ⟨hmiddle.1, Or.inl (h1.mp hw1)⟩)
    · exact Or.inr (Or.inl ⟨hmiddle.1, Or.inr (h4.mp hw4)⟩)
  · rcases hright.2 with hw1 | hw3
    · exact Or.inr (Or.inr ⟨hright.1, Or.inl (h1.mp hw1)⟩)
    · exact Or.inr (Or.inr ⟨hright.1, Or.inr (h3.mp hw3)⟩)

end

end ProofProject
