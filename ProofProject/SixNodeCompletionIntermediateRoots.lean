module

public import ProofProject.SixNodeCompletionOneSidedRootConvergence

@[expose] public section


/-!
# Intermediate roots on a six-node completion tail

The recovered quadratic at the intermediate restart has two roots in the
specified gaps. The signs of the odd cubic follow from the same fixed-sheet
conditions as those of the even cubic.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The limiting odd cubic has the same six fixed-sheet signs as the limiting
even cubic.  This is an exact consequence of the positive nodal product. -/
theorem ThreeStepCompletionData.ordered_sixNode_odd_limit_fixedSheetSigns
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) :
    SixNodeFixedSheetCubicSigns
      (orderedCompletionSpectrum hlam data hcard)
      (threeStepLimitPolynomial data.cOdd) := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ :=
    data.ordered_sixNode_limit_fixedSheetSigns
      hlam hblock hnonzero hcard
  have hprod (i : Fin 6) :
      0 < threeStepLimitEval data.cEven (mu i) *
        threeStepLimitEval data.cOdd (mu i) := by
    rw [data.ordered_completion_equation hlam hcard i]
    exact data.energy_pos
  have same_neg {a b : ℝ} (ha : a < 0) (hab : 0 < a * b) : b < 0 := by
    rcases (mul_pos_iff.mp hab) with hpos | hneg
    · linarith
    · exact hneg.2
  have same_pos {a b : ℝ} (ha : 0 < a) (hab : 0 < a * b) : 0 < b := by
    rcases (mul_pos_iff.mp hab) with hpos | hneg
    · exact hpos.2
    · linarith
  have h0' : threeStepLimitEval data.cOdd (mu 0) < 0 :=
    same_neg (by simpa [mu] using h0) (hprod 0)
  have h1' : 0 < threeStepLimitEval data.cOdd (mu 1) :=
    same_pos (by simpa [mu] using h1) (hprod 1)
  have h2' : 0 < threeStepLimitEval data.cOdd (mu 2) :=
    same_pos (by simpa [mu] using h2) (hprod 2)
  have h3' : threeStepLimitEval data.cOdd (mu 3) < 0 :=
    same_neg (by simpa [mu] using h3) (hprod 3)
  have h4' : threeStepLimitEval data.cOdd (mu 4) < 0 :=
    same_neg (by simpa [mu] using h4) (hprod 4)
  have h5' : 0 < threeStepLimitEval data.cOdd (mu 5) :=
    same_pos (by simpa [mu] using h5) (hprod 5)
  simpa [SixNodeFixedSheetCubicSigns, mu] using
    And.intro h0' (And.intro h1' (And.intro h2'
      (And.intro h3' (And.intro h4' h5'))))

/-- The exact one-block image of the ordered completion retraction eventually
has the strict fixed-sheet cubic signs. -/
theorem ThreeStepCompletionData.eventually_ordered_sixNode_phaseOne_fixedSheetSigns
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 6) :
    ∀ᶠ n in atTop,
      SixNodeFixedSheetCubicSigns
        (orderedCompletionSpectrum hlam data hcard)
        (sixNodeCanonicalCubic
          (orderedCompletionSpectrum hlam data hcard)
          (threeStepWeightMap
            (orderedCompletionSpectrum hlam data hcard)
            (orderedCompletionRetraction hlam data hcard n))) := by
  let mu : Fin 6 → ℝ := orderedCompletionSpectrum hlam data hcard
  let r : ℕ → Fin 6 → ℝ := orderedCompletionRetraction hlam data hcard
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ :=
    data.ordered_sixNode_odd_limit_fixedSheetSigns
      hlam hblock hnonzero hcard
  have hc : Tendsto
      (fun n ↦ generalMonicCoefficients 3 mu
        (threeStepWeightMap mu (r n))) atTop (nhds data.cOdd) := by
    simpa only [mu, r] using
      data.ordered_retraction_map_coefficients_tendsto_odd
        hlam hblock hcard
  have mapped_neg (i : Fin 6)
      (hi : threeStepLimitEval data.cOdd (mu i) < 0) :
      ∀ᶠ n in atTop,
        threeStepWeightEval mu (threeStepWeightMap mu (r n)) (mu i) < 0 := by
    have ht := tendsto_threeStepLimitEval_of_coefficients hc (mu i)
    simpa [threeStepWeightEval] using
      ht.eventually (eventually_lt_nhds hi)
  have mapped_pos (i : Fin 6)
      (hi : 0 < threeStepLimitEval data.cOdd (mu i)) :
      ∀ᶠ n in atTop,
        0 < threeStepWeightEval mu (threeStepWeightMap mu (r n)) (mu i) := by
    have ht := tendsto_threeStepLimitEval_of_coefficients hc (mu i)
    simpa [threeStepWeightEval] using
      ht.eventually (eventually_gt_nhds hi)
  have h0' : threeStepLimitEval data.cOdd (mu 0) < 0 := by
    simpa [mu] using h0
  have h1' : 0 < threeStepLimitEval data.cOdd (mu 1) := by
    simpa [mu] using h1
  have h2' : 0 < threeStepLimitEval data.cOdd (mu 2) := by
    simpa [mu] using h2
  have h3' : threeStepLimitEval data.cOdd (mu 3) < 0 := by
    simpa [mu] using h3
  have h4' : threeStepLimitEval data.cOdd (mu 4) < 0 := by
    simpa [mu] using h4
  have h5' : 0 < threeStepLimitEval data.cOdd (mu 5) := by
    simpa [mu] using h5
  filter_upwards [mapped_neg 0 h0', mapped_pos 1 h1',
    mapped_pos 2 h2', mapped_neg 3 h3', mapped_neg 4 h4',
    mapped_pos 5 h5'] with n hn0 hn1 hn2 hn3 hn4 hn5
  simpa [SixNodeFixedSheetCubicSigns, sixNodeCanonicalCubic_eval,
    mu, r] using
    And.intro hn0 (And.intro hn1 (And.intro hn2
      (And.intro hn3 (And.intro hn4 hn5))))

namespace SixNodePseudoOrbitFactorSequenceData

/-- Strict phase-one signs select the two intermediate roots required by the
exact signed root-increment identities. -/
theorem exists_intermediateRootData_of_phaseOne_fixedSheetSigns
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hsigns : ∀ n,
      SixNodeFixedSheetCubicSigns lam (data.block n).phase1.cubic) :
    Nonempty (IntermediateRootData data) := by
  have henergy (n : ℕ) : 0 < (data.block n).phase1.energy := by
    rw [(data.block n).phase1_canonical.energy_eq]
    exact sixNode_threeStepWeightEnergy_pos_of_positive hord.injective
      ((data.block n).weight_positive (1 : Fin 4))
  have hweight (n : ℕ) : ∀ i : Fin 6,
      0 < (data.block n).phase1.weight i := by
    intro i
    rw [(data.block n).phase1_canonical.weight_eq]
    exact (data.block n).weight_positive (1 : Fin 4) i
  have hrect (n : ℕ) :
      ∃ r ∈ Ioo (lam 1) (lam 2),
        ∃ s ∈ Ioo (lam 3) (lam 4),
          (data.block n).phase1.secondKind =
            (X - C r) * (X - C s) :=
    (data.block n).phase1.exists_secondKind_rootRectangle
      hord (hweight n) (henergy n) (hsigns n)
  choose r hr s hs hfactor using hrect
  refine ⟨{
    rhoIntermediate := r
    sigmaIntermediate := s
    root1 := fun n ↦ ?_ }⟩
  exact isSixNodeInteriorRootPair_of_factorization
    hord (hr n) (hs n) (hfactor n)

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
