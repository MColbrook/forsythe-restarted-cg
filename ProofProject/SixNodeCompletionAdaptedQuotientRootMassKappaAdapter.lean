module

public import ProofProject.SixNodeCompletionAdaptedQuotientCrossGeometricIncrements
public import ProofProject.SixNodeCompletionAdaptedQuotientSignedSquareIncrements
public import ProofProject.SixNodeCompletionAdaptedQuotientSelectedDynamicLocal

@[expose] public section


/-!
# Root--mass sampling for the selected coefficient

After restricting the coefficient to the fixed component, its
remaining arguments can be taken to be tangential root coordinates and the
omitted squared amplitude. This file performs the sequence-level part of
that reduction. A uniformly Lipschitz representative in
`((rho, sigma), v)` has the exact increment because both labelled
roots and the omitted mass have already been controlled at that scale.

No convergence of the uncontrolled labelled root is used here. This is
important in the exceptional branch, where the adapted cocycle is precisely
what will prove that convergence.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 2000000

namespace SixNodeUpperExceptionalFaceCoefficientIntrinsicData

/-- A Lipschitz fixed-component representative in the two labelled roots
and the omitted upper mass gives the selected upper datum. -/
theorem toSelectedDynamicKappaData_of_rootPairOmittedMassLipschitz
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (source : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (sampler : SixNodeCompletionBoundedNormalFormTailSampler
      hlam completion hcard hord)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    {kappa : ((ℝ × ℝ) × ℝ) → ℝ} {K : NNReal}
    (hkappa : LipschitzWith K kappa)
    (hrepresentation : ∀ᶠ n in atTop,
      sixNodeExceptionalAdaptedQuotientKappa source.f₂
          (sixNodeUpperExceptionalDynamicEnergySlope
            hlam completion hcard factorData) n =
        kappa ((rho n, sigma n),
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n)) :
    Nonempty (SixNodeUpperExceptionalAdaptedQuotientSelectedDynamicKappaData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
        source) := by
  obtain ⟨Crho, _CsigmaLower, hCrho, _hCsigmaLower,
      hrho, _hsigmaLower⟩ :=
    sampler.exists_eventually_crossRootIncrements_le_AdaptedQuotientParameterScales
      hlam hblock completion hcard hord factorData
  obtain ⟨_CrhoLower, Csigma, _hCrhoLower, hCsigma,
      _hrhoLower, hsigmaStep⟩ :=
    sampler.exists_eventually_rootIncrements_le_AdaptedQuotientParameterScales
      hlam hblock completion hcard hord factorData
  obtain ⟨Cv, hCv, hv⟩ :=
    factorData.exists_eventually_upperExceptionalOmittedMassIncrement_le_AdaptedQuotientParameterScale
      hlam hblock hnonzero completion hcard hsigma
  let Ccoords := Crho + Csigma + Cv
  let D := (K : ℝ) * Ccoords
  have hCcoords : 0 ≤ Ccoords := by
    dsimp only [Ccoords]
    positivity
  have hD : 0 ≤ D := mul_nonneg K.coe_nonneg hCcoords
  have hrepresentation_succ : ∀ᶠ n in atTop,
      sixNodeExceptionalAdaptedQuotientKappa source.f₂
          (sixNodeUpperExceptionalDynamicEnergySlope
            hlam completion hcard factorData) (n + 1) =
        kappa ((rho (n + 1), sigma (n + 1)),
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N (n + 1)) := by
    have hshift := (tendsto_add_atTop_nat 1).eventually hrepresentation
    simpa [Nat.add_comm] using hshift
  refine ⟨{
    kappaIncrementCoeff := D
    kappaIncrementCoeff_nonnegative := hD
    kappa_increment := ?_ }⟩
  filter_upwards [hrepresentation, hrepresentation_succ, hrho,
      hsigmaStep, hv] with n hn hn_succ hr hs hvn
  rw [hn, hn_succ]
  let S := sixNodeUpperExceptionalAdaptedQuotientParameterScale
    hlam completion hcard N factorData n
  have hS : 0 ≤ S :=
    factorData.upperExceptionalAdaptedQuotientParameterScale_nonnegative
      hlam completion hcard n
  have hcoord :
      ‖((rho (n + 1), sigma (n + 1)),
            sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N (n + 1)) -
          ((rho n, sigma n),
            sixNodeUpperExceptionalOmittedMass
              hlam completion hcard N n)‖ ≤ Ccoords * S := by
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.norm_def,
      Real.norm_eq_abs]
    apply max_le
    · apply max_le
      · exact hr.trans (by
          have : Crho * S ≤ Ccoords * S := by
            apply mul_le_mul_of_nonneg_right _ hS
            dsimp only [Ccoords]
            linarith
          exact this)
      · exact hs.trans (by
          apply mul_le_mul_of_nonneg_right _ hS
          dsimp only [Ccoords]
          linarith)
    · exact hvn.trans (by
        apply mul_le_mul_of_nonneg_right _ hS
        dsimp only [Ccoords]
        linarith)
  have hLip := hkappa.dist_le_mul
      ((rho (n + 1), sigma (n + 1)),
        sixNodeUpperExceptionalOmittedMass
          hlam completion hcard N (n + 1))
      ((rho n, sigma n),
        sixNodeUpperExceptionalOmittedMass
          hlam completion hcard N n)
  rw [Real.dist_eq] at hLip
  calc
    |kappa ((rho (n + 1), sigma (n + 1)),
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N (n + 1)) -
        kappa ((rho n, sigma n),
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n)|
        ≤ (K : ℝ) * ‖((rho (n + 1), sigma (n + 1)),
              sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N (n + 1)) -
            ((rho n, sigma n),
              sixNodeUpperExceptionalOmittedMass
                hlam completion hcard N n)‖ := by
          simpa only [dist_eq_norm] using hLip
    _ ≤ (K : ℝ) * (Ccoords * S) :=
      mul_le_mul_of_nonneg_left hcoord K.coe_nonneg
    _ = D * S := by dsimp only [D]; ring

/-- It is enough for the root--mass representative to be Lipschitz on a set
containing the sampled states.  The real-valued Lipschitz extension theorem
reduces this directly to the global adapter above. -/
theorem toSelectedDynamicKappaData_of_rootPairOmittedMassLipschitzOn
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (source : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (sampler : SixNodeCompletionBoundedNormalFormTailSampler
      hlam completion hcard hord)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    {kappa : ((ℝ × ℝ) × ℝ) → ℝ}
    {s : Set ((ℝ × ℝ) × ℝ)} {K : NNReal}
    (hkappa : LipschitzOnWith K kappa s)
    (hstate : ∀ n,
      ((rho n, sigma n),
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n) ∈ s)
    (hrepresentation : ∀ᶠ n in atTop,
      sixNodeExceptionalAdaptedQuotientKappa source.f₂
          (sixNodeUpperExceptionalDynamicEnergySlope
            hlam completion hcard factorData) n =
        kappa ((rho n, sigma n),
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n)) :
    Nonempty (SixNodeUpperExceptionalAdaptedQuotientSelectedDynamicKappaData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
        source) := by
  obtain ⟨g, hg, heq⟩ := hkappa.extend_real
  apply source.toSelectedDynamicKappaData_of_rootPairOmittedMassLipschitz
    hblock hnonzero hord sampler hsigma hg
  filter_upwards [hrepresentation] with n hn
  rw [hn]
  exact heq (hstate n)

/-- A `C¹` representative on a compact convex root--mass region has the
uniform Lipschitz constant required by the sequence adapter. -/
theorem toSelectedDynamicKappaData_of_rootPairOmittedMassContDiffOn
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (source : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (sampler : SixNodeCompletionBoundedNormalFormTailSampler
      hlam completion hcard hord)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    {kappa : ((ℝ × ℝ) × ℝ) → ℝ}
    {s : Set ((ℝ × ℝ) × ℝ)}
    (hkappa : ContDiffOn ℝ 1 kappa s)
    (hsConvex : Convex ℝ s) (hsCompact : IsCompact s)
    (hstate : ∀ n,
      ((rho n, sigma n),
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n) ∈ s)
    (hrepresentation : ∀ᶠ n in atTop,
      sixNodeExceptionalAdaptedQuotientKappa source.f₂
          (sixNodeUpperExceptionalDynamicEnergySlope
            hlam completion hcard factorData) n =
        kappa ((rho n, sigma n),
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n)) :
    Nonempty (SixNodeUpperExceptionalAdaptedQuotientSelectedDynamicKappaData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
        source) := by
  obtain ⟨K, hK⟩ :=
    hkappa.exists_lipschitzOnWith (by decide) hsConvex hsCompact
  exact source.toSelectedDynamicKappaData_of_rootPairOmittedMassLipschitzOn
    hblock hnonzero hord sampler hsigma hK hstate hrepresentation

/-- The uniform compact-root--mass adapter only needs eventual membership
of the sampled state.  This keeps the uncontrolled labelled root while
discarding an irrelevant finite prefix. -/
theorem toSelectedDynamicKappaData_of_rootPairOmittedMassContDiffOn_eventually
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (source : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (sampler : SixNodeCompletionBoundedNormalFormTailSampler
      hlam completion hcard hord)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    {kappa : ((ℝ × ℝ) × ℝ) → ℝ}
    {s : Set ((ℝ × ℝ) × ℝ)}
    (hkappa : ContDiffOn ℝ 1 kappa s)
    (hsConvex : Convex ℝ s) (hsCompact : IsCompact s)
    (hstate : ∀ᶠ n in atTop,
      ((rho n, sigma n),
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n) ∈ s)
    (hrepresentation : ∀ᶠ n in atTop,
      sixNodeExceptionalAdaptedQuotientKappa source.f₂
          (sixNodeUpperExceptionalDynamicEnergySlope
            hlam completion hcard factorData) n =
        kappa ((rho n, sigma n),
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n)) :
    Nonempty (SixNodeUpperExceptionalAdaptedQuotientSelectedDynamicKappaData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
        source) := by
  obtain ⟨K, hK⟩ :=
    hkappa.exists_lipschitzOnWith (by decide) hsConvex hsCompact
  obtain ⟨g, hg, heq⟩ := hK.extend_real
  apply source.toSelectedDynamicKappaData_of_rootPairOmittedMassLipschitz
    hblock hnonzero hord sampler hsigma hg
  filter_upwards [hrepresentation, hstate] with n hn hns
  rw [hn]
  exact heq hns

/-- A local `C¹` root--mass representative is enough when the sampled
states converge to its base point.  This is the form used by the analytic
fixed-slice construction: the irrelevant finite prefix is discarded by the
eventual selected-kappa estimate. -/
theorem toSelectedDynamicKappaData_of_rootPairOmittedMassContDiffAt
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (source : SixNodeUpperExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (sampler : SixNodeCompletionBoundedNormalFormTailSampler
      hlam completion hcard hord)
    (hsigma : Tendsto sigma atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 4)))
    {kappa : ((ℝ × ℝ) × ℝ) → ℝ} {x₀ : ((ℝ × ℝ) × ℝ)}
    (hkappa : ContDiffAt ℝ 1 kappa x₀)
    (hstate : Tendsto (fun n ↦
      ((rho n, sigma n),
        sixNodeUpperExceptionalOmittedMass
          hlam completion hcard N n)) atTop (nhds x₀))
    (hrepresentation : ∀ᶠ n in atTop,
      sixNodeExceptionalAdaptedQuotientKappa source.f₂
          (sixNodeUpperExceptionalDynamicEnergySlope
            hlam completion hcard factorData) n =
        kappa ((rho n, sigma n),
          sixNodeUpperExceptionalOmittedMass
            hlam completion hcard N n)) :
    Nonempty (SixNodeUpperExceptionalAdaptedQuotientSelectedDynamicKappaData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
        source) := by
  obtain ⟨K, s, hs, hkappaLip⟩ := hkappa.exists_lipschitzOnWith
  obtain ⟨g, hg, heq⟩ := hkappaLip.extend_real
  apply source.toSelectedDynamicKappaData_of_rootPairOmittedMassLipschitz
    hblock hnonzero hord sampler hsigma hg
  filter_upwards [hrepresentation, hstate.eventually hs] with n hn hns
  rw [hn]
  exact heq hns

end SixNodeUpperExceptionalFaceCoefficientIntrinsicData

namespace SixNodeLowerExceptionalFaceCoefficientIntrinsicData

/-- Reflected root--mass Lipschitz adapter for the lower exceptional face. -/
theorem toSelectedDynamicKappaData_of_rootPairOmittedMassLipschitz
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (source : SixNodeLowerExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (sampler : SixNodeCompletionBoundedNormalFormTailSampler
      hlam completion hcard hord)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    {kappa : ((ℝ × ℝ) × ℝ) → ℝ} {K : NNReal}
    (hkappa : LipschitzWith K kappa)
    (hrepresentation : ∀ᶠ n in atTop,
      sixNodeExceptionalAdaptedQuotientKappa source.f₂
          (sixNodeLowerExceptionalDynamicEnergySlope
            hlam completion hcard factorData) n =
        kappa ((rho n, sigma n),
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n)) :
    Nonempty (SixNodeLowerExceptionalAdaptedQuotientSelectedDynamicKappaData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
        source) := by
  obtain ⟨Crho, _CsigmaUpper, hCrho, _hCsigmaUpper,
      hrhoStep, _hsigmaUpper⟩ :=
    sampler.exists_eventually_rootIncrements_le_AdaptedQuotientParameterScales
      hlam hblock completion hcard hord factorData
  obtain ⟨_CrhoUpper, Csigma, _hCrhoUpper, hCsigma,
      _hrhoUpper, hsigmaStep⟩ :=
    sampler.exists_eventually_crossRootIncrements_le_AdaptedQuotientParameterScales
      hlam hblock completion hcard hord factorData
  obtain ⟨Cv, hCv, hv⟩ :=
    factorData.exists_eventually_lowerExceptionalOmittedMassIncrement_le_AdaptedQuotientParameterScale
      hlam hblock hnonzero completion hcard hrho
  let Ccoords := Crho + Csigma + Cv
  let D := (K : ℝ) * Ccoords
  have hCcoords : 0 ≤ Ccoords := by
    dsimp only [Ccoords]
    positivity
  have hD : 0 ≤ D := mul_nonneg K.coe_nonneg hCcoords
  have hrepresentation_succ : ∀ᶠ n in atTop,
      sixNodeExceptionalAdaptedQuotientKappa source.f₂
          (sixNodeLowerExceptionalDynamicEnergySlope
            hlam completion hcard factorData) (n + 1) =
        kappa ((rho (n + 1), sigma (n + 1)),
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N (n + 1)) := by
    have hshift := (tendsto_add_atTop_nat 1).eventually hrepresentation
    simpa [Nat.add_comm] using hshift
  refine ⟨{
    kappaIncrementCoeff := D
    kappaIncrementCoeff_nonnegative := hD
    kappa_increment := ?_ }⟩
  filter_upwards [hrepresentation, hrepresentation_succ, hrhoStep,
      hsigmaStep, hv] with n hn hn_succ hr hs hvn
  rw [hn, hn_succ]
  let S := sixNodeLowerExceptionalAdaptedQuotientParameterScale
    hlam completion hcard N factorData n
  have hS : 0 ≤ S :=
    factorData.lowerExceptionalAdaptedQuotientParameterScale_nonnegative
      hlam completion hcard n
  have hcoord :
      ‖((rho (n + 1), sigma (n + 1)),
            sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N (n + 1)) -
          ((rho n, sigma n),
            sixNodeLowerExceptionalOmittedMass
              hlam completion hcard N n)‖ ≤ Ccoords * S := by
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.norm_def,
      Real.norm_eq_abs]
    apply max_le
    · apply max_le
      · exact hr.trans (by
          apply mul_le_mul_of_nonneg_right _ hS
          dsimp only [Ccoords]
          linarith)
      · exact hs.trans (by
          apply mul_le_mul_of_nonneg_right _ hS
          dsimp only [Ccoords]
          linarith)
    · exact hvn.trans (by
        apply mul_le_mul_of_nonneg_right _ hS
        dsimp only [Ccoords]
        linarith)
  have hLip := hkappa.dist_le_mul
      ((rho (n + 1), sigma (n + 1)),
        sixNodeLowerExceptionalOmittedMass
          hlam completion hcard N (n + 1))
      ((rho n, sigma n),
        sixNodeLowerExceptionalOmittedMass
          hlam completion hcard N n)
  rw [Real.dist_eq] at hLip
  calc
    |kappa ((rho (n + 1), sigma (n + 1)),
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N (n + 1)) -
        kappa ((rho n, sigma n),
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n)|
        ≤ (K : ℝ) * ‖((rho (n + 1), sigma (n + 1)),
              sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N (n + 1)) -
            ((rho n, sigma n),
              sixNodeLowerExceptionalOmittedMass
                hlam completion hcard N n)‖ := by
          simpa only [dist_eq_norm] using hLip
    _ ≤ (K : ℝ) * (Ccoords * S) :=
      mul_le_mul_of_nonneg_left hcoord K.coe_nonneg
    _ = D * S := by dsimp only [D]; ring

/-- Reflected Lipschitz-on-set adapter. -/
theorem toSelectedDynamicKappaData_of_rootPairOmittedMassLipschitzOn
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (source : SixNodeLowerExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (sampler : SixNodeCompletionBoundedNormalFormTailSampler
      hlam completion hcard hord)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    {kappa : ((ℝ × ℝ) × ℝ) → ℝ}
    {s : Set ((ℝ × ℝ) × ℝ)} {K : NNReal}
    (hkappa : LipschitzOnWith K kappa s)
    (hstate : ∀ n,
      ((rho n, sigma n),
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n) ∈ s)
    (hrepresentation : ∀ᶠ n in atTop,
      sixNodeExceptionalAdaptedQuotientKappa source.f₂
          (sixNodeLowerExceptionalDynamicEnergySlope
            hlam completion hcard factorData) n =
        kappa ((rho n, sigma n),
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n)) :
    Nonempty (SixNodeLowerExceptionalAdaptedQuotientSelectedDynamicKappaData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
        source) := by
  obtain ⟨g, hg, heq⟩ := hkappa.extend_real
  apply source.toSelectedDynamicKappaData_of_rootPairOmittedMassLipschitz
    hblock hnonzero hord sampler hrho hg
  filter_upwards [hrepresentation] with n hn
  rw [hn]
  exact heq (hstate n)

/-- Reflected compact `C¹` root--mass adapter. -/
theorem toSelectedDynamicKappaData_of_rootPairOmittedMassContDiffOn
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (source : SixNodeLowerExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (sampler : SixNodeCompletionBoundedNormalFormTailSampler
      hlam completion hcard hord)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    {kappa : ((ℝ × ℝ) × ℝ) → ℝ}
    {s : Set ((ℝ × ℝ) × ℝ)}
    (hkappa : ContDiffOn ℝ 1 kappa s)
    (hsConvex : Convex ℝ s) (hsCompact : IsCompact s)
    (hstate : ∀ n,
      ((rho n, sigma n),
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n) ∈ s)
    (hrepresentation : ∀ᶠ n in atTop,
      sixNodeExceptionalAdaptedQuotientKappa source.f₂
          (sixNodeLowerExceptionalDynamicEnergySlope
            hlam completion hcard factorData) n =
        kappa ((rho n, sigma n),
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n)) :
    Nonempty (SixNodeLowerExceptionalAdaptedQuotientSelectedDynamicKappaData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
        source) := by
  obtain ⟨K, hK⟩ :=
    hkappa.exists_lipschitzOnWith (by decide) hsConvex hsCompact
  exact source.toSelectedDynamicKappaData_of_rootPairOmittedMassLipschitzOn
    hblock hnonzero hord sampler hrho hK hstate hrepresentation

/-- Reflected uniform compact adapter with eventual sampled-state
membership. -/
theorem toSelectedDynamicKappaData_of_rootPairOmittedMassContDiffOn_eventually
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (source : SixNodeLowerExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (sampler : SixNodeCompletionBoundedNormalFormTailSampler
      hlam completion hcard hord)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    {kappa : ((ℝ × ℝ) × ℝ) → ℝ}
    {s : Set ((ℝ × ℝ) × ℝ)}
    (hkappa : ContDiffOn ℝ 1 kappa s)
    (hsConvex : Convex ℝ s) (hsCompact : IsCompact s)
    (hstate : ∀ᶠ n in atTop,
      ((rho n, sigma n),
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n) ∈ s)
    (hrepresentation : ∀ᶠ n in atTop,
      sixNodeExceptionalAdaptedQuotientKappa source.f₂
          (sixNodeLowerExceptionalDynamicEnergySlope
            hlam completion hcard factorData) n =
        kappa ((rho n, sigma n),
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n)) :
    Nonempty (SixNodeLowerExceptionalAdaptedQuotientSelectedDynamicKappaData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
        source) := by
  obtain ⟨K, hK⟩ :=
    hkappa.exists_lipschitzOnWith (by decide) hsConvex hsCompact
  obtain ⟨g, hg, heq⟩ := hK.extend_real
  apply source.toSelectedDynamicKappaData_of_rootPairOmittedMassLipschitz
    hblock hnonzero hord sampler hrho hg
  filter_upwards [hrepresentation, hstate] with n hn hns
  rw [hn]
  exact heq hns

/-- Reflected local `C¹ root--mass adapter along a convergent sampled
state. -/
theorem toSelectedDynamicKappaData_of_rootPairOmittedMassContDiffAt
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} {hlam : Function.Injective lam}
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    {completion : ThreeStepCompletionData lam y}
    {hcard : completion.completion.card = 6}
    {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    {factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn}
    (source : SixNodeLowerExceptionalFaceCoefficientIntrinsicData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData)
    (hord : SixNodeStrictOrder
      (orderedCompletionSpectrum hlam completion hcard))
    (sampler : SixNodeCompletionBoundedNormalFormTailSampler
      hlam completion hcard hord)
    (hrho : Tendsto rho atTop
      (nhds (orderedCompletionSpectrum hlam completion hcard 1)))
    {kappa : ((ℝ × ℝ) × ℝ) → ℝ} {x₀ : ((ℝ × ℝ) × ℝ)}
    (hkappa : ContDiffAt ℝ 1 kappa x₀)
    (hstate : Tendsto (fun n ↦
      ((rho n, sigma n),
        sixNodeLowerExceptionalOmittedMass
          hlam completion hcard N n)) atTop (nhds x₀))
    (hrepresentation : ∀ᶠ n in atTop,
      sixNodeExceptionalAdaptedQuotientKappa source.f₂
          (sixNodeLowerExceptionalDynamicEnergySlope
            hlam completion hcard factorData) n =
        kappa ((rho n, sigma n),
          sixNodeLowerExceptionalOmittedMass
            hlam completion hcard N n)) :
    Nonempty (SixNodeLowerExceptionalAdaptedQuotientSelectedDynamicKappaData
      hlam completion hcard N rho sigma rhoReturn sigmaReturn factorData
        source) := by
  obtain ⟨K, s, hs, hkappaLip⟩ := hkappa.exists_lipschitzOnWith
  obtain ⟨g, hg, heq⟩ := hkappaLip.extend_real
  apply source.toSelectedDynamicKappaData_of_rootPairOmittedMassLipschitz
    hblock hnonzero hord sampler hrho hg
  filter_upwards [hrepresentation, hstate.eventually hs] with n hn hns
  rw [hn]
  exact heq hns

end SixNodeLowerExceptionalFaceCoefficientIntrinsicData

end

end ProofProject
