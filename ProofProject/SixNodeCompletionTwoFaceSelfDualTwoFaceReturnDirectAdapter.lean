module

public import ProofProject.SixNodeCompletionSelfDualFixedForward
public import ProofProject.SixNodeCubicGcdMorseRoots
public import ProofProject.SixNodeNonnegativeFixedCycleSigns
public import ProofProject.SixNodeTwoFaceCubicGcdIdealMembershipSquareColonAssembly
public import ProofProject.SixNodeTwoFaceCubicGcdHorizontalFaceMembershipBoundary

@[expose] public section


/-!
# Two-face return at a self-dual six-node configuration
-/

namespace ProofProject

noncomputable section

open Polynomial
open scoped BigOperators

set_option maxHeartbeats 9000000

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- The singular four-line face-division law, together with the already
verified actual coefficient-square and colon constructions, supplies the
completion self-dual two-face core. The order required by the
raw signed endpoint theorem is taken directly from `input.order`. -/
theorem
    sixNodeCompletionTwoFaceSelfDualTwoFaceReturnCoreProvider_of_fourLineReducedFaceDivision
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hdivision : AnalyticFourLineHorizontalReducedFaceDivisionLaw) :
    SixNodeCompletionTwoFaceSelfDualTwoFaceReturnCoreProvider
      hlam completion hcard := by
  intro base _hw cluster input hlimitSelf
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hbaseNonnegative : ∀ i, 0 ≤ base i := by
    intro i
    by_cases hig : i = input.gamma
    · subst i
      rw [input.base_gamma]
    · by_cases hib : i = input.beta
      · subst i
        rw [input.base_beta]
      · exact (input.base_retained i hig hib).le
  have henergyPos : 0 < threeStepWeightEnergy mu base := by
    rw [cluster.energy_eq]
    exact completion.energy_pos
  have hcubicSelf :
      sixNodeCanonicalCubic mu (threeStepWeightMap mu base) =
        sixNodeCanonicalCubic mu base := by
    rw [cluster.cubic_eq, cluster.next_cubic_eq]
    exact hlimitSelf.symm
  obtain ⟨phase, hphase⟩ :=
    exists_sixNodeCanonicalFactorPhase_of_regular
      hord.injective cluster.det_ne henergyPos.ne'
  have hPsign : SixNodeFixedSheetCubicSigns mu
      (sixNodeCanonicalCubic mu base) := by
    have hs := phase.cubicSigns_of_nonnegative_fixedSheet
      hord (by simpa only [hphase.weight_eq] using hbaseNonnegative)
        (by simpa only [hphase.energy_eq] using henergyPos) henergyPos
          (by simpa only [hphase.cubic_eq] using cluster.fixedSheet)
    simpa only [hphase.cubic_eq] using hs
  obtain ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, split, hPzero⟩ :=
    exists_sixNodeCubicGcdSplitRootData_of_selfDualFixedSheet
      hord henergyPos cluster.fixedSheet hcubicSelf hPsign
  have hr₀r₁lt : r₀ < r₁ :=
    hr₀.2.trans (hord.2.1.trans hr₁.1)
  have hr₁r₂lt : r₁ < r₂ :=
    hr₁.2.trans (hord.2.2.2.1.trans hr₂.1)
  have hr₀r₁ : r₀ ≠ r₁ := ne_of_lt hr₀r₁lt
  have hr₁r₂ : r₁ ≠ r₂ := ne_of_lt hr₁r₂lt
  have hr₀r₂ : r₀ ≠ r₂ := ne_of_lt (hr₀r₁lt.trans hr₁r₂lt)
  obtain ⟨hlowerFace, hupperFace⟩ :=
    split.analyticPairIdealMembershipAt_rawReturnedNormals_of_fourLineReducedFaceDivision
      hdivision hord input.gamma_ne_beta input.gamma_ne_pivot
        input.beta_ne_pivot input.base_gamma input.base_beta
          input.base_retained cluster.weight_sum cluster.det_ne
            henergyPos.ne' cluster.next_det_ne cluster.next_energy_pos.ne'
              cluster.fixedSheet hcubicSelf hr₀r₁ hr₀r₂ hr₁r₂ hPzero
                input.order
  exact
    split.nonempty_sixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData_of_faces_actual
      hord input.gamma_ne_beta input.gamma_ne_pivot input.beta_ne_pivot
        input.base_gamma input.base_beta input.base_retained
          cluster.weight_sum cluster.det_ne henergyPos.ne'
            cluster.next_det_ne cluster.next_energy_pos.ne' cluster.fixedSheet
              hcubicSelf hr₀r₁ hr₀r₂ hr₁r₂ hPzero input.order hlowerFace
                hupperFace

end

end ProofProject
