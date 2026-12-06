module

public import ProofProject.SpectralDisplacedActualEquilibrium

@[expose] public section


namespace ProofProject

noncomputable section

open Filter Polynomial

/-!
# Local identification of the complete displaced successor core

The recentered equality-sheet germ uses the source-prescribed core labels.
Local branch uniqueness identifies those labels with the normalized
continued core roots and the new right root at the fixed positive scale.
-/

theorem SpectralDisplacedAnalyticFullRootGerm.coreRoot_eventuallyEq_literalFull
    {r : ℕ} {source : SpectralElevatableHopfConfiguration r}
    {point : SpectralPositiveHopfElevationPoint source}
    (germ : SpectralDisplacedAnalyticFullRootGerm source point) :
    germ.coreRoot =ᶠ[nhds point.parameter]
      fun q ↦ spectralParametricLiteralFullCoreRoot source q
        point.epsilon := by
  have hcoord : ∀ᶠ q in nhds point.parameter, ∀ i,
      germ.coreRoot q i =
        spectralParametricLiteralFullCoreRoot source q point.epsilon i := by
    rw [Filter.eventually_all]
    intro i
    induction i using Fin.lastCases with
    | cast i =>
        let split : ((r + 1) + 2) + ((r + 1) - 2) = 2 * (r + 1) := by
          have hr := source.restart_ge_four
          omega
        let oldSplit : (r + 2) + (r - 2) = 2 * r := by
          have hr := source.restart_ge_four
          omega
        let j : Fin (2 * (r + 1)) :=
          Fin.cast split (Fin.castAdd ((r + 1) - 2) i.castSucc)
        let oldj : Fin (2 * r) :=
          Fin.cast oldSplit (Fin.castAdd (r - 2) i)
        have hlabel : point.successorEqualityRoot j =
            spectralParametricEqualityRoot source
              (point.parameter, point.epsilon) oldj := by
          simp [j, oldj, split, oldSplit,
            SpectralPositiveHopfElevationPoint.successorEqualityRoot,
            SpectralPositiveHopfElevationPoint.elevatedCoreRoot,
            spectralParametricCoreRoot]
        have h := germ.toSpectralDisplacedAnalyticRootGerm
          |>.root_eventuallyEq_oldParametric j oldj hlabel
        filter_upwards [h] with q hq
        simpa [SpectralDisplacedAnalyticRootGerm.coreRoot,
          spectralParametricLiteralFullCoreRoot, adaptedSnocRoot,
          spectralParametricCoreRoot, j, oldj, split, oldSplit] using hq
    | last =>
        let split : ((r + 1) + 2) + ((r + 1) - 2) = 2 * (r + 1) := by
          have hr := source.restart_ge_four
          omega
        let j : Fin (2 * (r + 1)) :=
          Fin.cast split (Fin.castAdd ((r + 1) - 2) (Fin.last (r + 2)))
        have hlabel : spectralParametricRightNewRoot source
              (point.parameter, point.epsilon) =
            point.successorEqualityRoot j := by
          simp [j, split,
            SpectralPositiveHopfElevationPoint.successorEqualityRoot,
            SpectralPositiveHopfElevationPoint.elevatedCoreRoot]
        have h := germ.toSpectralDisplacedAnalyticRootGerm
          |>.root_eventuallyEq_rightNewRoot j hlabel
        filter_upwards [h] with q hq
        simpa [SpectralDisplacedAnalyticRootGerm.coreRoot,
          spectralParametricLiteralFullCoreRoot, adaptedSnocRoot,
          j, split] using hq
  filter_upwards [hcoord] with q hq
  funext i
  exact hq i

end

end ProofProject
