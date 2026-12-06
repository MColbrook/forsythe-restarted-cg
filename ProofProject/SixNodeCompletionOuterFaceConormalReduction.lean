module

public import ProofProject.SixNodeCompletionNonexceptionalConormal
public import ProofProject.SixNodeNeutralCocycleRootLobes

@[expose] public section


/-!
# Reduction of completion conormal laws to the two outer root faces

The positive six-node chart and the opposite-face five-node transfer cover
every cluster point at which the moving root is interior. If the moving
root reaches its inner endpoint, the direct neutral cocycle forces the other
root onto a spectral face, so the same opposite-face transfer applies.

Consequently the lower completion law has only the same-root face
`rho = mu 1` left, and the upper law has only `sigma = mu 4` left. These are
exactly the two boundary reductions; no new chart interface is hidden
in the statements below.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 5000000

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

namespace SixNodePseudoOrbitFactorSequenceData

variable {lam : ι → ℝ} {y : ℕ → ι → ℝ}
  {hlam : Function.Injective lam}
  {completion : ThreeStepCompletionData lam y}
  {hcard : completion.completion.card = 6}
  {N : ℕ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
  {factorData : SixNodePseudoOrbitFactorSequenceData
    (orderedCompletionSpectrum hlam completion hcard)
    (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
    rho sigma rhoReturn sigmaReturn}

/-- If all persistent neutral nodes lie to the right of `mu 2`, the full
lower moving conormal law reduces to its outer same-root face
`rho = mu 1`. At the inner face `rho = mu 2`, the neutral cocycle forces
the upper root to be `mu 3` or `mu 4`, where the checked opposite-face
transfer applies. -/
theorem lowerMovingClusterConormalLaw_of_outerFaceResponse
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      orderedCompletionSpectrum hlam completion hcard 2 < lam k)
    (houter : ∀ p ∈ sixNodeCompletionZeroExternalMovingClusterSet
        hlam completion hcard N rho,
      p.1.2 = orderedCompletionSpectrum hlam completion hcard 1 →
        ∀ k ∈ threeStepCompletionNeutralIndices completion,
          orderedCompletionSpectrum hlam completion hcard 2 < lam k →
            0 < (fderiv ℝ
            (sixNodeExternalReturnedMovingLowerNormalJoint
              (orderedCompletionSpectrum hlam completion hcard) lam) p)
                (sixNodeExternalJointDirection k)) :
    SixNodeCompletionLowerMovingClusterConormalLaw
      hlam completion hcard N rho := by
  let mu : Fin 6 → ℝ :=
    orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hPmonic :=
    threeStepLimitPolynomial_isMonicOfDegree completion.cEven
  have hQmonic :=
    threeStepLimitPolynomial_isMonicOfDegree completion.cOdd
  have hPsign : SixNodeFixedSheetCubicSigns mu
      (threeStepLimitPolynomial completion.cEven) := by
    simpa only [mu] using
      completion.ordered_sixNode_limit_fixedSheetSigns
        hlam hblock hnonzero hcard
  intro p hp
  rcases hp with ⟨q, hq, rfl⟩
  rcases q with ⟨w, t⟩
  have hwCluster : MapClusterPt w atTop
      (orderedCompletionRetraction hlam completion hcard) :=
    completionWeight_cluster_of_pairedCluster
      (hlam := hlam) (completion := completion) (hcard := hcard)
        (N := N) hq
  obtain ⟨d⟩ := sixNodeCompletion_cluster_fixedPairRegularData
    hlam hblock hnonzero completion hcard hwCluster
  have hprod (i : Fin 6) :
      (threeStepLimitPolynomial completion.cEven).eval (mu i) *
          (threeStepLimitPolynomial completion.cOdd).eval (mu i) =
        completion.energy := by
    rw [← d.cubic_eq, ← d.next_cubic_eq, ← d.energy_eq]
    exact sixNode_product_at_nodes_of_fixedSheet d.fixedSheet i
  have hQsign : SixNodeFixedSheetCubicSigns mu
      (threeStepLimitPolynomial completion.cOdd) := by
    rcases hPsign with ⟨hP0, hP1, hP2, hP3, hP4, hP5⟩
    have hp (i : Fin 6) : 0 <
        (threeStepLimitPolynomial completion.cEven).eval (mu i) *
          (threeStepLimitPolynomial completion.cOdd).eval (mu i) := by
      rw [hprod]
      exact completion.energy_pos
    exact ⟨neg_of_mul_pos_right (hp 0) hP0.le,
      pos_of_mul_pos_right (hp 1) hP1.le,
      pos_of_mul_pos_right (hp 2) hP2.le,
      neg_of_mul_pos_right (hp 3) hP3.le,
      neg_of_mul_pos_right (hp 4) hP4.le,
      pos_of_mul_pos_right (hp 5) hP5.le⟩
  have ht : t = d.lowerRoot :=
    factorData.lowerRoot_eq_clusterFixedPairData hq d
  subst t
  have hpCluster :
      ((w, d.lowerRoot), (0 : ι → ℝ)) ∈
        sixNodeCompletionZeroExternalMovingClusterSet
          hlam completion hcard N rho :=
    ⟨(w, d.lowerRoot), hq, rfl⟩
  refine ⟨sixNodeCompletionClusterFixedPair_movingRootRegular
    (lam := lam) (t := d.lowerRoot) lam hord completion.energy_pos d, ?_⟩
  intro k hk _hrootSide
  have hneutralK : ThreeStepCompletionNeutralIndex completion k :=
    (mem_threeStepCompletionNeutralIndices_iff completion k).1 hk
  have hneutralEval :
      (threeStepLimitPolynomial completion.cEven).eval (lam k) *
          (threeStepLimitPolynomial completion.cOdd).eval (lam k) =
        -completion.energy := by
    simpa [threeStepLimitPolynomial_eval,
      ThreeStepCompletionNeutralIndex] using hneutralK
  by_cases hlowerOuter : d.lowerRoot = mu 1
  · exact houter ((w, d.lowerRoot), (0 : ι → ℝ)) hpCluster
      (by simpa only [mu] using hlowerOuter) k hk (hside k hk)
  by_cases hlowerInner : d.lowerRoot = mu 2
  · have hw1ne : w 1 ≠ 0 := by
      intro hw1
      rcases (d.zero_iff 1).1 hw1 with hroot | hroot
      · rw [hlowerInner] at hroot
        linarith [hord.2.1]
      · linarith [d.upperRoot_mem.1, hord.2.1, hord.2.2.1]
    have hlobes := sixNode_neutral_cluster_lobe_alternatives
      hlam hblock hnonzero completion hcard hneutralK hwCluster
    rcases hlobes with hleft | hmiddle | hright
    · have hkSide := hside k hk
      linarith [hleft.1.2, hord.2.1]
    · rcases hmiddle.2 with hw1 | hw4
      · exact (hw1ne hw1).elim
      · have hroot := (d.zero_iff 4).1 hw4
        rcases hroot with hroot | hroot
        · linarith [d.lowerRoot_mem.2, hord.2.2.1,
            hord.2.2.2.1]
        · exact
            sixNodeCompletionClusterFixedPair_lowerMovingResponse_pos_of_upperFace
              hord completion.energy_pos d hPmonic hQmonic hQsign
                lam k hneutralEval (alpha := 4) hroot (hside k hk)
    · rcases hright.2 with hw1 | hw3
      · exact (hw1ne hw1).elim
      · have hroot := (d.zero_iff 3).1 hw3
        rcases hroot with hroot | hroot
        · linarith [d.lowerRoot_mem.2, hord.2.2.1]
        · exact
            sixNodeCompletionClusterFixedPair_lowerMovingResponse_pos_of_upperFace
              hord completion.energy_pos d hPmonic hQmonic hQsign
                lam k hneutralEval (alpha := 3) hroot (hside k hk)
  · have hlowerInterior : d.lowerRoot ∈ Ioo (mu 1) (mu 2) :=
      ⟨lt_of_le_of_ne d.lowerRoot_mem.1 (Ne.symm hlowerOuter),
        lt_of_le_of_ne d.lowerRoot_mem.2 hlowerInner⟩
    exact
      sixNodeCompletionClusterFixedPair_lowerMovingResponse_pos_of_lowerInterior
        hord completion.energy_pos d hPmonic hQmonic hQsign lam k
          hneutralEval hlowerInterior (hside k hk)

/-- Reflected reduction: when every persistent neutral node lies to the
left of `mu 3`, only the outer same-root face `sigma = mu 4`
remains. The inner face `sigma = mu 3` is forced by the cocycle to coincide
with a lower-root face and is handled by the opposite-face transfer. -/
theorem upperMovingClusterConormalLaw_of_outerFaceResponse
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (factorData : SixNodePseudoOrbitFactorSequenceData
      (orderedCompletionSpectrum hlam completion hcard)
      (fun n ↦ orderedCompletionRetraction hlam completion hcard (N + n))
      rho sigma rhoReturn sigmaReturn)
    (hside : ∀ k ∈ threeStepCompletionNeutralIndices completion,
      lam k < orderedCompletionSpectrum hlam completion hcard 3)
    (houter : ∀ p ∈ sixNodeCompletionZeroExternalMovingClusterSet
        hlam completion hcard N sigma,
      p.1.2 = orderedCompletionSpectrum hlam completion hcard 4 →
        ∀ k ∈ threeStepCompletionNeutralIndices completion,
          lam k < orderedCompletionSpectrum hlam completion hcard 3 →
            0 < (fderiv ℝ
            (sixNodeExternalReturnedMovingUpperNormalJoint
              (orderedCompletionSpectrum hlam completion hcard) lam) p)
                (sixNodeExternalJointDirection k)) :
    SixNodeCompletionUpperMovingClusterConormalLaw
      hlam completion hcard N sigma := by
  let mu : Fin 6 → ℝ :=
    orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hPmonic :=
    threeStepLimitPolynomial_isMonicOfDegree completion.cEven
  have hQmonic :=
    threeStepLimitPolynomial_isMonicOfDegree completion.cOdd
  have hPsign : SixNodeFixedSheetCubicSigns mu
      (threeStepLimitPolynomial completion.cEven) := by
    simpa only [mu] using
      completion.ordered_sixNode_limit_fixedSheetSigns
        hlam hblock hnonzero hcard
  intro p hp
  rcases hp with ⟨q, hq, rfl⟩
  rcases q with ⟨w, t⟩
  have hwCluster : MapClusterPt w atTop
      (orderedCompletionRetraction hlam completion hcard) :=
    completionWeight_cluster_of_pairedCluster
      (hlam := hlam) (completion := completion) (hcard := hcard)
        (N := N) hq
  obtain ⟨d⟩ := sixNodeCompletion_cluster_fixedPairRegularData
    hlam hblock hnonzero completion hcard hwCluster
  have hprod (i : Fin 6) :
      (threeStepLimitPolynomial completion.cEven).eval (mu i) *
          (threeStepLimitPolynomial completion.cOdd).eval (mu i) =
        completion.energy := by
    rw [← d.cubic_eq, ← d.next_cubic_eq, ← d.energy_eq]
    exact sixNode_product_at_nodes_of_fixedSheet d.fixedSheet i
  have hQsign : SixNodeFixedSheetCubicSigns mu
      (threeStepLimitPolynomial completion.cOdd) := by
    rcases hPsign with ⟨hP0, hP1, hP2, hP3, hP4, hP5⟩
    have hp (i : Fin 6) : 0 <
        (threeStepLimitPolynomial completion.cEven).eval (mu i) *
          (threeStepLimitPolynomial completion.cOdd).eval (mu i) := by
      rw [hprod]
      exact completion.energy_pos
    exact ⟨neg_of_mul_pos_right (hp 0) hP0.le,
      pos_of_mul_pos_right (hp 1) hP1.le,
      pos_of_mul_pos_right (hp 2) hP2.le,
      neg_of_mul_pos_right (hp 3) hP3.le,
      neg_of_mul_pos_right (hp 4) hP4.le,
      pos_of_mul_pos_right (hp 5) hP5.le⟩
  have ht : t = d.upperRoot :=
    factorData.upperRoot_eq_clusterFixedPairData hq d
  subst t
  have hpCluster :
      ((w, d.upperRoot), (0 : ι → ℝ)) ∈
        sixNodeCompletionZeroExternalMovingClusterSet
          hlam completion hcard N sigma :=
    ⟨(w, d.upperRoot), hq, rfl⟩
  refine ⟨sixNodeCompletionClusterFixedPair_movingRootRegular
    (lam := lam) (t := d.upperRoot) lam hord completion.energy_pos d, ?_⟩
  intro k hk _hrootSide
  have hneutralK : ThreeStepCompletionNeutralIndex completion k :=
    (mem_threeStepCompletionNeutralIndices_iff completion k).1 hk
  have hneutralEval :
      (threeStepLimitPolynomial completion.cEven).eval (lam k) *
          (threeStepLimitPolynomial completion.cOdd).eval (lam k) =
        -completion.energy := by
    simpa [threeStepLimitPolynomial_eval,
      ThreeStepCompletionNeutralIndex] using hneutralK
  by_cases hupperOuter : d.upperRoot = mu 4
  · exact houter ((w, d.upperRoot), (0 : ι → ℝ)) hpCluster
      (by simpa only [mu] using hupperOuter) k hk (hside k hk)
  by_cases hupperInner : d.upperRoot = mu 3
  · have hw4ne : w 4 ≠ 0 := by
      intro hw4
      rcases (d.zero_iff 4).1 hw4 with hroot | hroot
      · linarith [d.lowerRoot_mem.2, hord.2.2.1,
          hord.2.2.2.1]
      · rw [hupperInner] at hroot
        linarith [hord.2.2.2.1]
    have hlobes := sixNode_neutral_cluster_lobe_alternatives
      hlam hblock hnonzero completion hcard hneutralK hwCluster
    rcases hlobes with hleft | hmiddle | hright
    · rcases hleft.2 with hw2 | hw4
      · have hroot := (d.zero_iff 2).1 hw2
        rcases hroot with hroot | hroot
        · exact
            sixNodeCompletionClusterFixedPair_upperMovingResponse_pos_of_lowerFace
              hord completion.energy_pos d hPmonic hQmonic hQsign
                lam k hneutralEval (alpha := 2) hroot (hside k hk)
        · linarith [hupperInner, hord.2.2.1]
      · exact (hw4ne hw4).elim
    · rcases hmiddle.2 with hw1 | hw4
      · have hroot := (d.zero_iff 1).1 hw1
        rcases hroot with hroot | hroot
        · exact
            sixNodeCompletionClusterFixedPair_upperMovingResponse_pos_of_lowerFace
              hord completion.energy_pos d hPmonic hQmonic hQsign
                lam k hneutralEval (alpha := 1) hroot (hside k hk)
        · linarith [d.upperRoot_mem.1, hord.2.1, hord.2.2.1]
      · exact (hw4ne hw4).elim
    · have hkSide := hside k hk
      linarith [hright.1.1, hord.2.2.2.1]
  · have hupperInterior : d.upperRoot ∈ Ioo (mu 3) (mu 4) :=
      ⟨lt_of_le_of_ne d.upperRoot_mem.1 (Ne.symm hupperInner),
        lt_of_le_of_ne d.upperRoot_mem.2 hupperOuter⟩
    exact
      sixNodeCompletionClusterFixedPair_upperMovingResponse_pos_of_upperInterior
        hord completion.energy_pos d hPmonic hQmonic hQsign lam k
          hneutralEval hupperInterior (hside k hk)

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
