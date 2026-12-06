module

public import ProofProject.SixNodeCubicGcdLinearSplitBridge
public import ProofProject.SixNodeSelfDualTwoFaceTransverseProductFromDerivatives

@[expose] public section


/-!
# Actual colon-derivative signs at a self-dual two-face point

Relabeling the six cubic-GCD Morse branches gives a punctured linear-split
allocation whose two cubics agree at the base. The existing linear-split
theorem therefore supplies its product identities for every concrete
core, and positivity of the two recovery units gives the two desired
colon-derivative signs.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 4000000

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- Transverse product identities at the cubic-GCD corner, obtained by viewing the same six root
branches as the allocation used by the linear-split theorem. -/
theorem
    nonempty_signedEndpointReturnedNormalTransverseProductData_of_selfDualSplit
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (split : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂)
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam
      (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam
      (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hPzero : split.positiveCubic 0 = sixNodeCanonicalCubic lam base)
    (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base)
    (d : SixNodeSignedEndpointReturnedNormalTwoFaceReturnPairCoreData
      lam base gamma beta pivot) :
    Nonempty (SixNodeSignedEndpointReturnedNormalTransverseProductData
      lam base gamma beta pivot (lam gamma) (lam beta) d) := by
  apply
    nonempty_sixNodeSignedEndpointReturnedNormalTransverseProductData_of_linearSplitAllocation
      hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
        hbaseRetained hsum hdet henergy hdetNext henergyNext hfixed
          split.toLinearSplitRootData
  · simpa using hPzero
  · rw [split.toLinearSplitRootData_right_zero, hPzero]
    exact hself.symm

end SixNodeCubicGcdSplitRootData

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- The two completion colon derivatives are unconditionally
positive on the tied/self-dual two-face stratum. -/
theorem sixNodeCompletionSelfDualTwoFaceColonDerivativePosProvider_actual
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) :
    SixNodeCompletionSelfDualTwoFaceColonDerivativePosProvider
      hlam completion hcard := by
  intro base _hw cluster endpoints d hlimitSelf
  let mu := orderedCompletionSpectrum hlam completion hcard
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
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
      hord (by simpa only [hphase.weight_eq] using cluster.weight_nonneg)
        (by simpa only [hphase.energy_eq] using henergyPos) henergyPos
          (by simpa only [hphase.cubic_eq] using cluster.fixedSheet)
    simpa only [hphase.cubic_eq] using hs
  obtain ⟨r₀, _hr₀, r₁, _hr₁, r₂, _hr₂, split, hPzero⟩ :=
    exists_sixNodeCubicGcdSplitRootData_of_selfDualFixedSheet
      hord henergyPos cluster.fixedSheet hcubicSelf hPsign
  obtain ⟨products⟩ :=
    split.nonempty_signedEndpointReturnedNormalTransverseProductData_of_selfDualSplit
      hord endpoints.gamma_lower endpoints.beta_upper
        endpoints.gamma_ne_beta endpoints.gamma_ne_pivot
          endpoints.beta_ne_pivot endpoints.order endpoints.base_gamma
            endpoints.base_beta endpoints.base_retained cluster.weight_sum
              cluster.det_ne henergyPos.ne' cluster.next_det_ne
                cluster.next_energy_pos.ne' cluster.fixedSheet hPzero
                  hcubicSelf d
  have hgammaMem : mu endpoints.gamma ∈ Icc (mu 1) (mu 2) := by
    rcases endpoints.gamma_lower with hgamma | hgamma
    · rw [hgamma]
      exact ⟨le_rfl, hord.2.1.le⟩
    · rw [hgamma]
      exact ⟨hord.2.1.le, le_rfl⟩
  have hbetaMem : mu endpoints.beta ∈ Icc (mu 3) (mu 4) := by
    rcases endpoints.beta_upper with hbeta | hbeta
    · rw [hbeta]
      exact ⟨le_rfl, hord.2.2.2.1.le⟩
    · rw [hbeta]
      exact ⟨hord.2.2.2.1.le, le_rfl⟩
  exact d.transverseDerivatives_pos_of_transverseProduct_products
    hord cluster.weight_nonneg cluster.det_ne henergyPos
      cluster.next_det_ne cluster.next_energy_pos cluster.fixedSheet
        hgammaMem hbetaMem products.lowerUnit_pos products.upperUnit_pos
          products.lower_product products.upper_product

end

end ProofProject
