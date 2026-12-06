module

public import ProofProject.SixNodeCompletionOneFaceFixedForward
public import ProofProject.SixNodeCompletionLimitSigns
public import ProofProject.SixNodeSignedSourceReturnedNormalOneFaceGeometry
public import ProofProject.SixNodeOneFaceCubicGcdFourLineSquare
public import ProofProject.SixNodeOneFaceCubicGcdGeneratorChange
public import ProofProject.SixNodeOneFaceCubicGcdFixedForwardEndpointPatterns

@[expose] public section


/-!
# Exact one-face self-dual endpoint-jet boundary

The four-line square and current-normal coefficient matrix supply the
algebraic data. The additional hypotheses are a nonzero base determinant
and the oriented endpoint coefficient law after matrix inversion.
This module gives precisely that residual and connects it to both the
self-dual and full one-face completion providers.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 8000000

namespace SixNodeCubicGcdSplitRootData

variable {D : Polynomial ℝ} {C₀ r₀ r₁ r₂ : ℝ}

/-- Local first-derivative conditions at the endpoint. Four-line division gives the coefficient matrix. Its base determinant
must be nonzero, and its inverse must give the endpoint law:
one squared-amplitude coefficient and one ordinary positive coefficient. -/
structure OneFaceFourLineEndpointJetClosureData
    (d : SixNodeCubicGcdSplitRootData D C₀ r₀ r₁ r₂)
    (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (hlam : Function.Injective lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (square : d.OneFaceFourLineReturnedNormalPairSquareData
      lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed) where
  coefficient : d.OneFaceFourLineCurrentNormalCoefficientData
    lam base alpha pivot hlam hap hbaseAlpha hsum hdet henergy hfixed
  determinant_ne : coefficient.determinant 0 ≠ 0
  lowerDeleted : (alpha = 1 ∨ alpha = 2) →
    OneFaceFourLineCurrentNormalGeneratorChangeData.HasPositiveLowerDeletedEndpointCoefficients
      (coefficient.generatorChange determinant_ne) square
  upperDeleted : (alpha = 3 ∨ alpha = 4) →
    OneFaceFourLineCurrentNormalGeneratorChangeData.HasPositiveUpperDeletedEndpointCoefficients
      (coefficient.generatorChange determinant_ne) square

end SixNodeCubicGcdSplitRootData

/-- Smallest current residual provider for the self-dual one-face branch.
All four-line division and square data are concrete; only the determinant
and the two orientation-correct endpoint jets remain here. -/
def SixNodeOneFaceSelfDualCubicGcdEndpointJetProvider : Prop :=
  ∀ {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6},
    ∀ (hord : SixNodeStrictOrder lam),
    ∀ (hap : alpha ≠ pivot),
    ∀ (hbaseAlpha : base alpha = 0),
    ∀ (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i),
    ∀ (hbaseSum : ∑ i : Fin 6, base i = 1),
    ∀ (hdet : (finiteMomentGram 3 lam base).det ≠ 0),
    ∀ (henergy : threeStepWeightEnergy lam base ≠ 0),
    ∀ (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0),
    ∀ (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0),
    ∀ (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base)),
    ∀ (hself : sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeCanonicalCubic lam base),
    ∀ {rho sigma : ℝ},
    ∀ (hK : sixNodeExplicitRecoveredQuadratic lam base =
      (X - C rho) * (X - C sigma)),
    ∀ (hrs : rho < sigma),
    ∀ {r₀ r₁ r₂ : ℝ},
    ∀ (split : SixNodeCubicGcdSplitRootData
      (sixNodeNodalPolynomial lam) (threeStepWeightEnergy lam base)
        r₀ r₁ r₂),
    ∀ (hr₀r₁ : r₀ ≠ r₁),
    ∀ (hr₀r₂ : r₀ ≠ r₂),
    ∀ (hr₁r₂ : r₁ ≠ r₂),
    ∀ (hPzero : split.positiveCubic 0 = sixNodeCanonicalCubic lam base),
    ∃ square : split.OneFaceFourLineReturnedNormalPairSquareData
        lam base alpha pivot hord.injective hap hbaseAlpha hbaseSum
          hdet henergy hfixed,
      Nonempty (split.OneFaceFourLineEndpointJetClosureData
        lam base alpha pivot hord.injective hap hbaseAlpha hbaseSum
          hdet henergy hfixed square)

/-- The exact endpoint-jet provider closes the self-dual completion branch. -/
theorem
    sixNodeCompletionOneFaceSelfDualFixedForwardProvider_of_endpointJets
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hjets : SixNodeOneFaceSelfDualCubicGcdEndpointJetProvider) :
    SixNodeCompletionOneFaceSelfDualFixedForwardProvider
      hlam completion hcard := by
  intro N rhoSeq sigmaSeq rhoReturn sigmaReturn factorData base _hw
    cluster hunique hlimitSelf m hm
  rcases hunique with ⟨zeroIndex, hzeroIndex, hzeroUnique⟩
  let mu := orderedCompletionSpectrum hlam completion hcard
  let w : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have hwSimplex (n : ℕ) : w n ∈ stdSimplex ℝ (Fin 6) :=
    orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero completion hcard (by omega) (N + n)
  have hcubicSelf :
      sixNodeCanonicalCubic mu (threeStepWeightMap mu base) =
        sixNodeCanonicalCubic mu base := by
    rw [cluster.cubic_eq, cluster.next_cubic_eq]
    exact hlimitSelf.symm
  have henergyPos : 0 < threeStepWeightEnergy mu base := by
    rw [cluster.energy_eq]
    exact completion.energy_pos
  have hPsign : SixNodeFixedSheetCubicSigns mu
      (sixNodeCanonicalCubic mu base) := by
    rw [cluster.cubic_eq]
    exact completion.ordered_sixNode_limit_fixedSheetSigns
      hlam hblock hnonzero hcard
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
  have hrs : cluster.lowerRoot < cluster.upperRoot :=
    cluster.lowerRoot_mem.2.trans_lt
      ((hmono (by decide)).trans_le cluster.upperRoot_mem.1)
  have hretained {alpha : Fin 6} (hbaseAlpha : base alpha = 0) :
      ∀ i, i ≠ alpha → 0 < base i := by
    intro i hia
    apply lt_of_le_of_ne (cluster.weight_nonneg i)
    intro hzero
    apply hia
    exact (hzeroUnique i hzero.symm).trans
      (hzeroUnique alpha hbaseAlpha).symm
  have closeLowerAt {alpha : Fin 6}
      (halpha : alpha = 1 ∨ alpha = 2)
      (hbaseAlpha : base alpha = 0) (hap : alpha ≠ (0 : Fin 6)) :
      Nonempty (SixNodeClusterSubsequenceFixedForwardData
        factorData base m) := by
    obtain ⟨square, ⟨closure⟩⟩ :=
      hjets hord hap hbaseAlpha (hretained hbaseAlpha)
      cluster.weight_sum cluster.det_ne henergyPos.ne' cluster.next_det_ne
        cluster.next_energy_pos.ne' cluster.fixedSheet hcubicSelf
          cluster.recovered_eq hrs split hr₀r₁ hr₀r₂ hr₁r₂
            hPzero
    let change := closure.coefficient.generatorChange closure.determinant_ne
    exact
      SixNodeClusterSubsequenceFixedForwardData.nonempty_of_oneFaceSelfDualCubicGcd_of_lowerDeletedFourLineClosure
        hord factorData (fun n ↦ (hwSimplex n).2)
          (fun n i ↦ (hwSimplex n).1 i) hap hbaseAlpha
            cluster.weight_sum cluster.det_ne henergyPos.ne'
              cluster.next_det_ne cluster.next_energy_pos.ne'
                cluster.fixedSheet cluster.recovered_eq hrs split
                  hr₀r₁ hr₀r₂ hr₁r₂ square change
                    (closure.lowerDeleted halpha) hm
  have closeUpperAt {alpha : Fin 6}
      (halpha : alpha = 3 ∨ alpha = 4)
      (hbaseAlpha : base alpha = 0) (hap : alpha ≠ (0 : Fin 6)) :
      Nonempty (SixNodeClusterSubsequenceFixedForwardData
        factorData base m) := by
    obtain ⟨square, ⟨closure⟩⟩ :=
      hjets hord hap hbaseAlpha (hretained hbaseAlpha)
      cluster.weight_sum cluster.det_ne henergyPos.ne' cluster.next_det_ne
        cluster.next_energy_pos.ne' cluster.fixedSheet hcubicSelf
          cluster.recovered_eq hrs split hr₀r₁ hr₀r₂ hr₁r₂
            hPzero
    let change := closure.coefficient.generatorChange closure.determinant_ne
    exact
      SixNodeClusterSubsequenceFixedForwardData.nonempty_of_oneFaceSelfDualCubicGcd_of_upperDeletedFourLineClosure
        hord factorData (fun n ↦ (hwSimplex n).2)
          (fun n i ↦ (hwSimplex n).1 i) hap hbaseAlpha
            cluster.weight_sum cluster.det_ne henergyPos.ne'
              cluster.next_det_ne cluster.next_energy_pos.ne'
                cluster.fixedSheet cluster.recovered_eq hrs split
                  hr₀r₁ hr₀r₂ hr₁r₂ square change
                    (closure.upperDeleted halpha) hm
  rcases cluster.uniqueZero_face_dichotomy hord
      ⟨zeroIndex, hzeroIndex, hzeroUnique⟩ with
      hlowerDeleted | hupperDeleted
  · rcases hlowerDeleted.1 with hlower1 | hlower2
    · exact closeLowerAt (Or.inl rfl)
        ((cluster.zero_iff 1).2 (Or.inl hlower1.symm)) (by decide)
    · exact closeLowerAt (Or.inr rfl)
        ((cluster.zero_iff 2).2 (Or.inl hlower2.symm)) (by decide)
  · rcases hupperDeleted.2 with hupper3 | hupper4
    · exact closeUpperAt (Or.inl rfl)
        ((cluster.zero_iff 3).2 (Or.inr hupper3.symm)) (by decide)
    · exact closeUpperAt (Or.inr rfl)
        ((cluster.zero_iff 4).2 (Or.inr hupper4.symm)) (by decide)

/-- With the exact endpoint jets, every one-face completion branch is
closed. -/
theorem sixNodeCompletionOneFaceFixedForwardProvider_of_endpointJets
    {iota : Type*} [Fintype iota] [DecidableEq iota]
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ k, IsThreeStepSpectralBlock lam (y k) (y (k + 1)))
    (hnonzero : ∀ k i, y k i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6)
    (hjets : SixNodeOneFaceSelfDualCubicGcdEndpointJetProvider) :
    SixNodeCompletionOneFaceFixedForwardProvider
      hlam completion hcard := by
  apply sixNodeCompletionOneFaceFixedForwardProvider_of_selfDual
    hlam hnonzero completion hcard
  exact sixNodeCompletionOneFaceSelfDualFixedForwardProvider_of_endpointJets
    hlam hblock hnonzero completion hcard hjets

end

end ProofProject
