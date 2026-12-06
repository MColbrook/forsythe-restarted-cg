module

public import ProofProject.FiveNodeCompletionCanonicalCancellation
public import ProofProject.FiveNodeCompletionTransverseUnforced

@[expose] public section


/-!
# Canonical five-node raw inequalities from the checked cancellations

This file performs the root-exhaustive packaging after the four concrete
distinct/confluent cancellation estimates.  The only dynamical input left
visible is the favorable sign of the actual continued transverse coordinate.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An open condition containing every cluster point of a sequence in a
fixed compact set contains its whole tail. -/
theorem eventually_mem_open_of_compact_of_all_mapClusterPt_mem
    {E : Type*} [TopologicalSpace E] [T2Space E] [FirstCountableTopology E]
    {x : ℕ → E} {K U : Set E}
    (hK : IsCompact K) (hx : ∀ n, x n ∈ K)
    (hU : IsOpen U)
    (hcluster : ∀ a, MapClusterPt a atTop x → a ∈ U) :
    ∀ᶠ n in atTop, x n ∈ U := by
  by_contra hnot
  have hfreq : ∃ᶠ n in atTop, x n ∉ U := not_eventually.mp hnot
  obtain ⟨phi, hphi, hphiOutside⟩ := extraction_of_frequently_atTop hfreq
  have hxphi (n : ℕ) : x (phi n) ∈ K := hx (phi n)
  obtain ⟨a, _haK, psi, hpsi, ha⟩ := hK.tendsto_subseq hxphi
  have hcomp : StrictMono (phi ∘ psi) := hphi.comp hpsi
  have ha' : Tendsto (fun n ↦ x ((phi ∘ psi) n)) atTop (nhds a) := by
    simpa [Function.comp_def] using ha
  have haCluster : MapClusterPt a atTop x :=
    MapClusterPt.of_comp hcomp.tendsto_atTop ha'.mapClusterPt
  have haU : a ∈ U := hcluster a haCluster
  have hevent : ∀ᶠ n in atTop, x ((phi ∘ psi) n) ∈ U :=
    ha'.eventually (hU.mem_nhds haU)
  obtain ⟨n, hn⟩ := hevent.exists
  exact hphiOutside (psi n) (by simpa [Function.comp_def] using hn)

/-- A strict upper bound separated from every cluster recovery pivot is an
eventual upper bound for the moving pivot. -/
theorem eventually_fiveNodeCompletionMovingPivot_le_of_clusterRecoveryPivot_le
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {r R : ℝ} (hrR : r < R)
    (hcluster : ∀ {w : Fin 5 → ℝ},
      MapClusterPt w atTop
          (orderedCompletionRetraction hlam data hcard) →
        fiveNodeCompletionRecoveryPivot hlam data hcard w ≤ r) :
    ∀ᶠ n in atTop,
      fiveNodeCompletionMovingPivot hlam data hcard n ≤ R := by
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let rho : (Fin 5 → ℝ) → ℝ :=
    fiveNodeCompletionRecoveryPivot hlam data hcard
  let m := (r + R) / 2
  let eps := (R - r) / 2
  let U : Set (Fin 5 → ℝ) := {u | rho u < m}
  have heps : 0 < eps := by
    dsimp only [eps]
    linarith
  have hrm : r < m := by
    dsimp only [m]
    linarith
  have hrhoContinuous : Continuous rho := by
    unfold rho fiveNodeCompletionRecoveryPivot
    fun_prop
  have hUopen : IsOpen U := by
    exact isOpen_lt hrhoContinuous continuous_const
  have hwSimplex (n : ℕ) : w n ∈ stdSimplex ℝ (Fin 5) := by
    exact orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by omega) n
  have hwU : ∀ᶠ n in atTop, w n ∈ U := by
    apply eventually_mem_open_of_compact_of_all_mapClusterPt_mem
      (K := stdSimplex ℝ (Fin 5))
      (isCompact_stdSimplex ℝ (Fin 5)) hwSimplex hUopen
    intro u hu
    change rho u < m
    exact (hcluster (by simpa only [w] using hu)).trans_lt hrm
  have htrack := data.fiveNodeCompletionMovingPivot_tracks
    hlam hblock hnonzero hcard
  have htrackUpper : ∀ᶠ n in atTop,
      fiveNodeCompletionMovingPivot hlam data hcard n - rho (w n) < eps :=
    htrack.eventually (eventually_lt_nhds heps)
  filter_upwards [hwU, htrackUpper] with n hnU hnTrack
  change rho (w n) < m at hnU
  have hmEps : m + eps = R := by
    dsimp only [m, eps]
    ring
  linarith

/-- Reflected eventual separation for a strict lower bound. -/
theorem eventually_le_fiveNodeCompletionMovingPivot_of_le_clusterRecoveryPivot
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {L ell : ℝ} (hLEll : L < ell)
    (hcluster : ∀ {w : Fin 5 → ℝ},
      MapClusterPt w atTop
          (orderedCompletionRetraction hlam data hcard) →
        ell ≤ fiveNodeCompletionRecoveryPivot hlam data hcard w) :
    ∀ᶠ n in atTop,
      L ≤ fiveNodeCompletionMovingPivot hlam data hcard n := by
  let w : ℕ → Fin 5 → ℝ := orderedCompletionRetraction hlam data hcard
  let rho : (Fin 5 → ℝ) → ℝ :=
    fiveNodeCompletionRecoveryPivot hlam data hcard
  let m := (L + ell) / 2
  let eps := (ell - L) / 2
  let U : Set (Fin 5 → ℝ) := {u | m < rho u}
  have heps : 0 < eps := by
    dsimp only [eps]
    linarith
  have hmEll : m < ell := by
    dsimp only [m]
    linarith
  have hrhoContinuous : Continuous rho := by
    unfold rho fiveNodeCompletionRecoveryPivot
    fun_prop
  have hUopen : IsOpen U := by
    exact isOpen_lt continuous_const hrhoContinuous
  have hwSimplex (n : ℕ) : w n ∈ stdSimplex ℝ (Fin 5) := by
    exact orderedCompletionRetraction_mem_stdSimplex_of_nonzero
      hlam hnonzero data hcard (by omega) n
  have hwU : ∀ᶠ n in atTop, w n ∈ U := by
    apply eventually_mem_open_of_compact_of_all_mapClusterPt_mem
      (K := stdSimplex ℝ (Fin 5))
      (isCompact_stdSimplex ℝ (Fin 5)) hwSimplex hUopen
    intro u hu
    change m < rho u
    exact hmEll.trans_le (hcluster (by simpa only [w] using hu))
  have htrack := data.fiveNodeCompletionMovingPivot_tracks
    hlam hblock hnonzero hcard
  have htrackLower : ∀ᶠ n in atTop,
      -eps < fiveNodeCompletionMovingPivot hlam data hcard n - rho (w n) :=
    htrack.eventually (eventually_gt_nhds (neg_neg_of_pos heps))
  filter_upwards [hwU, htrackLower] with n hnU hnTrack
  change m < rho (w n) at hnU
  have hmEps : m - eps = L := by
    dsimp only [m, eps]
    ring
  linarith

/-- On a tail on which the moving pivot stays a fixed positive distance to
the left of the completion root, the checked right-hand cancellations give
the canonical raw inequality, including a possible root collision. -/
theorem fiveNodeCompletionCanonicalRightRawInequality_of_actualTransverseQ_and_pivotUpperBound
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    {alpha r : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (hralpha : r < alpha)
    (hpivot : ∀ᶠ n in atTop,
      fiveNodeCompletionMovingPivot hlam data hcard n ≤ r)
    (hq : ∀ᶠ n in atTop,
      0 ≤ fiveNodeCompletionActualContinuedTransverseQ
        hlam data hcard alpha n)
    {external : ι}
    (hexternal : external ∈ threeStepCompletionNeutralIndices data)
    (hexternalSide : lam external < alpha) :
    FiveNodeCompletionCanonicalRightRawInequality
      hlam data hcard alpha external := by
  let mu := orderedCompletionSpectrum hlam data hcard
  by_cases hnodes : ∀ i : Fin 5, alpha ≠ mu i
  · refine Or.inl ⟨hnodes, ?_⟩
    exact
      fiveNodeCompletionDistinctRightRawInequality_of_actualTransverseQ_and_cancellation
        hlam hblock data hcard hfactor
          (by simpa only [mu] using hnodes) hexternal hexternalSide hq
          (fiveNodeCompletionDistinctRight_cancellation_of_pivotIcc
            hlam hblock hnonzero data hcard hneutral hfactor
              (by simpa only [mu] using hnodes) hralpha hpivot external)
  · push_neg at hnodes
    obtain ⟨cidx, hcidx⟩ := hnodes
    refine Or.inr ⟨cidx, hcidx, ?_⟩
    have hfactorC :
        threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
          Lagrange.nodal data.completion lam *
            (X - C (orderedCompletionSpectrum hlam data hcard cidx)) := by
      simpa only [mu, hcidx] using hfactor
    have hrc : r < orderedCompletionSpectrum hlam data hcard cidx := by
      simpa only [mu, ← hcidx] using hralpha
    have hexternalSideC :
        lam external < orderedCompletionSpectrum hlam data hcard cidx := by
      simpa only [mu, ← hcidx] using hexternalSide
    have hqC : ∀ᶠ n in atTop,
        0 ≤ fiveNodeCompletionActualContinuedTransverseQ
          hlam data hcard
            (orderedCompletionSpectrum hlam data hcard cidx) n := by
      simpa only [mu, ← hcidx] using hq
    exact
      fiveNodeCompletionConfluentRightRawInequality_of_actualTransverseQ_and_cancellation
        hlam hblock data hcard cidx hfactorC hexternal hexternalSideC hqC
          (fiveNodeCompletionConfluentRight_cancellation_of_pivotIcc
            hlam hblock hnonzero data hcard hneutral cidx hfactorC hrc
              hpivot external)

/-- Reflected canonical packaging when the moving pivot stays a fixed
positive distance to the right of the completion root. -/
theorem fiveNodeCompletionCanonicalLeftRawInequality_of_actualTransverseQ_and_pivotLowerBound
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    {alpha ell : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (halphaEll : alpha < ell)
    (hpivot : ∀ᶠ n in atTop,
      ell ≤ fiveNodeCompletionMovingPivot hlam data hcard n)
    (hq : ∀ᶠ n in atTop,
      0 ≤ fiveNodeCompletionActualContinuedTransverseQ
        hlam data hcard alpha n)
    {external : ι}
    (hexternal : external ∈ threeStepCompletionNeutralIndices data)
    (hexternalSide : alpha < lam external) :
    FiveNodeCompletionCanonicalLeftRawInequality
      hlam data hcard alpha external := by
  let mu := orderedCompletionSpectrum hlam data hcard
  by_cases hnodes : ∀ i : Fin 5, alpha ≠ mu i
  · refine Or.inl ⟨hnodes, ?_⟩
    exact
      fiveNodeCompletionDistinctLeftRawInequality_of_actualTransverseQ_and_cancellation
        hlam hblock data hcard hfactor
          (by simpa only [mu] using hnodes) hexternal hexternalSide hq
          (fiveNodeCompletionDistinctLeft_cancellation_of_pivotIcc
            hlam hblock hnonzero data hcard hneutral hfactor
              (by simpa only [mu] using hnodes) halphaEll hpivot external)
  · push_neg at hnodes
    obtain ⟨cidx, hcidx⟩ := hnodes
    refine Or.inr ⟨cidx, hcidx, ?_⟩
    have hfactorC :
        threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
          Lagrange.nodal data.completion lam *
            (X - C (orderedCompletionSpectrum hlam data hcard cidx)) := by
      simpa only [mu, hcidx] using hfactor
    have hcEll : orderedCompletionSpectrum hlam data hcard cidx < ell := by
      simpa only [mu, ← hcidx] using halphaEll
    have hexternalSideC :
        orderedCompletionSpectrum hlam data hcard cidx < lam external := by
      simpa only [mu, ← hcidx] using hexternalSide
    have hqC : ∀ᶠ n in atTop,
        0 ≤ fiveNodeCompletionActualContinuedTransverseQ
          hlam data hcard
            (orderedCompletionSpectrum hlam data hcard cidx) n := by
      simpa only [mu, ← hcidx] using hq
    exact
      fiveNodeCompletionConfluentLeftRawInequality_of_actualTransverseQ_and_cancellation
        hlam hblock data hcard cidx hfactorC hexternal hexternalSideC hqC
          (fiveNodeCompletionConfluentLeft_cancellation_of_pivotIcc
            hlam hblock hnonzero data hcard hneutral cidx hfactorC hcEll
              hpivot external)

/-- The sole sign input remaining after the concrete cancellation work: at
a positive omega point, the actual continued transverse coordinate is
eventually favorable in either cocycle-dependent one-sided
configuration. -/
def FiveNodeCompletionPivotSideTransverseNonnegativeAtPositiveOmega
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ} (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5) (alpha : ℝ) : Prop :=
  let mu := orderedCompletionSpectrum hlam data hcard
  ∀ {w₀ : Fin 5 → ℝ},
    MapClusterPt w₀ atTop (orderedCompletionRetraction hlam data hcard) →
    (∀ i, 0 < w₀ i) →
    ((mu 2 < alpha ∧
        ∀ k ∈ threeStepCompletionNeutralIndices data, lam k < alpha) ∨
      (alpha < mu 2 ∧
        ∀ k ∈ threeStepCompletionNeutralIndices data, alpha < lam k)) →
    ∀ᶠ n in atTop,
      0 ≤ fiveNodeCompletionActualContinuedTransverseQ
        hlam data hcard alpha n

/-- The checked four-way cancellation, plus the favorable actual transverse
sign at a positive omega point, closes the entire nonempty-neutral five-node
rigidity argument.  The fixed denominator gap used by the cancellation is
obtained from the closed cluster-pivot interval and moving-pivot tracking. -/
theorem fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_actualTransverseQ
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    {alpha : ℝ}
    (hfactor :
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
        Lagrange.nodal data.completion lam * (X - C alpha))
    (hneutral : (threeStepCompletionNeutralIndices data).Nonempty)
    (htransverse :
      FiveNodeCompletionPivotSideTransverseNonnegativeAtPositiveOmega
        hlam data hcard alpha) :
    FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
      hlam data hcard alpha := by
  intro honeSided w₀ hw₀Cluster hw₀pos z hz
  let mu := orderedCompletionSpectrum hlam data hcard
  change
    ∀ {w₀ : Fin 5 → ℝ},
      MapClusterPt w₀ atTop
          (orderedCompletionRetraction hlam data hcard) →
      (∀ i, 0 < w₀ i) →
      ((mu 2 < alpha ∧
          ∀ k ∈ threeStepCompletionNeutralIndices data, lam k < alpha) ∨
        (alpha < mu 2 ∧
          ∀ k ∈ threeStepCompletionNeutralIndices data, alpha < lam k)) →
      ∀ᶠ n in atTop,
        0 ≤ fiveNodeCompletionActualContinuedTransverseQ
          hlam data hcard alpha n at htransverse
  have hneutralOfMem (k : ι)
      (hk : k ∈ threeStepCompletionNeutralIndices data) :
      FiveNodeCompletionNeutralIndex data k := by
    simpa [FiveNodeCompletionNeutralIndex,
      ThreeStepCompletionNeutralIndex] using
        (mem_threeStepCompletionNeutralIndices_iff data k).1 hk
  have hselected :=
    fiveNodeCompletion_exists_selectedCocycleGap_of_positiveOmega
      hlam hblock hnonzero data hcard hfactor hw₀Cluster hw₀pos
  dsimp only at hselected
  obtain ⟨ell, r, hbranch, hpivotIcc, hlaw⟩ := hselected
  rcases hbranch with hLower | hUpper
  · rcases hLower with ⟨rfl, rfl, halpha⟩
    rcases honeSided with hallLeft | hallRight
    · let R := (mu 2 + alpha) / 2
      have hmuR : mu 2 < R := by
        dsimp only [R]
        linarith
      have hRalpha : R < alpha := by
        dsimp only [R]
        linarith
      have hpivot : ∀ᶠ n in atTop,
          fiveNodeCompletionMovingPivot hlam data hcard n ≤ R :=
        eventually_fiveNodeCompletionMovingPivot_le_of_clusterRecoveryPivot_le
          hlam hblock hnonzero data hcard hmuR
            (fun {_w} hw ↦ (hpivotIcc hw).2)
      have hside :
          ∀ k ∈ threeStepCompletionNeutralIndices data, lam k < alpha := by
        intro k hk
        exact hallLeft k (hneutralOfMem k hk)
      have hq : ∀ᶠ n in atTop,
          0 ≤ fiveNodeCompletionActualContinuedTransverseQ
            hlam data hcard alpha n :=
        htransverse hw₀Cluster hw₀pos (Or.inl ⟨halpha, hside⟩)
      have hright :
          ∀ k ∈ threeStepCompletionNeutralIndices data,
            FiveNodeCompletionCanonicalRightRawInequality
              hlam data hcard alpha k := by
        intro k hk
        exact
          fiveNodeCompletionCanonicalRightRawInequality_of_actualTransverseQ_and_pivotUpperBound
            hlam hblock hnonzero data hcard hneutral hfactor hRalpha
              hpivot hq hk (hside k hk)
      have hcanonicalFull : FiveNodeCompletionCanonicalRawInequalityData
          hlam data hcard alpha := by
        change
          (mu 2 < alpha →
              ∀ k ∈ threeStepCompletionNeutralIndices data,
                FiveNodeCompletionCanonicalRightRawInequality
                  hlam data hcard alpha k) ∧
            (alpha < mu 2 →
              ∀ k ∈ threeStepCompletionNeutralIndices data,
                FiveNodeCompletionCanonicalLeftRawInequality
                  hlam data hcard alpha k)
        refine ⟨fun _ ↦ hright, ?_⟩
        intro hcontra
        exact False.elim ((not_lt_of_ge halpha.le) hcontra)
      have hr :=
        fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_canonicalRawData_at_positiveOmega
          hlam hblock hnonzero data hcard hfactor hneutral hw₀Cluster
            hw₀pos hcanonicalFull
      exact hr (Or.inl hallLeft) hw₀Cluster hw₀pos hz
    · have hside :
          ∀ k ∈ threeStepCompletionNeutralIndices data, mu 2 < lam k := by
        intro k hk
        exact halpha.trans (hallRight k (hneutralOfMem k hk))
      have hmom : FiveNodeCompletionMomentNormalEventuallyOriented
          hlam data hcard :=
        fiveNodeCompletion_momentNormalEventuallyOriented_of_clusterConormalSideLaw
          hlam hblock hnonzero data hcard hneutral (Or.inr hside) hlaw
      have hdrift :=
        fiveNodeCompletion_exactPivotDriftEventuallyOrientedAtZero_of_momentNormalEventuallyOriented
          hlam hblock hnonzero data hcard hmom
      exact
        (fiveNodeCompletionPositiveOmegaPivotRigidity_of_exactPivotDriftEventuallyOrientedAtZero
          hlam hblock hnonzero data hcard hdrift) hw₀Cluster hw₀pos hz
  · rcases hUpper with ⟨rfl, rfl, halpha⟩
    rcases honeSided with hallLeft | hallRight
    · have hside :
          ∀ k ∈ threeStepCompletionNeutralIndices data, lam k < mu 2 := by
        intro k hk
        exact (hallLeft k (hneutralOfMem k hk)).trans halpha
      have hmom : FiveNodeCompletionMomentNormalEventuallyOriented
          hlam data hcard :=
        fiveNodeCompletion_momentNormalEventuallyOriented_of_clusterConormalSideLaw
          hlam hblock hnonzero data hcard hneutral (Or.inl hside) hlaw
      have hdrift :=
        fiveNodeCompletion_exactPivotDriftEventuallyOrientedAtZero_of_momentNormalEventuallyOriented
          hlam hblock hnonzero data hcard hmom
      exact
        (fiveNodeCompletionPositiveOmegaPivotRigidity_of_exactPivotDriftEventuallyOrientedAtZero
          hlam hblock hnonzero data hcard hdrift) hw₀Cluster hw₀pos hz
    · let L := (alpha + mu 2) / 2
      have hAlphaL : alpha < L := by
        dsimp only [L]
        linarith
      have hLMu : L < mu 2 := by
        dsimp only [L]
        linarith
      have hpivot : ∀ᶠ n in atTop,
          L ≤ fiveNodeCompletionMovingPivot hlam data hcard n :=
        eventually_le_fiveNodeCompletionMovingPivot_of_le_clusterRecoveryPivot
          hlam hblock hnonzero data hcard hLMu
            (fun {_w} hw ↦ (hpivotIcc hw).1)
      have hside :
          ∀ k ∈ threeStepCompletionNeutralIndices data, alpha < lam k := by
        intro k hk
        exact hallRight k (hneutralOfMem k hk)
      have hq : ∀ᶠ n in atTop,
          0 ≤ fiveNodeCompletionActualContinuedTransverseQ
            hlam data hcard alpha n :=
        htransverse hw₀Cluster hw₀pos (Or.inr ⟨halpha, hside⟩)
      have hleft :
          ∀ k ∈ threeStepCompletionNeutralIndices data,
            FiveNodeCompletionCanonicalLeftRawInequality
              hlam data hcard alpha k := by
        intro k hk
        exact
          fiveNodeCompletionCanonicalLeftRawInequality_of_actualTransverseQ_and_pivotLowerBound
            hlam hblock hnonzero data hcard hneutral hfactor hAlphaL
              hpivot hq hk (hside k hk)
      have hcanonicalFull : FiveNodeCompletionCanonicalRawInequalityData
          hlam data hcard alpha := by
        change
          (mu 2 < alpha →
              ∀ k ∈ threeStepCompletionNeutralIndices data,
                FiveNodeCompletionCanonicalRightRawInequality
                  hlam data hcard alpha k) ∧
            (alpha < mu 2 →
              ∀ k ∈ threeStepCompletionNeutralIndices data,
                FiveNodeCompletionCanonicalLeftRawInequality
                  hlam data hcard alpha k)
        refine ⟨?_, fun _ ↦ hleft⟩
        intro hcontra
        exact False.elim ((not_lt_of_ge halpha.le) hcontra)
      have hr :=
        fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_canonicalRawData_at_positiveOmega
          hlam hblock hnonzero data hcard hfactor hneutral hw₀Cluster
            hw₀pos hcanonicalFull
      exact hr (Or.inr hallRight) hw₀Cluster hw₀pos hz

/-- Existential five-node completion package in the exact form consumed by
the restart-three closure.  The neutral-free case is automatic; in the
nonempty-neutral case only the positive-omega transverse sign remains. -/
theorem threeStepCompletion_exists_factor_and_oneSidedRigidity_of_actualTransverseQ
    {lam : ι → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → ι → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (data : ThreeStepCompletionData lam y)
    (hcard : data.completion.card = 5)
    (htransverse :
      ∀ alpha : ℝ,
        threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
            Lagrange.nodal data.completion lam * (X - C alpha) →
          (threeStepCompletionNeutralIndices data).Nonempty →
            FiveNodeCompletionPivotSideTransverseNonnegativeAtPositiveOmega
              hlam data hcard alpha) :
    ∃ alpha : ℝ,
      threeStepCompletionPolynomial data.cEven data.cOdd data.energy =
          Lagrange.nodal data.completion lam * (X - C alpha) ∧
        FiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity
          hlam data hcard alpha := by
  obtain ⟨alpha, hfactor⟩ :=
    threeStepCompletionPolynomial_factor_of_card_five hlam data hcard
  refine ⟨alpha, hfactor, ?_⟩
  intro honeSided
  by_cases hneutral : (threeStepCompletionNeutralIndices data).Nonempty
  · exact
      (fiveNodeCompletionOneSidedNeutralPositiveOmegaRigidity_of_actualTransverseQ
        hlam hblock hnonzero data hcard hfactor hneutral
          (htransverse alpha hfactor hneutral)) honeSided
  · exact fiveNodeCompletionPositiveOmegaPivotRigidity_of_neutralFree
      hlam hblock hnonzero data hcard hneutral

end

end ProofProject
