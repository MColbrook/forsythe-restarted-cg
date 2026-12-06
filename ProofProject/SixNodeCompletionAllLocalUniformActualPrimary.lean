module

public import ProofProject.SixNodeCompletionCompactActualPrimaryUniformity
public import ProofProject.SixNodePositiveAllLocalUniformActualPrimary
public import ProofProject.SixNodeOneFaceRankTwoLocalUniformActualPrimary
public import ProofProject.SixNodeOneFaceQuadraticGcdLocalUniformActualPrimary
public import ProofProject.SixNodeOneFaceSelfDualLocalUniformActualPrimary
public import ProofProject.SixNodeTwoFaceRankTwoLocalUniformActualPrimary
public import ProofProject.SixNodeTwoFaceQuadraticGcdLocalUniformActualPrimary
public import ProofProject.SixNodeTwoFaceSelfDualLocalUniformActualPrimary
public import ProofProject.SixNodeCompletionClusterFixedPairRegularity
public import ProofProject.SixNodeQuadraticGcdTwoFaceReturnCompletionProvider
public import ProofProject.SixNodeCompletionLimitSigns
public import ProofProject.SixNodeCubicGcdTrichotomy
public import ProofProject.SixNodeTwoFaceCubicGcdHorizontalFaceMembership

@[expose] public section


/-!
# Completion-wide locally uniform actual-primary closure

This module patches the positive, one-face, and two-face signed charts over
the compact cluster set of a six-node completion orbit.  The local chart at
each centre may depend on its factor-allocation stratum; compactness is used
only afterwards to select one transverse bound before any subsequence.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 48000000

variable {iota : Type*} [Fintype iota] [DecidableEq iota]

/-- Common result of every local actual-primary chart. -/
def SixNodeCompletionLocalUniformActualPrimaryChart
    {lam center : Fin 6 → ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) : Prop :=
  ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ center ∈ U ∧
    ∃ crossBound : ℝ, 0 ≤ crossBound ∧
      ∀ (phi : ℕ → ℕ) (target : Fin 6 → ℝ),
        (∑ i : Fin 6, target i = 1) →
        (∀ i, 0 ≤ target i) →
        ((finiteMomentGram 3 lam target).det ≠ 0) →
        (threeStepWeightEnergy lam target ≠ 0) →
        ((finiteMomentGram 3 lam
            (threeStepWeightMap lam target)).det ≠ 0) →
        (threeStepWeightEnergy lam
            (threeStepWeightMap lam target) ≠ 0) →
        (sixNodeCanonicalCubic lam target *
            sixNodeCanonicalCubic lam (threeStepWeightMap lam target) =
          sixNodeNodalPolynomial lam +
            C (threeStepWeightEnergy lam target)) →
        (∀ n, ∑ i : Fin 6, w n i = 1) →
        (∀ n i, 0 ≤ w n i) →
        Tendsto (fun n ↦ w (phi n)) atTop (nhds target) →
        target ∈ U →
        Nonempty (SixNodeActualPrimarySubsequenceWitnessData
          data phi crossBound)

namespace SixNodePseudoOrbitFactorSequenceData

/-- Every positive completion cluster has a locally uniform chart, including
coprime, linear-GCD, quadratic-GCD, and self-dual factor allocations. -/
theorem exists_completion_positive_localUniform_actualPrimary_chart
    {lam center : Fin 6 → ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder lam)
    {P Q : Polynomial ℝ} {H : ℝ}
    (cluster : SixNodeCompletionClusterFixedPairData
      lam center P Q H)
    (hpositive : ∀ i, center i ≠ 0) :
    SixNodeCompletionLocalUniformActualPrimaryChart
      (center := center) data := by
  have hcenterPos : ∀ i, 0 < center i := by
    intro i
    exact lt_of_le_of_ne (cluster.weight_nonneg i)
      (Ne.symm (hpositive i))
  have hlower : cluster.lowerRoot ∈ Ioo (lam 1) (lam 2) := by
    have hneLeft : cluster.lowerRoot ≠ lam 1 := by
      intro heq
      exact hpositive 1 ((cluster.zero_iff 1).2 (Or.inl heq.symm))
    have hneRight : cluster.lowerRoot ≠ lam 2 := by
      intro heq
      exact hpositive 2 ((cluster.zero_iff 2).2 (Or.inl heq.symm))
    exact ⟨lt_of_le_of_ne cluster.lowerRoot_mem.1 hneLeft.symm,
      lt_of_le_of_ne cluster.lowerRoot_mem.2 hneRight⟩
  have hupper : cluster.upperRoot ∈ Ioo (lam 3) (lam 4) := by
    have hneLeft : cluster.upperRoot ≠ lam 3 := by
      intro heq
      exact hpositive 3 ((cluster.zero_iff 3).2 (Or.inr heq.symm))
    have hneRight : cluster.upperRoot ≠ lam 4 := by
      intro heq
      exact hpositive 4 ((cluster.zero_iff 4).2 (Or.inr heq.symm))
    exact ⟨lt_of_le_of_ne cluster.upperRoot_mem.1 hneLeft.symm,
      lt_of_le_of_ne cluster.upperRoot_mem.2 hneRight⟩
  let P₀ := sixNodeCanonicalCubic lam center
  let Q₀ := sixNodeCanonicalCubic lam (threeStepWeightMap lam center)
  have hP : P₀.IsMonicOfDegree 3 :=
    sixNodeCanonicalCubic_isMonicOfDegree lam center
  have hQ : Q₀.IsMonicOfDegree 3 :=
    sixNodeCanonicalCubic_isMonicOfDegree lam
      (threeStepWeightMap lam center)
  have adaptPositive
      (hchart : ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ center ∈ U ∧
        ∃ crossBound : ℝ, 0 ≤ crossBound ∧
          ∀ (phi : ℕ → ℕ) (target : Fin 6 → ℝ),
            (∑ i : Fin 6, target i = 1) →
            (sixNodeCanonicalCubic lam target *
                sixNodeCanonicalCubic lam (threeStepWeightMap lam target) =
              sixNodeNodalPolynomial lam +
                C (threeStepWeightEnergy lam target)) →
            (∀ n, ∑ i : Fin 6, w n i = 1) →
            Tendsto (fun n ↦ w (phi n)) atTop (nhds target) →
            target ∈ U →
            Nonempty (SixNodeActualPrimarySubsequenceWitnessData
              data phi crossBound)) :
      SixNodeCompletionLocalUniformActualPrimaryChart
        (center := center) data := by
    obtain ⟨U, hU, hcU, C₀, hC₀, hlocal⟩ := hchart
    refine ⟨U, hU, hcU, C₀, hC₀, ?_⟩
    intro phi target hsum _hnonneg _hdet _henergy _hdetNext
      _henergyNext hfixed hwsum _hwnonneg ht htarget
    exact hlocal phi target hsum hfixed hwsum ht htarget
  by_cases hself : P₀ = Q₀
  · have hPsign : SixNodeFixedSheetCubicSigns lam P₀ :=
      (sixNodeCanonicalFixedSheet_cubicSigns
        hord hcenterPos cluster.fixedSheet).1
    obtain ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, split, hPzero⟩ :=
      exists_sixNodeCubicGcdSplitRootData_of_positiveSelfDualFixedSheet
        hord hcenterPos cluster.fixedSheet hself.symm hPsign
    have hr₀r₁lt : r₀ < r₁ :=
      hr₀.2.trans (hord.2.1.trans hr₁.1)
    have hr₁r₂lt : r₁ < r₂ :=
      hr₁.2.trans (hord.2.2.2.1.trans hr₂.1)
    apply adaptPositive
    exact data.exists_positive_selfDual_localUniform_actualPrimary_neighborhood
      split hord hcenterPos cluster.weight_sum cluster.fixedSheet hself.symm
        cluster.recovered_eq hlower hupper
          (ne_of_lt hr₀r₁lt)
          (ne_of_lt (hr₀r₁lt.trans hr₁r₂lt))
          (ne_of_lt hr₁r₂lt) hPzero
  · rcases monicCubic_coprime_or_linearGcd_or_quadraticGcd
        hP hQ hself with hcoprime | hlinear | hquadratic
    · have hNrank : Module.finrank ℝ
          (LinearMap.range
            (sixNodeCubicFactorizationNormalMap P₀ Q₀)) = 2 :=
        finrank_range_sixNodeCubicFactorizationNormalMap_of_coprime
          hP hQ hcoprime
      apply adaptPositive
      exact data.exists_positive_rankTwo_localUniform_actualPrimary_neighborhood
        hord hcenterPos cluster.weight_sum cluster.fixedSheet
          cluster.recovered_eq hlower hupper hNrank
    · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hAB⟩ := hlinear
      have hNrank : Module.finrank ℝ
          (LinearMap.range
            (sixNodeCubicFactorizationNormalMap P₀ Q₀)) = 2 :=
        finrank_range_sixNodeCubicFactorizationNormalMap_of_linear_gcd
          hP hG hA hB hPA hQB hAB
      apply adaptPositive
      exact data.exists_positive_rankTwo_localUniform_actualPrimary_neighborhood
        hord hcenterPos cluster.weight_sum cluster.fixedSheet
          cluster.recovered_eq hlower hupper hNrank
    · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hAB⟩ := hquadratic
      apply adaptPositive
      exact data.exists_positive_quadraticGcd_localUniform_actualPrimary_neighborhood
        hord hcenterPos cluster.weight_sum cluster.fixedSheet
          cluster.recovered_eq hlower hupper hG hA hB hPA hQB hAB

/-- Every completion cluster with exactly one zero weight has a locally
uniform actual-primary chart.  The proof retains the lower/upper face
orientation before splitting the two canonical cubics by their GCD. -/
theorem exists_completion_oneFace_localUniform_actualPrimary_chart
    {lam center : Fin 6 → ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder lam)
    {P Q : Polynomial ℝ} {H : ℝ}
    (cluster : SixNodeCompletionClusterFixedPairData
      lam center P Q H)
    (henergyPos : 0 < threeStepWeightEnergy lam center)
    (hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam center))
    (hunique : ∃! alpha : Fin 6, center alpha = 0) :
    SixNodeCompletionLocalUniformActualPrimaryChart
      (center := center) data := by
  rcases hunique with ⟨zeroIndex, hzeroIndex, hzeroUnique⟩
  have hretained {alpha : Fin 6} (hcenterAlpha : center alpha = 0) :
      ∀ i, i ≠ alpha → 0 < center i := by
    intro i hia
    apply lt_of_le_of_ne (cluster.weight_nonneg i)
    intro hzero
    apply hia
    exact (hzeroUnique i hzero.symm).trans
      (hzeroUnique alpha hcenterAlpha).symm
  have hrs : cluster.lowerRoot < cluster.upperRoot :=
    cluster.lowerRoot_mem.2.trans_lt
      (hord.2.2.1.trans_le cluster.upperRoot_mem.1)
  let P₀ := sixNodeCanonicalCubic lam center
  let Q₀ := sixNodeCanonicalCubic lam (threeStepWeightMap lam center)
  have hP : P₀.IsMonicOfDegree 3 :=
    sixNodeCanonicalCubic_isMonicOfDegree lam center
  have hQ : Q₀.IsMonicOfDegree 3 :=
    sixNodeCanonicalCubic_isMonicOfDegree lam
      (threeStepWeightMap lam center)
  have closeLowerAt {alpha : Fin 6}
      (halpha : alpha = 1 ∨ alpha = 2)
      (hcenterAlpha : center alpha = 0)
      (hlower : cluster.lowerRoot = lam alpha)
      (hupper : cluster.upperRoot ∈ Ioo (lam 3) (lam 4))
      (hap : alpha ≠ (0 : Fin 6)) :
      SixNodeCompletionLocalUniformActualPrimaryChart
        (center := center) data := by
    by_cases hself : P₀ = Q₀
    · obtain ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, split, hPzero⟩ :=
        exists_sixNodeCubicGcdSplitRootData_of_selfDualFixedSheet
          hord henergyPos cluster.fixedSheet hself.symm hPsign
      have hr₀r₁lt : r₀ < r₁ :=
        hr₀.2.trans (hord.2.1.trans hr₁.1)
      have hr₁r₂lt : r₁ < r₂ :=
        hr₁.2.trans (hord.2.2.2.1.trans hr₂.1)
      exact data.exists_oneFaceLowerDeleted_selfDual_localUniform_actualPrimary_neighborhood
        proved_analyticFourLineHorizontalReducedFaceDivisionLaw split hord
          halpha hap hcenterAlpha (hretained hcenterAlpha)
            cluster.weight_sum cluster.det_ne henergyPos cluster.next_det_ne
              cluster.next_energy_pos.ne' cluster.fixedSheet hPsign
                (by simpa only [hlower] using cluster.recovered_eq)
                (by simpa only [hlower] using hrs) hupper hPzero
                  hself.symm (ne_of_lt hr₀r₁lt)
                    (ne_of_lt (hr₀r₁lt.trans hr₁r₂lt))
                      (ne_of_lt hr₁r₂lt)
    · rcases monicCubic_coprime_or_linearGcd_or_quadraticGcd
          hP hQ hself with hcoprime | hlinear | hquadratic
      · have hNrank : Module.finrank ℝ
            (LinearMap.range
              (sixNodeCubicFactorizationNormalMap P₀ Q₀)) = 2 :=
          finrank_range_sixNodeCubicFactorizationNormalMap_of_coprime
            hP hQ hcoprime
        obtain ⟨rankTwo⟩ :=
          nonempty_sixNodeOneFaceMovingNormalPairSubmersionData_of_factorizationNormalRankTwo
            hord.injective hap hcenterAlpha cluster.weight_sum cluster.det_ne
              henergyPos.ne' cluster.next_det_ne
                cluster.next_energy_pos.ne' cluster.fixedSheet
                  cluster.recovered_eq hrs hNrank
        exact data.exists_oneFaceLowerDeleted_rankTwo_localUniform_actualPrimary_neighborhood
          hord halpha hap hcenterAlpha (hretained hcenterAlpha)
            cluster.weight_sum cluster.det_ne henergyPos cluster.next_det_ne
              cluster.next_energy_pos.ne' cluster.fixedSheet hPsign
                (by simpa only [hlower] using cluster.recovered_eq)
                  (by simpa only [hlower] using hrs) hupper rankTwo
      · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hAB⟩ := hlinear
        have hNrank : Module.finrank ℝ
            (LinearMap.range
              (sixNodeCubicFactorizationNormalMap P₀ Q₀)) = 2 :=
          finrank_range_sixNodeCubicFactorizationNormalMap_of_linear_gcd
            hP hG hA hB hPA hQB hAB
        obtain ⟨rankTwo⟩ :=
          nonempty_sixNodeOneFaceMovingNormalPairSubmersionData_of_factorizationNormalRankTwo
            hord.injective hap hcenterAlpha cluster.weight_sum cluster.det_ne
              henergyPos.ne' cluster.next_det_ne
                cluster.next_energy_pos.ne' cluster.fixedSheet
                  cluster.recovered_eq hrs hNrank
        exact data.exists_oneFaceLowerDeleted_rankTwo_localUniform_actualPrimary_neighborhood
          hord halpha hap hcenterAlpha (hretained hcenterAlpha)
            cluster.weight_sum cluster.det_ne henergyPos cluster.next_det_ne
              cluster.next_energy_pos.ne' cluster.fixedSheet hPsign
                (by simpa only [hlower] using cluster.recovered_eq)
                  (by simpa only [hlower] using hrs) hupper rankTwo
      · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hAB⟩ := hquadratic
        exact data.exists_oneFaceLowerDeleted_quadraticGcd_localUniform_actualPrimary_neighborhood
          hord halpha hap hcenterAlpha (hretained hcenterAlpha)
            cluster.weight_sum cluster.det_ne henergyPos cluster.next_det_ne
              cluster.next_energy_pos.ne' cluster.fixedSheet hPsign
                (by simpa only [hlower] using cluster.recovered_eq)
                  (by simpa only [hlower] using hrs) hupper
                    hG hA hB hPA hQB hAB
  have closeUpperAt {alpha : Fin 6}
      (halpha : alpha = 3 ∨ alpha = 4)
      (hcenterAlpha : center alpha = 0)
      (hlower : cluster.lowerRoot ∈ Ioo (lam 1) (lam 2))
      (hupper : cluster.upperRoot = lam alpha)
      (hap : alpha ≠ (0 : Fin 6)) :
      SixNodeCompletionLocalUniformActualPrimaryChart
        (center := center) data := by
    by_cases hself : P₀ = Q₀
    · obtain ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, split, hPzero⟩ :=
        exists_sixNodeCubicGcdSplitRootData_of_selfDualFixedSheet
          hord henergyPos cluster.fixedSheet hself.symm hPsign
      have hr₀r₁lt : r₀ < r₁ :=
        hr₀.2.trans (hord.2.1.trans hr₁.1)
      have hr₁r₂lt : r₁ < r₂ :=
        hr₁.2.trans (hord.2.2.2.1.trans hr₂.1)
      exact data.exists_oneFaceUpperDeleted_selfDual_localUniform_actualPrimary_neighborhood
        proved_analyticFourLineHorizontalReducedFaceDivisionLaw split hord
          halpha hap hcenterAlpha (hretained hcenterAlpha)
            cluster.weight_sum cluster.det_ne henergyPos cluster.next_det_ne
              cluster.next_energy_pos.ne' cluster.fixedSheet hPsign
                (by simpa only [hupper] using cluster.recovered_eq)
                (by simpa only [hupper] using hrs) hlower hPzero
                  hself.symm (ne_of_lt hr₀r₁lt)
                    (ne_of_lt (hr₀r₁lt.trans hr₁r₂lt))
                      (ne_of_lt hr₁r₂lt)
    · rcases monicCubic_coprime_or_linearGcd_or_quadraticGcd
          hP hQ hself with hcoprime | hlinear | hquadratic
      · have hNrank : Module.finrank ℝ
            (LinearMap.range
              (sixNodeCubicFactorizationNormalMap P₀ Q₀)) = 2 :=
          finrank_range_sixNodeCubicFactorizationNormalMap_of_coprime
            hP hQ hcoprime
        obtain ⟨rankTwo⟩ :=
          nonempty_sixNodeOneFaceMovingNormalPairSubmersionData_of_factorizationNormalRankTwo
            hord.injective hap hcenterAlpha cluster.weight_sum cluster.det_ne
              henergyPos.ne' cluster.next_det_ne
                cluster.next_energy_pos.ne' cluster.fixedSheet
                  cluster.recovered_eq hrs hNrank
        exact data.exists_oneFaceUpperDeleted_rankTwo_localUniform_actualPrimary_neighborhood
          hord halpha hap hcenterAlpha (hretained hcenterAlpha)
            cluster.weight_sum cluster.det_ne henergyPos cluster.next_det_ne
              cluster.next_energy_pos.ne' cluster.fixedSheet hPsign
                (by simpa only [hupper] using cluster.recovered_eq)
                  (by simpa only [hupper] using hrs) hlower rankTwo
      · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hAB⟩ := hlinear
        have hNrank : Module.finrank ℝ
            (LinearMap.range
              (sixNodeCubicFactorizationNormalMap P₀ Q₀)) = 2 :=
          finrank_range_sixNodeCubicFactorizationNormalMap_of_linear_gcd
            hP hG hA hB hPA hQB hAB
        obtain ⟨rankTwo⟩ :=
          nonempty_sixNodeOneFaceMovingNormalPairSubmersionData_of_factorizationNormalRankTwo
            hord.injective hap hcenterAlpha cluster.weight_sum cluster.det_ne
              henergyPos.ne' cluster.next_det_ne
                cluster.next_energy_pos.ne' cluster.fixedSheet
                  cluster.recovered_eq hrs hNrank
        exact data.exists_oneFaceUpperDeleted_rankTwo_localUniform_actualPrimary_neighborhood
          hord halpha hap hcenterAlpha (hretained hcenterAlpha)
            cluster.weight_sum cluster.det_ne henergyPos cluster.next_det_ne
              cluster.next_energy_pos.ne' cluster.fixedSheet hPsign
                (by simpa only [hupper] using cluster.recovered_eq)
                  (by simpa only [hupper] using hrs) hlower rankTwo
      · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hAB⟩ := hquadratic
        exact data.exists_oneFaceUpperDeleted_quadraticGcd_localUniform_actualPrimary_neighborhood
          hord halpha hap hcenterAlpha (hretained hcenterAlpha)
            cluster.weight_sum cluster.det_ne henergyPos cluster.next_det_ne
              cluster.next_energy_pos.ne' cluster.fixedSheet hPsign
                (by simpa only [hupper] using cluster.recovered_eq)
                  (by simpa only [hupper] using hrs) hlower
                    hG hA hB hPA hQB hAB
  rcases cluster.uniqueZero_face_dichotomy hord
      ⟨zeroIndex, hzeroIndex, hzeroUnique⟩ with
      hlowerDeleted | hupperDeleted
  · rcases hlowerDeleted.1 with hlower1 | hlower2
    · exact closeLowerAt (Or.inl rfl)
        ((cluster.zero_iff 1).2 (Or.inl hlower1.symm)) hlower1
          hlowerDeleted.2 (by decide)
    · exact closeLowerAt (Or.inr rfl)
        ((cluster.zero_iff 2).2 (Or.inl hlower2.symm)) hlower2
          hlowerDeleted.2 (by decide)
  · rcases hupperDeleted.2 with hupper3 | hupper4
    · exact closeUpperAt (Or.inl rfl)
        ((cluster.zero_iff 3).2 (Or.inr hupper3.symm))
          hupperDeleted.1 hupper3 (by decide)
    · exact closeUpperAt (Or.inr rfl)
        ((cluster.zero_iff 4).2 (Or.inr hupper4.symm))
          hupperDeleted.1 hupper4 (by decide)

/-- Every completion cluster with two distinct zero weights has a locally
uniform actual-primary chart.  The endpoint package canonically orients the
lower and upper deleted coordinates, after which the cubic GCD trichotomy
exhausts the rank-two, quadratic-GCD, and self-dual strata. -/
theorem exists_completion_twoFace_localUniform_actualPrimary_chart
    {lam center : Fin 6 → ℝ}
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hord : SixNodeStrictOrder lam)
    {P Q : Polynomial ℝ} {H : ℝ}
    (cluster : SixNodeCompletionClusterFixedPairData
      lam center P Q H)
    (henergyPos : 0 < threeStepWeightEnergy lam center)
    (hPsign : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam center))
    (htwo : ∃ gamma beta : Fin 6,
      gamma ≠ beta ∧ center gamma = 0 ∧ center beta = 0) :
    SixNodeCompletionLocalUniformActualPrimaryChart
      (center := center) data := by
  obtain ⟨endpoints⟩ := cluster.nonempty_twoFaceEndpointData hord htwo
  let P₀ := sixNodeCanonicalCubic lam center
  let Q₀ := sixNodeCanonicalCubic lam (threeStepWeightMap lam center)
  have hP : P₀.IsMonicOfDegree 3 :=
    sixNodeCanonicalCubic_isMonicOfDegree lam center
  have hQ : Q₀.IsMonicOfDegree 3 :=
    sixNodeCanonicalCubic_isMonicOfDegree lam
      (threeStepWeightMap lam center)
  by_cases hself : P₀ = Q₀
  · obtain ⟨r₀, hr₀, r₁, hr₁, r₂, hr₂, split, hPzero⟩ :=
      exists_sixNodeCubicGcdSplitRootData_of_selfDualFixedSheet
        hord henergyPos cluster.fixedSheet hself.symm hPsign
    have hr₀r₁lt : r₀ < r₁ :=
      hr₀.2.trans (hord.2.1.trans hr₁.1)
    have hr₁r₂lt : r₁ < r₂ :=
      hr₁.2.trans (hord.2.2.2.1.trans hr₂.1)
    exact data.exists_twoFaceSelfDualCubicGcd_localUniform_actualPrimary_neighborhood
      split hord endpoints.gamma_lower endpoints.beta_upper
        endpoints.gamma_ne_beta endpoints.gamma_ne_pivot
          endpoints.beta_ne_pivot endpoints.order endpoints.base_gamma
            endpoints.base_beta endpoints.base_retained cluster.weight_sum
              cluster.det_ne henergyPos.ne' cluster.next_det_ne
                cluster.next_energy_pos.ne' cluster.fixedSheet hself.symm
                  (ne_of_lt hr₀r₁lt)
                    (ne_of_lt (hr₀r₁lt.trans hr₁r₂lt))
                      (ne_of_lt hr₁r₂lt) hPzero
  · rcases monicCubic_coprime_or_linearGcd_or_quadraticGcd
        hP hQ hself with hcoprime | hlinear | hquadratic
    · have hNrank : Module.finrank ℝ
          (LinearMap.range
            (sixNodeCubicFactorizationNormalMap P₀ Q₀)) = 2 :=
        finrank_range_sixNodeCubicFactorizationNormalMap_of_coprime
          hP hQ hcoprime
      exact data.exists_twoFaceRankTwo_localUniform_actualPrimary_neighborhood
        hord endpoints.gamma_lower endpoints.beta_upper
          endpoints.gamma_ne_beta endpoints.gamma_ne_pivot
            endpoints.beta_ne_pivot endpoints.order endpoints.base_gamma
              endpoints.base_beta endpoints.base_retained cluster.det_ne
                henergyPos.ne' cluster.next_det_ne
                  cluster.next_energy_pos.ne' cluster.weight_sum
                    cluster.fixedSheet hNrank
    · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hAB⟩ := hlinear
      have hNrank : Module.finrank ℝ
          (LinearMap.range
            (sixNodeCubicFactorizationNormalMap P₀ Q₀)) = 2 :=
        finrank_range_sixNodeCubicFactorizationNormalMap_of_linear_gcd
          hP hG hA hB hPA hQB hAB
      exact data.exists_twoFaceRankTwo_localUniform_actualPrimary_neighborhood
        hord endpoints.gamma_lower endpoints.beta_upper
          endpoints.gamma_ne_beta endpoints.gamma_ne_pivot
            endpoints.beta_ne_pivot endpoints.order endpoints.base_gamma
              endpoints.base_beta endpoints.base_retained cluster.det_ne
                henergyPos.ne' cluster.next_det_ne
                  cluster.next_energy_pos.ne' cluster.weight_sum
                    cluster.fixedSheet hNrank
    · obtain ⟨G, A, B, hG, hA, hB, hPA, hQB, hAB⟩ := hquadratic
      exact data.exists_twoFaceQuadraticGcd_localUniform_actualPrimary_neighborhood
        hord endpoints.gamma_lower endpoints.beta_upper
          endpoints.gamma_ne_beta endpoints.gamma_ne_pivot
            endpoints.beta_ne_pivot endpoints.order endpoints.base_gamma
              endpoints.base_beta endpoints.base_retained cluster.weight_sum
                cluster.det_ne henergyPos.ne' cluster.next_det_ne
                  cluster.next_energy_pos.ne' cluster.fixedSheet
                    hG hA hB hPA hQB hAB

end SixNodePseudoOrbitFactorSequenceData

/-- The positive, one-face, and two-face charts patch over the compact
cluster set of every shifted completion sequence. -/
theorem sixNodeCompletion_locallyUniformActualPrimarySubsequenceProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) :
    SixNodeCompletionLocallyUniformActualPrimarySubsequenceProvider
      hlam completion hcard := by
  classical
  intro N rho sigma rhoReturn sigmaReturn data
  let mu : Fin 6 → ℝ :=
    orderedCompletionSpectrum hlam completion hcard
  let wtail : ℕ → Fin 6 → ℝ := fun n ↦
    orderedCompletionRetraction hlam completion hcard (N + n)
  let K : Set (Fin 6 → ℝ) :=
    {v | MapClusterPt v atTop wtail}
  have hKclosed : IsClosed K := by
    change IsClosed {v | ClusterPt v (Filter.map wtail atTop)}
    exact isClosed_setOfPred_clusterPt
  have hKcompact : IsCompact K := by
    apply (isCompact_stdSimplex ℝ (Fin 6)).of_isClosed_subset hKclosed
    intro v hv
    apply (isClosed_stdSimplex ℝ (Fin 6)).mem_of_mapClusterPt hv
    exact Filter.Eventually.of_forall fun n ↦
      completionFactorWeight_mem_stdSimplex data n
  have hlimitMem : ∀ (phi : ℕ → ℕ) (base : Fin 6 → ℝ),
      StrictMono phi →
      Tendsto (fun n ↦ orderedCompletionRetraction
        hlam completion hcard (N + phi n)) atTop (nhds base) →
      base ∈ K := by
    intro phi base hphi hbase
    change MapClusterPt base atTop wtail
    exact hbase.mapClusterPt.of_comp hphi.tendsto_atTop
  refine ⟨K, hKcompact, hlimitMem, ?_⟩
  intro center
  have hshift : Tendsto (fun n : ℕ ↦ N + n) atTop atTop := by
    simpa only [Nat.add_comm] using tendsto_add_atTop_nat N
  have hcenterOriginal : MapClusterPt center.1 atTop
      (orderedCompletionRetraction hlam completion hcard) := by
    have hcenterTail : MapClusterPt center.1 atTop wtail := center.2
    exact hcenterTail.of_comp hshift
  obtain ⟨cluster⟩ := sixNodeCompletion_cluster_fixedPairRegularData
    hlam hblock hnonzero completion hcard hcenterOriginal
  have hmono := orderedCompletionSpectrum_strictMono
    hlam completion hcard
  have hord : SixNodeStrictOrder mu :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide),
      hmono (by decide), hmono (by decide)⟩
  have henergyPos :
      0 < threeStepWeightEnergy mu center.1 := by
    rw [cluster.energy_eq]
    exact completion.energy_pos
  have hPsign : SixNodeFixedSheetCubicSigns mu
      (sixNodeCanonicalCubic mu center.1) := by
    rw [cluster.cubic_eq]
    exact completion.ordered_sixNode_limit_fixedSheetSigns
      hlam hblock hnonzero hcard
  have hchart : SixNodeCompletionLocalUniformActualPrimaryChart
      (center := center.1) data := by
    by_cases hpositive : ∀ i, center.1 i ≠ 0
    · exact data.exists_completion_positive_localUniform_actualPrimary_chart
        hord cluster hpositive
    · obtain ⟨alpha, halpha⟩ := not_forall.mp hpositive
      have hzero : center.1 alpha = 0 := not_ne_iff.mp halpha
      by_cases htwo : ∃ gamma beta : Fin 6,
          gamma ≠ beta ∧ center.1 gamma = 0 ∧ center.1 beta = 0
      · exact data.exists_completion_twoFace_localUniform_actualPrimary_chart
          hord cluster henergyPos hPsign htwo
      · have hunique : ∃! i : Fin 6, center.1 i = 0 := by
          refine ⟨alpha, hzero, ?_⟩
          intro beta hbeta
          by_contra hne
          exact htwo ⟨alpha, beta, Ne.symm hne, hzero, hbeta⟩
        exact data.exists_completion_oneFace_localUniform_actualPrimary_chart
          hord cluster henergyPos hPsign hunique
  obtain ⟨U, hUopen, hcenterU, crossBound, hcrossBound, hlocal⟩ :=
    hchart
  refine ⟨U, hUopen, hcenterU, crossBound, hcrossBound, ?_⟩
  intro phi base hphi hbase hbaseU
  have hbaseTail : MapClusterPt base atTop wtail :=
    hbase.mapClusterPt.of_comp hphi.tendsto_atTop
  have hbaseOriginal : MapClusterPt base atTop
      (orderedCompletionRetraction hlam completion hcard) :=
    hbaseTail.of_comp hshift
  obtain ⟨targetCluster⟩ := sixNodeCompletion_cluster_fixedPairRegularData
    hlam hblock hnonzero completion hcard hbaseOriginal
  have hwSimplex (n : ℕ) : wtail n ∈ stdSimplex ℝ (Fin 6) :=
    completionFactorWeight_mem_stdSimplex data n
  apply hlocal phi base targetCluster.weight_sum targetCluster.weight_nonneg
    targetCluster.det_ne
  · rw [targetCluster.energy_eq]
    exact completion.energy_pos.ne'
  · exact targetCluster.next_det_ne
  · exact targetCluster.next_energy_pos.ne'
  · exact targetCluster.fixedSheet
  · exact fun n ↦ (hwSimplex n).2
  · exact fun n i ↦ (hwSimplex n).1 i
  · simpa only [wtail] using hbase
  · exact hbaseU

/-- Consequently one transverse bound can be selected before choosing any
convergent completion subsequence. -/
theorem sixNodeCompletion_uniformlyBoundedActualPrimarySubsequenceProvider
    {lam : iota → ℝ} (hlam : Function.Injective lam)
    {y : ℕ → iota → ℝ}
    (hblock : ∀ n, IsThreeStepSpectralBlock lam (y n) (y (n + 1)))
    (hnonzero : ∀ n i, y n i ≠ 0)
    (completion : ThreeStepCompletionData lam y)
    (hcard : completion.completion.card = 6) :
    SixNodeCompletionUniformlyBoundedActualPrimarySubsequenceProvider
      hlam completion hcard :=
  SixNodeCompletionLocallyUniformActualPrimarySubsequenceProvider.toUniformlyBoundedProvider
    (sixNodeCompletion_locallyUniformActualPrimarySubsequenceProvider
      hlam hblock hnonzero completion hcard)

end


end ProofProject
