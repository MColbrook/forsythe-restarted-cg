module

public import ProofProject.SixNodeSignedSourceRootOuterNormalCrossingColon
public import ProofProject.SixNodeSignedSourceReturnedNormalTwoFaceReturnRawCompletionSampling

@[expose] public section


/-!
# Sampling the raw root-increment colon on a positive pseudo-orbit

The normal-crossing colon is constructed at a fixed two-face base, in the
two raw signed-amplitude orderings.  This file supplies the coordinate-free
sampling identities needed to use it on an actual positive pseudo-orbit.
No coprimality or moving-normal inverse chart is used.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial

namespace SixNodePseudoOrbitFactorSequenceData

/-- The two actual endpoint weights of every canonical six-node block are
the labelled root gaps times their explicit endpoint-recovery units. -/
theorem endpointRecovery_actualWeight
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta : Fin 6}
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    w n gamma = sixNodeLowerRootGapWeight lam (rho n) *
        sixNodeExplicitLowerEndpointRecoveryUnit
          gamma lam (w n) (rho n) (sigma n) ∧
      w n beta = sixNodeUpperRootGapWeight lam (sigma n) *
        sixNodeExplicitUpperEndpointRecoveryUnit
          beta lam (w n) (rho n) (sigma n) := by
  have hfactor := data.explicitRecoveredQuadratic_factorization
    hord.injective n
  have hwpos : ∀ i, 0 < w n i := by
    intro i
    simpa [sixNodeCanonicalWeightOrbit] using
      (data.block n).weight_positive (0 : Fin 4) i
  have hdetW : (finiteMomentGram 3 lam (w n)).det ≠ 0 :=
    sixNode_finiteMomentGram_three_det_ne_zero hord.injective hwpos
  have henergyW : threeStepWeightEnergy lam (w n) ≠ 0 := by
    have henergyEq : (data.block n).phase0.energy =
        threeStepWeightEnergy lam (w n) := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (data.block n).phase0_canonical.energy_eq
    rw [← henergyEq]
    exact (data.block n).phase0.energy_ne
  have hcubic : ∀ i,
      (sixNodeCanonicalCubic lam (w n)).eval (lam i) ≠ 0 := by
    intro i
    have hcubicEq : (data.block n).phase0.cubic =
        sixNodeCanonicalCubic lam (w n) := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (data.block n).phase0_canonical.cubic_eq
    rw [← hcubicEq]
    have hnodal : sixNodeNodalWeight lam i ≠ 0 := by
      fin_cases i
      · exact (sixNodeNodalWeight_zero_neg hord).ne
      · exact (sixNodeNodalWeight_one_pos hord).ne'
      · exact (sixNodeNodalWeight_two_neg hord).ne
      · exact (sixNodeNodalWeight_three_pos hord).ne'
      · exact (sixNodeNodalWeight_four_neg hord).ne
      · exact (sixNodeNodalWeight_five_pos hord).ne'
    exact (data.block n).phaseZero_cubic_eval_node_ne_zero i
      hnodal
      ((data.block n).phaseZero_secondKind_eval_node_ne_zero
        hord (data.root0 n) i)
  exact ⟨
    weight_gamma_eq_lowerGap_mul_explicitEndpointRecoveryUnit
      hgamma hord.injective hdetW henergyW hfactor hcubic
        (data.root0 n).2.1,
    weight_beta_eq_upperGap_mul_explicitEndpointRecoveryUnit
      hbeta hord.injective hdetW henergyW hfactor hcubic
        (data.root0 n).2.2⟩

/-- On every positive pseudo-orbit block, the ordinary interior root
principals equal their endpoint-regularized formulas. -/
theorem rootPrincipalCoefficients_eq_regularized
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn) (n : ℕ) :
    sixNodeLowerRootPrincipalCoefficient lam (w n) (rho n) (sigma n) =
        sixNodeLowerRootRegularizedPrincipalCoefficient
          lam (w n) (rho n) (sigma n) ∧
      sixNodeUpperRootPrincipalCoefficient lam (w n) (rho n) (sigma n) =
        sixNodeUpperRootRegularizedPrincipalCoefficient
          lam (w n) (rho n) (sigma n) := by
  have henergyW : threeStepWeightEnergy lam (w n) ≠ 0 := by
    have heq : (data.block n).phase0.energy =
        threeStepWeightEnergy lam (w n) := by
      simpa [sixNodeCanonicalWeightOrbit] using
        (data.block n).phase0_canonical.energy_eq
    rw [← heq]
    exact (data.block n).phase0.energy_ne
  have hrs : rho n ≠ sigma n :=
    ((data.root0 n).2.1.2.trans
      (hord.2.2.1.trans (data.root0 n).2.2.1)).ne
  exact ⟨
    sixNodeLowerRootPrincipalCoefficient_eq_endpointRegularized
      henergyW hrs (sixNodeLowerRootGapWeight_pos (data.root0 n).2.1).ne',
    sixNodeUpperRootPrincipalCoefficient_eq_endpointRegularized
      henergyW hrs (sixNodeUpperRootGapWeight_pos (data.root0 n).2.2).ne'⟩

/-- The roots reconstructed from the lower-ordered direct raw source are
the two labelled current roots of the canonical block. -/
theorem sixNodeSignedEndpointLowerRaw_currentRoots_sourceOfWeight_eq
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i) (n : ℕ) :
    let p := sixNodeSignedEndpointLowerRawSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
        hbaseSum (w n) (hwSum n)
    sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack p) = rho n ∧
      sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
          (sixNodeSignedEndpointLowerRawColonPack p) = sigma n := by
  dsimp only
  let p := sixNodeSignedEndpointLowerRawSourceOfWeight
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
      hbaseSum (w n) (hwSum n)
  have hweight : sixNodeSignedEndpointWeight base gamma beta pivot
      (sixNodeSignedEndpointLowerRawColonPack p) = w n := by
    have h := sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum (hwSum n)
        (hwNonneg n gamma) (hwNonneg n beta)
    simpa only [p, sixNodeSignedEndpointLowerRawSourceOfWeight,
      sixNodeSignedEndpointLowerRawColonPack,
      sixNodeSignedEndpointParameterizedWeight] using h
  have hfactor := data.explicitRecoveredQuadratic_factorization
    hord.injective n
  have hrs : rho n < sigma n :=
    (data.root0 n).2.1.2.trans
      (hord.2.2.1.trans (data.root0 n).2.2.1)
  exact ⟨
    sixNodeSignedEndpointCurrentLowerRoot_eq_of_reconstruction
      hweight hfactor hrs,
    sixNodeSignedEndpointCurrentUpperRoot_eq_of_reconstruction
      hweight hfactor hrs⟩

/-- The same exact root reconstruction in the reflected upper raw order. -/
theorem sixNodeSignedEndpointUpperRaw_currentRoots_sourceOfWeight_eq
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i) (n : ℕ) :
    let p := sixNodeSignedEndpointUpperRawSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
        hbaseSum (w n) (hwSum n)
    sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack p) = rho n ∧
      sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
          (sixNodeSignedEndpointUpperRawColonPack p) = sigma n := by
  dsimp only
  let p := sixNodeSignedEndpointUpperRawSourceOfWeight
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
      hbaseSum (w n) (hwSum n)
  have hweight : sixNodeSignedEndpointWeight base gamma beta pivot
      (sixNodeSignedEndpointUpperRawColonPack p) = w n := by
    have h := sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum (hwSum n)
        (hwNonneg n gamma) (hwNonneg n beta)
    simpa only [p, sixNodeSignedEndpointUpperRawSourceOfWeight,
      sixNodeSignedEndpointUpperRawColonPack,
      sixNodeSignedEndpointParameterizedWeight] using h
  have hfactor := data.explicitRecoveredQuadratic_factorization
    hord.injective n
  have hrs : rho n < sigma n :=
    (data.root0 n).2.1.2.trans
      (hord.2.2.1.trans (data.root0 n).2.2.1)
  exact ⟨
    sixNodeSignedEndpointCurrentLowerRoot_eq_of_reconstruction
      hweight hfactor hrs,
    sixNodeSignedEndpointCurrentUpperRoot_eq_of_reconstruction
      hweight hfactor hrs⟩

/-- Convergence to a two-face weight forces the two labelled current roots
to converge to the corresponding omitted nodes.  This uses only the direct
raw reconstruction, so it is common to all gcd strata. -/
theorem currentRoots_tendsto_of_twoFace_weightTendsto
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto w atTop (nhds base)) :
    Tendsto rho atTop (nhds (lam gamma)) ∧
      Tendsto sigma atTop (nhds (lam beta)) := by
  let Raw :=
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let source : ℕ → Raw := fun n ↦
    sixNodeSignedEndpointLowerRawSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (w n) (hwSum n)
  have hsource : Tendsto source atTop (nhds 0) := by
    simpa only [source, Raw] using
      tendsto_sixNodeSignedEndpointLowerRawSourceOfWeight_zero
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hw
  let pack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    sixNodeSignedEndpointLowerRawColonPack
  have hpack : ContDiff ℝ ⊤ pack := by
    change ContDiff ℝ ⊤ (fun p : Raw ↦ (p.1.1, (p.1.2, p.2)))
    fun_prop
  have hpackZero : pack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
  have hlowerCont : ContinuousAt (fun p : Raw ↦
      sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
        (pack p)) 0 := by
    have hroot := contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
    rw [← hpackZero] at hroot
    exact (hroot.comp 0 hpack.contDiffAt).continuousAt
  have hupperCont : ContinuousAt (fun p : Raw ↦
      sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
        (pack p)) 0 := by
    have hroot := contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
    rw [← hpackZero] at hroot
    exact (hroot.comp 0 hpack.contDiffAt).continuousAt
  have hlowerZero := sixNodeSignedEndpointCurrentLowerRoot_origin
    (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
      horder
  have hupperZero := sixNodeSignedEndpointCurrentUpperRoot_origin
    (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
      horder
  have hlowerRaw : Tendsto (fun n ↦
      sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
        (pack (source n))) atTop (nhds (lam gamma)) := by
    have h := hlowerCont.tendsto.comp hsource
    simpa only [Function.comp_def, hpackZero, hlowerZero] using h
  have hupperRaw : Tendsto (fun n ↦
      sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
        (pack (source n))) atTop (nhds (lam beta)) := by
    have h := hupperCont.tendsto.comp hsource
    simpa only [Function.comp_def, hpackZero, hupperZero] using h
  have hroots (n : ℕ) :
      sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
            (pack (source n)) = rho n ∧
        sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
            (pack (source n)) = sigma n := by
    simpa only [pack, source, Raw] using
      data.sixNodeSignedEndpointLowerRaw_currentRoots_sourceOfWeight_eq
        hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg n
  exact ⟨
    hlowerRaw.congr' (Filter.Eventually.of_forall fun n ↦ (hroots n).1),
    hupperRaw.congr' (Filter.Eventually.of_forall fun n ↦ (hroots n).2)⟩

/-- At the direct lower raw source, the lower root-increment germ is
exactly the labelled lower current-to-return increment. -/
theorem sixNodeSignedEndpointLowerRootIncrement_rawSourceOfWeight_eq
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i) (n : ℕ) :
    sixNodeSignedEndpointLowerRootIncrement lam base gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack
          (sixNodeSignedEndpointLowerRawSourceOfWeight
            base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
              hbaseSum (w n) (hwSum n))) =
      rhoReturn n - rho n := by
  let p := sixNodeSignedEndpointLowerRawSourceOfWeight
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
      hbaseSum (w n) (hwSum n)
  have hweight : sixNodeSignedEndpointWeight base gamma beta pivot
      (sixNodeSignedEndpointLowerRawColonPack p) = w n := by
    have h := sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum (hwSum n)
        (hwNonneg n gamma) (hwNonneg n beta)
    simpa only [p, sixNodeSignedEndpointLowerRawSourceOfWeight,
      sixNodeSignedEndpointLowerRawColonPack,
      sixNodeSignedEndpointParameterizedWeight] using h
  have hfactor := data.explicitRecoveredQuadratic_factorization
    hord.injective n
  have hfactorReturn := data.explicitRecoveredQuadratic_return_factorization
    hord.injective n
  have hrs : rho n < sigma n :=
    (data.root0 n).2.1.2.trans
      (hord.2.2.1.trans (data.root0 n).2.2.1)
  have hrsReturn : rhoReturn n < sigmaReturn n :=
    (data.rootReturn n).2.1.2.trans
      (hord.2.2.1.trans (data.rootReturn n).2.2.1)
  have hrho := sixNodeSignedEndpointCurrentLowerRoot_eq_of_reconstruction
    hweight hfactor hrs
  have hrhoReturn :=
    sixNodeSignedEndpointReturnedLowerRoot_eq_of_reconstruction
      hweight hfactorReturn hrsReturn
  unfold sixNodeSignedEndpointLowerRootIncrement
  rw [hrho, hrhoReturn]

/-- Reflected exact raw-source upper root-increment identity. -/
theorem sixNodeSignedEndpointUpperRootIncrement_rawSourceOfWeight_eq
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i) (n : ℕ) :
    sixNodeSignedEndpointUpperRootIncrement lam base gamma beta pivot
        (sixNodeSignedEndpointUpperRawColonPack
          (sixNodeSignedEndpointUpperRawSourceOfWeight
            base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
              hbaseSum (w n) (hwSum n))) =
      sigmaReturn n - sigma n := by
  let p := sixNodeSignedEndpointUpperRawSourceOfWeight
    base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp
      hbaseSum (w n) (hwSum n)
  have hweight : sixNodeSignedEndpointWeight base gamma beta pivot
      (sixNodeSignedEndpointUpperRawColonPack p) = w n := by
    have h := sixNodeSignedEndpointParameterizedWeight_sourceOfWeight
      hbaseGamma hbaseBeta hgb hgp hbp hbaseSum (hwSum n)
        (hwNonneg n gamma) (hwNonneg n beta)
    simpa only [p, sixNodeSignedEndpointUpperRawSourceOfWeight,
      sixNodeSignedEndpointUpperRawColonPack,
      sixNodeSignedEndpointParameterizedWeight] using h
  have hfactor := data.explicitRecoveredQuadratic_factorization
    hord.injective n
  have hfactorReturn := data.explicitRecoveredQuadratic_return_factorization
    hord.injective n
  have hrs : rho n < sigma n :=
    (data.root0 n).2.1.2.trans
      (hord.2.2.1.trans (data.root0 n).2.2.1)
  have hrsReturn : rhoReturn n < sigmaReturn n :=
    (data.rootReturn n).2.1.2.trans
      (hord.2.2.1.trans (data.rootReturn n).2.2.1)
  have hsigma := sixNodeSignedEndpointCurrentUpperRoot_eq_of_reconstruction
    hweight hfactor hrs
  have hsigmaReturn :=
    sixNodeSignedEndpointReturnedUpperRoot_eq_of_reconstruction
      hweight hfactorReturn hrsReturn
  unfold sixNodeSignedEndpointUpperRootIncrement
  rw [hsigma, hsigmaReturn]

/-! ## Values of the recovered primary germs at the raw origin -/

/-- Multiplying the lower recovered-primary germ by its endpoint-recovery
unit restores the endpoint-regularized principal coefficient at the
two-face base. -/
theorem lowerRawRecoveryUnit_mul_recoveredPrimary_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    sixNodeSignedEndpointLowerRawRecoveryUnit
          lam base gamma beta pivot 0 *
        sixNodeSignedEndpointLowerRawRecoveredPrimary
          lam base gamma beta pivot 0 =
      sixNodeLowerRootRegularizedPrincipalCoefficient
        lam base (lam gamma) (lam beta) := by
  have hH : 0 < threeStepWeightEnergy lam base :=
    sixNode_twoFace_base_energy_pos hbaseGamma hbaseBeta
      hbaseRetained henergy
  have hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) :=
    sixNode_twoFace_base_cubicSigns hord hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hfixed
  have hunit : 0 < sixNodeExplicitLowerEndpointRecoveryUnit
      gamma lam base (lam gamma) (lam beta) :=
    sixNodeExplicitLowerEndpointRecoveryUnit_base_pos
      hord hgamma hbeta hH hP
  have hrho := sixNodeSignedEndpointCurrentLowerRoot_origin
    (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
      horder
  have hsigma := sixNodeSignedEndpointCurrentUpperRoot_origin
    (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
      horder
  unfold sixNodeSignedEndpointLowerRawRecoveredPrimary
    sixNodeSignedEndpointLowerRawRegularizedPrincipal
    sixNodeSignedEndpointLowerRawRecoveryUnit
  dsimp only [sixNodeSignedEndpointLowerRawColonPack]
  change
    sixNodeExplicitLowerEndpointRecoveryUnit gamma lam
          (sixNodeSignedEndpointWeight base gamma beta pivot
            (sixNodeSignedEndpointWeightChartOrigin gamma beta))
          (sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
            (sixNodeSignedEndpointWeightChartOrigin gamma beta))
          (sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
            (sixNodeSignedEndpointWeightChartOrigin gamma beta)) *
        (sixNodeLowerRootRegularizedPrincipalCoefficient lam
            (sixNodeSignedEndpointWeight base gamma beta pivot
              (sixNodeSignedEndpointWeightChartOrigin gamma beta))
            (sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
              (sixNodeSignedEndpointWeightChartOrigin gamma beta))
            (sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
              (sixNodeSignedEndpointWeightChartOrigin gamma beta)) /
          sixNodeExplicitLowerEndpointRecoveryUnit gamma lam
            (sixNodeSignedEndpointWeight base gamma beta pivot
              (sixNodeSignedEndpointWeightChartOrigin gamma beta))
            (sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
              (sixNodeSignedEndpointWeightChartOrigin gamma beta))
            (sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
              (sixNodeSignedEndpointWeightChartOrigin gamma beta))) = _
  rw [sixNodeSignedEndpointWeight_origin, hrho, hsigma]
  exact mul_div_cancel₀ _ hunit.ne'

/-- Reflected upper recovered-primary base identity. -/
theorem upperRawRecoveryUnit_mul_recoveredPrimary_zero
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hord : SixNodeStrictOrder lam)
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base)) :
    sixNodeSignedEndpointUpperRawRecoveryUnit
          lam base gamma beta pivot 0 *
        sixNodeSignedEndpointUpperRawRecoveredPrimary
          lam base gamma beta pivot 0 =
      sixNodeUpperRootRegularizedPrincipalCoefficient
        lam base (lam gamma) (lam beta) := by
  have hH : 0 < threeStepWeightEnergy lam base :=
    sixNode_twoFace_base_energy_pos hbaseGamma hbaseBeta
      hbaseRetained henergy
  have hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) :=
    sixNode_twoFace_base_cubicSigns hord hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hfixed
  have hunit : 0 < sixNodeExplicitUpperEndpointRecoveryUnit
      beta lam base (lam gamma) (lam beta) :=
    sixNodeExplicitUpperEndpointRecoveryUnit_base_pos
      hord hgamma hbeta hH hP
  have hrho := sixNodeSignedEndpointCurrentLowerRoot_origin
    (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
      horder
  have hsigma := sixNodeSignedEndpointCurrentUpperRoot_origin
    (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
      horder
  unfold sixNodeSignedEndpointUpperRawRecoveredPrimary
    sixNodeSignedEndpointUpperRawRegularizedPrincipal
    sixNodeSignedEndpointUpperRawRecoveryUnit
  dsimp only [sixNodeSignedEndpointUpperRawColonPack]
  change
    sixNodeExplicitUpperEndpointRecoveryUnit beta lam
          (sixNodeSignedEndpointWeight base gamma beta pivot
            (sixNodeSignedEndpointWeightChartOrigin gamma beta))
          (sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
            (sixNodeSignedEndpointWeightChartOrigin gamma beta))
          (sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
            (sixNodeSignedEndpointWeightChartOrigin gamma beta)) *
        (sixNodeUpperRootRegularizedPrincipalCoefficient lam
            (sixNodeSignedEndpointWeight base gamma beta pivot
              (sixNodeSignedEndpointWeightChartOrigin gamma beta))
            (sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
              (sixNodeSignedEndpointWeightChartOrigin gamma beta))
            (sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
              (sixNodeSignedEndpointWeightChartOrigin gamma beta)) /
          sixNodeExplicitUpperEndpointRecoveryUnit beta lam
            (sixNodeSignedEndpointWeight base gamma beta pivot
              (sixNodeSignedEndpointWeightChartOrigin gamma beta))
            (sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
              (sixNodeSignedEndpointWeightChartOrigin gamma beta))
            (sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
              (sixNodeSignedEndpointWeightChartOrigin gamma beta))) = _
  rw [sixNodeSignedEndpointWeight_origin, hrho, hsigma]
  exact mul_div_cancel₀ _ hunit.ne'

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
