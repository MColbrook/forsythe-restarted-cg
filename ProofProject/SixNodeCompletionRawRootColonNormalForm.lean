module

public import ProofProject.SixNodeCompletionRawRootColonSampling
public import ProofProject.SixNodeCompletionEventualActualScalarColon

@[expose] public section


/-!
# Eventual scalar root normal form from raw normal crossings

This specializes the paired raw
normal-crossing colon. It samples the two germs on direct square-root
sources, converts amplitude squares to the two physical endpoint gaps, and
tracks the ordinary interior principal coefficients.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial

namespace SixNodePseudoOrbitFactorSequenceData

set_option maxHeartbeats 12000000

/-- A paired raw normal-crossing colon at a two-face cluster gives exact
eventual scalar colon equations on every positive pseudo-orbit converging to
that cluster.  Its two sampled primary coefficients track the ordinary
interior principals, and its transverse coefficients are eventually
uniformly bounded. -/
theorem
    exists_eventually_scalarColonEquations_with_actualPrimaryTendsto_of_rawColonNormalForms
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (lowerA lowerB upperA upperB :
      ((sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) → ℝ)
    (hlowerACont : ContinuousAt lowerA 0)
    (hlowerBCont : ContinuousAt lowerB 0)
    (hlowerAZero : lowerA 0 =
      sixNodeSignedEndpointLowerRawRecoveredPrimary
        lam base gamma beta pivot 0)
    (hlowerLocal : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointLowerRootIncrement
          lam base gamma beta pivot
            (sixNodeSignedEndpointLowerRawColonPack p) =
        p.1.2 ^ 2 *
          (sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p * lowerA p +
            p.2 ^ 2 *
              sixNodeSignedEndpointLowerRawOppositeNormal
                  lam base gamma beta pivot p ^ 2 * lowerB p))
    (hupperACont : ContinuousAt upperA 0)
    (hupperBCont : ContinuousAt upperB 0)
    (hupperAZero : upperA 0 =
      sixNodeSignedEndpointUpperRawRecoveredPrimary
        lam base gamma beta pivot 0)
    (hupperLocal : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointUpperRootIncrement
          lam base gamma beta pivot
            (sixNodeSignedEndpointUpperRawColonPack p) =
        p.1.2 ^ 2 *
          (sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot p * upperA p +
            p.2 ^ 2 *
              sixNodeSignedEndpointUpperRawOppositeNormal
                  lam base gamma beta pivot p ^ 2 * upperB p))
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto w atTop (nhds base)) :
    ∃ lowerPrimary upperPrimary lowerTransverse upperTransverse : ℕ → ℝ,
      Tendsto (fun n ↦ lowerPrimary n -
          sixNodeLowerRootPrincipalCoefficient
            lam (w n) (rho n) (sigma n)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ upperPrimary n -
          sixNodeUpperRootPrincipalCoefficient
            lam (w n) (rho n) (sigma n)) atTop (nhds 0) ∧
      (∃ crossBound : ℝ, 0 ≤ crossBound ∧
        ∀ᶠ n in atTop,
          |lowerTransverse n| ≤ crossBound ∧
          |upperTransverse n| ≤ crossBound) ∧
      ∀ᶠ n in atTop,
        rhoReturn n - rho n =
            sixNodeLowerRootGapWeight lam (rho n) *
              (data.lowerIncomingNormal n * lowerPrimary n +
                sixNodeUpperRootGapWeight lam (sigma n) *
                  data.upperIncomingNormal n ^ 2 * lowerTransverse n) ∧
          sigmaReturn n - sigma n =
            sixNodeUpperRootGapWeight lam (sigma n) *
              (data.upperIncomingNormal n * upperPrimary n +
                sixNodeLowerRootGapWeight lam (rho n) *
                  data.lowerIncomingNormal n ^ 2 * upperTransverse n) := by
  let Raw :=
    (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
  let lowerSource : ℕ → Raw := fun n ↦
    sixNodeSignedEndpointLowerRawSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (w n) (hwSum n)
  let upperSource : ℕ → Raw := fun n ↦
    sixNodeSignedEndpointUpperRawSourceOfWeight
      base gamma beta pivot hbaseGamma hbaseBeta hgb hgp hbp hbaseSum
        (w n) (hwSum n)
  let lowerUnit : ℕ → ℝ := fun n ↦
    sixNodeExplicitLowerEndpointRecoveryUnit
      gamma lam (w n) (rho n) (sigma n)
  let upperUnit : ℕ → ℝ := fun n ↦
    sixNodeExplicitUpperEndpointRecoveryUnit
      beta lam (w n) (rho n) (sigma n)
  let lowerPrimary : ℕ → ℝ := fun n ↦
    lowerUnit n * lowerA (lowerSource n)
  let upperPrimary : ℕ → ℝ := fun n ↦
    upperUnit n * upperA (upperSource n)
  let lowerTransverse : ℕ → ℝ := fun n ↦
    lowerUnit n * upperUnit n * lowerB (lowerSource n)
  let upperTransverse : ℕ → ℝ := fun n ↦
    upperUnit n * lowerUnit n * upperB (upperSource n)
  have hlowerSourceT : Tendsto lowerSource atTop (nhds 0) := by
    simpa only [lowerSource, Raw] using
      tendsto_sixNodeSignedEndpointLowerRawSourceOfWeight_zero
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hw
  have hupperSourceT : Tendsto upperSource atTop (nhds 0) := by
    simpa only [upperSource, Raw] using
      tendsto_sixNodeSignedEndpointUpperRawSourceOfWeight_zero
        hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hw

  -- The current roots are continuous raw-chart coordinates and reconstruct
  -- the two labelled pseudo-orbit roots exactly.
  let lowerPack : Raw → SixNodeSignedEndpointWeightChartSpace gamma beta :=
    sixNodeSignedEndpointLowerRawColonPack
  have hlowerPack : ContDiff ℝ ⊤ lowerPack := by
    change ContDiff ℝ ⊤ (fun p : Raw ↦ (p.1.1, (p.1.2, p.2)))
    fun_prop
  have hlowerPackZero : lowerPack 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
  have hrhoCont : ContinuousAt (fun p : Raw ↦
      sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
        (lowerPack p)) 0 := by
    have hroot := contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
    rw [← hlowerPackZero] at hroot
    exact (hroot.comp 0 hlowerPack.contDiffAt).continuousAt
  have hsigmaCont : ContinuousAt (fun p : Raw ↦
      sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
        (lowerPack p)) 0 := by
    have hroot := contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
      (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
    rw [← hlowerPackZero] at hroot
    exact (hroot.comp 0 hlowerPack.contDiffAt).continuousAt
  have hrhoZero := sixNodeSignedEndpointCurrentLowerRoot_origin
    (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
      horder
  have hsigmaZero := sixNodeSignedEndpointCurrentUpperRoot_origin
    (pivot := pivot) hord.injective hdet henergy hgb hbaseGamma hbaseBeta
      horder
  have hrhoTraw : Tendsto (fun n ↦
      sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
        (lowerPack (lowerSource n))) atTop (nhds (lam gamma)) := by
    have h := hrhoCont.tendsto.comp hlowerSourceT
    simpa only [Function.comp_def, hlowerPackZero, hrhoZero] using h
  have hsigmaTraw : Tendsto (fun n ↦
      sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
        (lowerPack (lowerSource n))) atTop (nhds (lam beta)) := by
    have h := hsigmaCont.tendsto.comp hlowerSourceT
    simpa only [Function.comp_def, hlowerPackZero, hsigmaZero] using h
  have hroots (n : ℕ) :
      sixNodeSignedEndpointCurrentLowerRoot lam base gamma beta pivot
            (lowerPack (lowerSource n)) = rho n ∧
        sixNodeSignedEndpointCurrentUpperRoot lam base gamma beta pivot
            (lowerPack (lowerSource n)) = sigma n := by
    simpa only [lowerPack, lowerSource, Raw] using
      data.sixNodeSignedEndpointLowerRaw_currentRoots_sourceOfWeight_eq
        hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg n
  have hrhoT : Tendsto rho atTop (nhds (lam gamma)) :=
    hrhoTraw.congr' (Filter.Eventually.of_forall fun n ↦ (hroots n).1)
  have hsigmaT : Tendsto sigma atTop (nhds (lam beta)) :=
    hsigmaTraw.congr' (Filter.Eventually.of_forall fun n ↦ (hroots n).2)
  have hstateT : Tendsto (fun n ↦ (w n, (rho n, sigma n))) atTop
      (nhds (base, (lam gamma, lam beta))) :=
    hw.prodMk_nhds (hrhoT.prodMk_nhds hsigmaT)
  have hH : 0 < threeStepWeightEnergy lam base :=
    sixNode_twoFace_base_energy_pos hbaseGamma hbaseBeta
      hbaseRetained henergy
  have hP : SixNodeFixedSheetCubicSigns lam
      (sixNodeCanonicalCubic lam base) :=
    sixNode_twoFace_base_cubicSigns hord hbaseGamma hbaseBeta
      hbaseRetained hdet henergy hfixed
  have hlowerUnitT : Tendsto lowerUnit atTop
      (nhds (sixNodeExplicitLowerEndpointRecoveryUnit
        gamma lam base (lam gamma) (lam beta))) := by
    have hcont := contDiffAt_sixNodeExplicitLowerEndpointRecoveryUnit_base
      hord hgamma hdet hP (sigma := lam beta)
    have h := hcont.continuousAt.tendsto.comp hstateT
    simpa only [Function.comp_def, lowerUnit] using h
  have hupperUnitT : Tendsto upperUnit atTop
      (nhds (sixNodeExplicitUpperEndpointRecoveryUnit
        beta lam base (lam gamma) (lam beta))) := by
    have hcont := contDiffAt_sixNodeExplicitUpperEndpointRecoveryUnit_base
      hord hbeta hdet hP (rho := lam gamma)
    have h := hcont.continuousAt.tendsto.comp hstateT
    simpa only [Function.comp_def, upperUnit] using h
  have hlowerAT := hlowerACont.tendsto.comp hlowerSourceT
  have hupperAT := hupperACont.tendsto.comp hupperSourceT
  have hlowerBT := hlowerBCont.tendsto.comp hlowerSourceT
  have hupperBT := hupperBCont.tendsto.comp hupperSourceT
  have hlowerPrimaryT : Tendsto lowerPrimary atTop
      (nhds (sixNodeLowerRootRegularizedPrincipalCoefficient
        lam base (lam gamma) (lam beta))) := by
    have h := hlowerUnitT.mul hlowerAT
    have hbase := lowerRawRecoveryUnit_mul_recoveredPrimary_zero
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hfixed
    have hbase' :
        sixNodeExplicitLowerEndpointRecoveryUnit
              gamma lam base (lam gamma) (lam beta) *
            sixNodeSignedEndpointLowerRawRecoveredPrimary
              lam base gamma beta pivot 0 =
          sixNodeLowerRootRegularizedPrincipalCoefficient
            lam base (lam gamma) (lam beta) := by
      change
        sixNodeExplicitLowerEndpointRecoveryUnit gamma lam
              (sixNodeSignedEndpointWeight base gamma beta pivot
                (sixNodeSignedEndpointLowerRawColonPack 0))
              (sixNodeSignedEndpointCurrentLowerRoot
                lam base gamma beta pivot
                  (sixNodeSignedEndpointLowerRawColonPack 0))
              (sixNodeSignedEndpointCurrentUpperRoot
                lam base gamma beta pivot
                  (sixNodeSignedEndpointLowerRawColonPack 0)) *
            sixNodeSignedEndpointLowerRawRecoveredPrimary
              lam base gamma beta pivot 0 =
          sixNodeLowerRootRegularizedPrincipalCoefficient
            lam base (lam gamma) (lam beta) at hbase
      have hpack : sixNodeSignedEndpointLowerRawColonPack
          (0 : Raw) =
          sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
      rw [hpack, sixNodeSignedEndpointWeight_origin,
        hrhoZero, hsigmaZero] at hbase
      exact hbase
    rw [hlowerAZero, hbase'] at h
    simpa only [Function.comp_def, lowerPrimary] using h
  have hupperPrimaryT : Tendsto upperPrimary atTop
      (nhds (sixNodeUpperRootRegularizedPrincipalCoefficient
        lam base (lam gamma) (lam beta))) := by
    have h := hupperUnitT.mul hupperAT
    have hbase := upperRawRecoveryUnit_mul_recoveredPrimary_zero
      (pivot := pivot) hord hgamma hbeta hgb horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hfixed
    have hbase' :
        sixNodeExplicitUpperEndpointRecoveryUnit
              beta lam base (lam gamma) (lam beta) *
            sixNodeSignedEndpointUpperRawRecoveredPrimary
              lam base gamma beta pivot 0 =
          sixNodeUpperRootRegularizedPrincipalCoefficient
            lam base (lam gamma) (lam beta) := by
      change
        sixNodeExplicitUpperEndpointRecoveryUnit beta lam
              (sixNodeSignedEndpointWeight base gamma beta pivot
                (sixNodeSignedEndpointUpperRawColonPack 0))
              (sixNodeSignedEndpointCurrentLowerRoot
                lam base gamma beta pivot
                  (sixNodeSignedEndpointUpperRawColonPack 0))
              (sixNodeSignedEndpointCurrentUpperRoot
                lam base gamma beta pivot
                  (sixNodeSignedEndpointUpperRawColonPack 0)) *
            sixNodeSignedEndpointUpperRawRecoveredPrimary
              lam base gamma beta pivot 0 =
          sixNodeUpperRootRegularizedPrincipalCoefficient
            lam base (lam gamma) (lam beta) at hbase
      have hpack : sixNodeSignedEndpointUpperRawColonPack
          (0 : Raw) =
          sixNodeSignedEndpointWeightChartOrigin gamma beta := by rfl
      rw [hpack, sixNodeSignedEndpointWeight_origin,
        hrhoZero, hsigmaZero] at hbase
      exact hbase
    rw [hupperAZero, hbase'] at h
    simpa only [Function.comp_def, upperPrimary] using h
  have hlowerRegularizedT : Tendsto (fun n ↦
      sixNodeLowerRootRegularizedPrincipalCoefficient
        lam (w n) (rho n) (sigma n)) atTop
      (nhds (sixNodeLowerRootRegularizedPrincipalCoefficient
        lam base (lam gamma) (lam beta))) := by
    exact (contDiffAt_sixNodeLowerRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne).continuousAt.tendsto.comp hstateT
  have hupperRegularizedT : Tendsto (fun n ↦
      sixNodeUpperRootRegularizedPrincipalCoefficient
        lam (w n) (rho n) (sigma n)) atTop
      (nhds (sixNodeUpperRootRegularizedPrincipalCoefficient
        lam base (lam gamma) (lam beta))) := by
    exact (contDiffAt_sixNodeUpperRootRegularizedPrincipalCoefficient
      hdet henergy horder.ne).continuousAt.tendsto.comp hstateT
  have hlowerPrincipalEq (n : ℕ) :
      sixNodeLowerRootPrincipalCoefficient lam (w n) (rho n) (sigma n) =
        sixNodeLowerRootRegularizedPrincipalCoefficient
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
    exact sixNodeLowerRootPrincipalCoefficient_eq_endpointRegularized
      henergyW hrs (sixNodeLowerRootGapWeight_pos (data.root0 n).2.1).ne'
  have hupperPrincipalEq (n : ℕ) :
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
    exact sixNodeUpperRootPrincipalCoefficient_eq_endpointRegularized
      henergyW hrs (sixNodeUpperRootGapWeight_pos (data.root0 n).2.2).ne'
  have hlowerPrimaryDiff : Tendsto (fun n ↦ lowerPrimary n -
      sixNodeLowerRootPrincipalCoefficient lam (w n) (rho n) (sigma n))
      atTop (nhds 0) := by
    have h := hlowerPrimaryT.sub hlowerRegularizedT
    simpa only [sub_self] using h.congr' (Filter.Eventually.of_forall
      fun n ↦ by rw [hlowerPrincipalEq n])
  have hupperPrimaryDiff : Tendsto (fun n ↦ upperPrimary n -
      sixNodeUpperRootPrincipalCoefficient lam (w n) (rho n) (sigma n))
      atTop (nhds 0) := by
    have h := hupperPrimaryT.sub hupperRegularizedT
    simpa only [sub_self] using h.congr' (Filter.Eventually.of_forall
      fun n ↦ by rw [hupperPrincipalEq n])
  have hlowerTransverseT : Tendsto lowerTransverse atTop
      (nhds
        (sixNodeExplicitLowerEndpointRecoveryUnit
              gamma lam base (lam gamma) (lam beta) *
          sixNodeExplicitUpperEndpointRecoveryUnit
              beta lam base (lam gamma) (lam beta) * lowerB 0)) := by
    simpa only [Function.comp_def, lowerTransverse] using
      (hlowerUnitT.mul hupperUnitT).mul hlowerBT
  have hupperTransverseT : Tendsto upperTransverse atTop
      (nhds
        (sixNodeExplicitUpperEndpointRecoveryUnit
              beta lam base (lam gamma) (lam beta) *
          sixNodeExplicitLowerEndpointRecoveryUnit
              gamma lam base (lam gamma) (lam beta) * upperB 0)) := by
    simpa only [Function.comp_def, upperTransverse] using
      (hupperUnitT.mul hlowerUnitT).mul hupperBT
  let lowerLimit :=
    sixNodeExplicitLowerEndpointRecoveryUnit
          gamma lam base (lam gamma) (lam beta) *
      sixNodeExplicitUpperEndpointRecoveryUnit
          beta lam base (lam gamma) (lam beta) * lowerB 0
  let upperLimit :=
    sixNodeExplicitUpperEndpointRecoveryUnit
          beta lam base (lam gamma) (lam beta) *
      sixNodeExplicitLowerEndpointRecoveryUnit
          gamma lam base (lam gamma) (lam beta) * upperB 0
  have hlowerBound : ∀ᶠ n in atTop,
      |lowerTransverse n| ≤ |lowerLimit| + 1 := by
    have hball := hlowerTransverseT.eventually
      (Metric.ball_mem_nhds lowerLimit
        (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hball] with n hn
    have hdist : |lowerTransverse n - lowerLimit| < 1 := by
      simpa only [Real.dist_eq] using hn
    calc
      |lowerTransverse n| =
          |(lowerTransverse n - lowerLimit) + lowerLimit| := by ring_nf
      _ ≤ |lowerTransverse n - lowerLimit| + |lowerLimit| := abs_add_le _ _
      _ ≤ |lowerLimit| + 1 := by linarith
  have hupperBound : ∀ᶠ n in atTop,
      |upperTransverse n| ≤ |upperLimit| + 1 := by
    have hball := hupperTransverseT.eventually
      (Metric.ball_mem_nhds upperLimit
        (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hball] with n hn
    have hdist : |upperTransverse n - upperLimit| < 1 := by
      simpa only [Real.dist_eq] using hn
    calc
      |upperTransverse n| =
          |(upperTransverse n - upperLimit) + upperLimit| := by ring_nf
      _ ≤ |upperTransverse n - upperLimit| + |upperLimit| := abs_add_le _ _
      _ ≤ |upperLimit| + 1 := by linarith
  let crossBound := max (|lowerLimit| + 1) (|upperLimit| + 1)
  have hcrossNonneg : 0 ≤ crossBound := by
    exact le_trans (abs_nonneg lowerLimit) <|
      le_trans (le_add_of_nonneg_right zero_le_one) (le_max_left _ _)
  have hcross : ∀ᶠ n in atTop,
      |lowerTransverse n| ≤ crossBound ∧
      |upperTransverse n| ≤ crossBound := by
    filter_upwards [hlowerBound, hupperBound] with n hl hu
    exact ⟨hl.trans (le_max_left _ _), hu.trans (le_max_right _ _)⟩
  have hlowerLocalTail := hlowerSourceT.eventually hlowerLocal
  have hupperLocalTail := hupperSourceT.eventually hupperLocal
  have hcolon : ∀ᶠ n in atTop,
      rhoReturn n - rho n =
          sixNodeLowerRootGapWeight lam (rho n) *
            (data.lowerIncomingNormal n * lowerPrimary n +
              sixNodeUpperRootGapWeight lam (sigma n) *
                data.upperIncomingNormal n ^ 2 * lowerTransverse n) ∧
        sigmaReturn n - sigma n =
          sixNodeUpperRootGapWeight lam (sigma n) *
            (data.upperIncomingNormal n * upperPrimary n +
              sixNodeLowerRootGapWeight lam (rho n) *
                data.lowerIncomingNormal n ^ 2 * upperTransverse n) := by
    filter_upwards [hlowerLocalTail, hupperLocalTail] with n hl hu
    have hrecovery := data.endpointRecovery_actualWeight
      hord hgamma hbeta n
    have hlowerIncrement :=
      data.sixNodeSignedEndpointLowerRootIncrement_rawSourceOfWeight_eq
        hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg n
    have hupperIncrement :=
      data.sixNodeSignedEndpointUpperRootIncrement_rawSourceOfWeight_eq
        hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg n
    have hlowerNormal :=
      data.sixNodeSignedEndpointLowerRawPrimaryNormal_sourceOfWeight_eq
        hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg n
    have hupperNormal :=
      data.sixNodeSignedEndpointUpperRawPrimaryNormal_sourceOfWeight_eq
        hord hbaseGamma hbaseBeta hgb hgp hbp hbaseSum hwSum hwNonneg n
    have hlowerOpposite :
        sixNodeSignedEndpointLowerRawOppositeNormal
            lam base gamma beta pivot (lowerSource n) =
          data.upperIncomingNormal n := by
      calc
        _ = sixNodeSignedEndpointUpperRawPrimaryNormal
              lam base gamma beta pivot (upperSource n) := by rfl
        _ = data.upperIncomingNormal n := by
          simpa only [upperSource, Raw] using hupperNormal
    have hupperOpposite :
        sixNodeSignedEndpointUpperRawOppositeNormal
            lam base gamma beta pivot (upperSource n) =
          data.lowerIncomingNormal n := by
      calc
        _ = sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot (lowerSource n) := by rfl
        _ = data.lowerIncomingNormal n := by
          simpa only [lowerSource, Raw] using hlowerNormal
    have hampGammaLower : (lowerSource n).1.2 ^ 2 = w n gamma := by
      change Real.sqrt (w n gamma) ^ 2 = w n gamma
      exact Real.sq_sqrt (hwNonneg n gamma)
    have hampBetaLower : (lowerSource n).2 ^ 2 = w n beta := by
      change Real.sqrt (w n beta) ^ 2 = w n beta
      exact Real.sq_sqrt (hwNonneg n beta)
    have hampBetaUpper : (upperSource n).1.2 ^ 2 = w n beta := by
      change Real.sqrt (w n beta) ^ 2 = w n beta
      exact Real.sq_sqrt (hwNonneg n beta)
    have hampGammaUpper : (upperSource n).2 ^ 2 = w n gamma := by
      change Real.sqrt (w n gamma) ^ 2 = w n gamma
      exact Real.sq_sqrt (hwNonneg n gamma)
    constructor
    · rw [← hlowerIncrement, hl, hampGammaLower, hampBetaLower,
        hrecovery.1, hrecovery.2]
      rw [show sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot (lowerSource n) =
          data.lowerIncomingNormal n by
        simpa only [lowerSource, Raw] using hlowerNormal,
        hlowerOpposite]
      simp only [lowerPrimary, lowerTransverse, lowerUnit, upperUnit]
      ring
    · rw [← hupperIncrement, hu, hampBetaUpper, hampGammaUpper,
        hrecovery.1, hrecovery.2]
      rw [show sixNodeSignedEndpointUpperRawPrimaryNormal
          lam base gamma beta pivot (upperSource n) =
          data.upperIncomingNormal n by
        simpa only [upperSource, Raw] using hupperNormal,
        hupperOpposite]
      simp only [upperPrimary, upperTransverse, lowerUnit, upperUnit]
      ring
  exact ⟨lowerPrimary, upperPrimary, lowerTransverse, upperTransverse,
    hlowerPrimaryDiff, hupperPrimaryDiff,
    ⟨crossBound, hcrossNonneg, hcross⟩, hcolon⟩

/-- A paired raw normal-crossing chart supplies the two raw colon forms
consumed by the chart-independent sequence sampler above. -/
theorem
    exists_eventually_scalarColonEquations_with_actualPrimaryTendsto_of_rawNormalCrossing
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (lowerChart : HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2) 0)
    (hlowerFirst : ∀ᶠ p in nhds 0,
      (lowerChart.chart p).1.1.1.1 = p.1.2)
    (hlowerSecond : ∀ᶠ p in nhds 0,
      (lowerChart.chart p).1.1.1.2 = p.2)
    (upperChart : HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2) 0)
    (hupperFirst : ∀ᶠ p in nhds 0,
      (upperChart.chart p).1.1.1.1 = p.1.2)
    (hupperSecond : ∀ᶠ p in nhds 0,
      (upperChart.chart p).1.1.1.2 = p.2)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto w atTop (nhds base)) :
    ∃ lowerPrimary upperPrimary lowerTransverse upperTransverse : ℕ → ℝ,
      Tendsto (fun n ↦ lowerPrimary n -
          sixNodeLowerRootPrincipalCoefficient
            lam (w n) (rho n) (sigma n)) atTop (nhds 0) ∧
      Tendsto (fun n ↦ upperPrimary n -
          sixNodeUpperRootPrincipalCoefficient
            lam (w n) (rho n) (sigma n)) atTop (nhds 0) ∧
      (∃ crossBound : ℝ, 0 ≤ crossBound ∧
        ∀ᶠ n in atTop,
          |lowerTransverse n| ≤ crossBound ∧
          |upperTransverse n| ≤ crossBound) ∧
      ∀ᶠ n in atTop,
        rhoReturn n - rho n =
            sixNodeLowerRootGapWeight lam (rho n) *
              (data.lowerIncomingNormal n * lowerPrimary n +
                sixNodeUpperRootGapWeight lam (sigma n) *
                  data.upperIncomingNormal n ^ 2 * lowerTransverse n) ∧
          sigmaReturn n - sigma n =
            sixNodeUpperRootGapWeight lam (sigma n) *
              (data.upperIncomingNormal n * upperPrimary n +
                sixNodeLowerRootGapWeight lam (rho n) *
                  data.lowerIncomingNormal n ^ 2 * upperTransverse n) := by
  obtain ⟨lowerA, lowerB, hlowerACont, hlowerBCont, hlowerAZero,
      hlowerLocal⟩ :=
    exists_sixNodeSignedEndpointLowerRootIncrement_raw_colon_normalForm_of_normalCrossing
      (pivot := pivot) hord hgamma hbeta hgb hgp hbp horder
        hbaseGamma hbaseBeta hbaseRetained hdet henergy hdetNext
          henergyNext hbaseSum hfixed lowerChart hlowerFirst hlowerSecond
  obtain ⟨upperA, upperB, hupperACont, hupperBCont, hupperAZero,
      hupperLocal⟩ :=
    exists_sixNodeSignedEndpointUpperRootIncrement_raw_colon_normalForm_of_normalCrossing
      (pivot := pivot) hord hgamma hbeta hgb hgp hbp horder
        hbaseGamma hbaseBeta hbaseRetained hdet henergy hdetNext
          henergyNext hbaseSum hfixed upperChart hupperFirst hupperSecond
  exact
    data.exists_eventually_scalarColonEquations_with_actualPrimaryTendsto_of_rawColonNormalForms
      hord hgamma hbeta hgb hgp hbp horder hbaseGamma hbaseBeta
        hbaseRetained hdet henergy hdetNext henergyNext hbaseSum hfixed
          lowerA lowerB upperA upperB hlowerACont hlowerBCont hlowerAZero
            hlowerLocal hupperACont hupperBCont hupperAZero hupperLocal
              hwSum hwNonneg hw

/-- Tail form of the paired raw normal-crossing colon. -/
theorem
    exists_shift_uniformCurrentReturnRootNormalForm_with_actualPrimaryTendsto_of_rawNormalCrossing
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {gamma beta pivot : Fin 6}
    (hgamma : gamma = 1 ∨ gamma = 2)
    (hbeta : beta = 3 ∨ beta = 4)
    (hgb : gamma ≠ beta) (hgp : gamma ≠ pivot)
    (hbp : beta ≠ pivot) (horder : lam gamma < lam beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    (hbaseRetained : ∀ i, i ≠ gamma → i ≠ beta → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    (hfixed : sixNodeCanonicalCubic lam base *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam base))
    (lowerChart : HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2) 0)
    (hlowerFirst : ∀ᶠ p in nhds 0,
      (lowerChart.chart p).1.1.1.1 = p.1.2)
    (hlowerSecond : ∀ᶠ p in nhds 0,
      (lowerChart.chart p).1.1.1.2 = p.2)
    (upperChart : HorizontalNormalCrossingChartData (P := ℝ)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2) 0)
    (hupperFirst : ∀ᶠ p in nhds 0,
      (upperChart.chart p).1.1.1.1 = p.1.2)
    (hupperSecond : ∀ᶠ p in nhds 0,
      (upperChart.chart p).1.1.1.2 = p.2)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    (hw : Tendsto w atTop (nhds base)) :
    ∃ N : ℕ, ∃ uniform :
        UniformCurrentReturnRootNormalForm hord (data.shift N),
      Tendsto (fun n ↦ uniform.normalForm.coefficientRho n -
          sixNodeLowerRootPrincipalCoefficient
            lam (w (N + n)) (rho (N + n)) (sigma (N + n)))
        atTop (nhds 0) ∧
      Tendsto (fun n ↦ uniform.normalForm.coefficientSigma n -
          sixNodeUpperRootPrincipalCoefficient
            lam (w (N + n)) (rho (N + n)) (sigma (N + n)))
        atTop (nhds 0) := by
  obtain ⟨lowerPrimary, upperPrimary, lowerTransverse, upperTransverse,
      hlowerTracking, hupperTracking,
      ⟨crossBound, hcrossBound, hcross⟩, hcolon⟩ :=
    exists_eventually_scalarColonEquations_with_actualPrimaryTendsto_of_rawNormalCrossing
      (pivot := pivot) hord hgamma hbeta hgb hgp hbp horder
        hbaseGamma hbaseBeta hbaseRetained hdet henergy hdetNext
          henergyNext hbaseSum hfixed lowerChart hlowerFirst hlowerSecond
            upperChart hupperFirst hupperSecond data hwSum hwNonneg hw
  exact
    data.exists_shift_uniformCurrentReturnRootNormalForm_with_actualPrimaryTendsto_of_eventuallyScalarColonEquations
      hord lowerPrimary upperPrimary lowerTransverse upperTransverse
        hlowerTracking hupperTracking crossBound hcrossBound hcross hcolon

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
