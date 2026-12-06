module

public import ProofProject.SixNodeOneFaceCoefficientSign
public import ProofProject.RecoveredIntrinsicLocalBounds

@[expose] public section


/-!
# Bounds on a whole positive-edge neighbourhood

Both orientations use the actual moving gap and retained root. The latter
has a strictly positive gap weight on a positive edge, so inserting the
displayed dissipation factor is division by an analytic unit.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 10000000

def sixNodeOneFaceCoefficientPhysicalA (upper : Bool) (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  -sixNodeOneFaceCoefficientRetainedNormal upper lam base alpha pivot p

def sixNodeOneFaceCoefficientPhysicalQ (upper : Bool) (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  -sixNodeOneFaceCoefficientRetainedNormal (!upper) lam base alpha pivot p /
    sixNodeOneFaceCurrentGap lam base alpha pivot p

def sixNodeOneFaceCoefficientPivotD (upper : Bool) (lam base : Fin 6 → ℝ) (alpha pivot : Fin 6)
    (p : SixNodeOneFaceWeightChartSpace alpha) : ℝ :=
  if upper then sixNodeLowerRootGapWeight lam (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p)
  else sixNodeUpperRootGapWeight lam (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p)

theorem sixNodeOneFaceCoefficientPivotD_origin_pos
    (upper : Bool) {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho sigma : ℝ}
    (hord : SixNodeStrictOrder lam)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base = (X - C rho) * (X - C sigma))
    (hrho : rho ∈ Icc (lam 1) (lam 2)) (hsigma : sigma ∈ Icc (lam 3) (lam 4))
    (hdeleted : (if upper then sigma else rho) = lam alpha) :
    0 < sixNodeOneFaceCoefficientPivotD upper lam base alpha pivot 0 := by
  have hrs : rho < sigma := hrho.2.trans_lt (hord.2.2.1.trans_le hsigma.1)
  have hroots : sixNodeOneFaceCurrentLowerRoot lam base alpha pivot 0 = rho ∧
      sixNodeOneFaceCurrentUpperRoot lam base alpha pivot 0 = sigma :=
    sixNodeOneFace_currentRoots_origin_eq hK hrs
  cases upper
  · change rho = lam alpha at hdeleted
    have hKface : sixNodeExplicitRecoveredQuadratic lam base =
        (X - C sigma) * (X - C (lam alpha)) := by
      rw [hK, hdeleted, mul_comm]
    have hne := (sixNodeOneFace_fixedRecovery_and_retainedRoot_ne_nodes
      hord.injective hbaseRetained hdet henergy hfixed hKface
        (hdeleted ▸ hrs.ne')).2
    have hopen : sigma ∈ Ioo (lam 3) (lam 4) :=
      ⟨lt_of_le_of_ne hsigma.1 (hne 3).symm, lt_of_le_of_ne hsigma.2 (hne 4)⟩
    change 0 < sixNodeUpperRootGapWeight lam (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot 0)
    rw [hroots.2]
    exact sixNodeUpperRootGapWeight_pos hopen
  · change sigma = lam alpha at hdeleted
    have hKface : sixNodeExplicitRecoveredQuadratic lam base =
        (X - C rho) * (X - C (lam alpha)) := by rw [hK, hdeleted]
    have hne := (sixNodeOneFace_fixedRecovery_and_retainedRoot_ne_nodes
      hord.injective hbaseRetained hdet henergy hfixed hKface
        (hdeleted ▸ hrs.ne)).2
    have hopen : rho ∈ Ioo (lam 1) (lam 2) :=
      ⟨lt_of_le_of_ne hrho.1 (hne 1).symm, lt_of_le_of_ne hrho.2 (hne 2)⟩
    change 0 < sixNodeLowerRootGapWeight lam (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot 0)
    rw [hroots.1]
    exact sixNodeLowerRootGapWeight_pos hopen

theorem analyticAt_sixNodeOneFaceCoefficientPivotD
    (upper : Bool) {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho sigma : ℝ}
    (hlam : Function.Injective lam) (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hK : sixNodeExplicitRecoveredQuadratic lam base = (X - C rho) * (X - C sigma))
    (hrs : rho < sigma) :
    AnalyticAt ℝ (sixNodeOneFaceCoefficientPivotD upper lam base alpha pivot) 0 := by
  obtain ⟨hl, hu⟩ := analyticAt_sixNodeOneFaceCurrentRoots
    (alpha := alpha) (pivot := pivot) hlam hdet henergy hK hrs
  cases upper
  · exact (hu.sub analyticAt_const).mul (analyticAt_const.sub hu)
  · exact (hl.sub analyticAt_const).mul (analyticAt_const.sub hl)

theorem exists_sixNodeOneFaceCoefficient_signed_recovered_decomposition_of_nonSelfDual
    (upper : Bool) {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho sigma : ℝ}
    (hord : SixNodeStrictOrder lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base = (X - C rho) * (X - C sigma))
    (hrho : rho ∈ Icc (lam 1) (lam 2)) (hsigma : sigma ∈ Icc (lam 3) (lam 4))
    (hdeleted : (if upper then sigma else rho) = lam alpha)
    (hself : sixNodeCanonicalCubic lam base ≠
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base)) :
    ∃ A M F : SixNodeOneFaceWeightChartSpace alpha → ℝ,
      AnalyticAt ℝ A 0 ∧ A 0 < 0 ∧ AnalyticAt ℝ M 0 ∧ AnalyticAt ℝ F 0 ∧
        ∀ᶠ p in nhds 0,
          sixNodeOneFaceCoefficientDeletedSource upper lam base alpha pivot p =
            sixNodeOneFaceCoefficientPivotD upper lam base alpha pivot p *
              sixNodeOneFaceCoefficientPhysicalA upper lam base alpha pivot p ^ 2 * A p +
            sixNodeOneFaceCoefficientPivotD upper lam base alpha pivot p * p.2 ^ 2 *
              sixNodeOneFaceCoefficientPhysicalA upper lam base alpha pivot p *
              sixNodeOneFaceCoefficientPhysicalQ upper lam base alpha pivot p * M p +
            p.2 ^ 2 * sixNodeOneFaceCoefficientPhysicalQ upper lam base alpha pivot p ^ 2 * F p := by
  obtain ⟨A, M, F, hA, hM, hF, hraw⟩ :=
    exists_sixNodeOneFaceCoefficient_recovered_decomposition_of_nonSelfDual upper
      hord hap hbaseAlpha hbaseRetained hsum hdet henergy hdetNext henergyNext
        hfixed hK hrho hsigma hdeleted hself
  have hAneg := sixNodeOneFaceCoefficient_recoveredCoefficient_neg_of_nonSelfDual upper
    hord hap hbaseAlpha hbaseRetained hsum hdet henergy hdetNext henergyNext
      hfixed hK hrho hsigma hdeleted hself hA hraw
  let d := sixNodeOneFaceCoefficientPivotD upper lam base alpha pivot
  let g := sixNodeOneFaceCurrentGap lam base alpha pivot
  have hrs : rho < sigma := hrho.2.trans_lt (hord.2.2.1.trans_le hsigma.1)
  have hd : AnalyticAt ℝ d 0 := analyticAt_sixNodeOneFaceCoefficientPivotD upper
    hord.injective hdet henergy hK hrs
  have hd0 : 0 < d 0 := sixNodeOneFaceCoefficientPivotD_origin_pos upper
    hord hbaseRetained hdet henergy hfixed hK hrho hsigma hdeleted
  have hg : AnalyticAt ℝ g 0 := analyticAt_sixNodeOneFaceCurrentGap
    hord.injective hdet henergy hK hrs
  have hg0 : g 0 ≠ 0 := by
    change sixNodeOneFaceCurrentGap lam base alpha pivot (sixNodeOneFaceWeightChartOrigin alpha) ≠ 0
    rw [sixNodeOneFaceCurrentGap_origin hK hrs]
    exact sub_ne_zero.mpr hrs.ne'
  refine ⟨fun p ↦ A p / d p, fun p ↦ g p * M p / d p,
    fun p ↦ g p ^ 2 * F p, hA.div hd hd0.ne', div_neg_of_neg_of_pos hAneg hd0,
      (hg.mul hM).div hd hd0.ne', (hg.pow 2).mul hF, ?_⟩
  filter_upwards [hraw, hd.continuousAt (eventually_ne_nhds hd0.ne'),
    hg.continuousAt (eventually_ne_nhds hg0)] with p hp hdp hgp
  change d p ≠ 0 at hdp
  change g p ≠ 0 at hgp
  rw [hp]
  change _ = d p * (-sixNodeOneFaceCoefficientRetainedNormal upper lam base alpha pivot p) ^ 2 *
      (A p / d p) +
    d p * p.2 ^ 2 * (-sixNodeOneFaceCoefficientRetainedNormal upper lam base alpha pivot p) *
      (-sixNodeOneFaceCoefficientRetainedNormal (!upper) lam base alpha pivot p / g p) *
      (g p * M p / d p) +
    p.2 ^ 2 * (-sixNodeOneFaceCoefficientRetainedNormal (!upper) lam base alpha pivot p / g p) ^ 2 *
      (g p ^ 2 * F p)
  field_simp [hdp, hgp]
  <;> ring

theorem exists_sixNodeOneFaceCoefficient_local_uniform_raw_bounds_of_nonSelfDual
    (upper : Bool) {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {rho sigma : ℝ}
    (hord : SixNodeStrictOrder lam) (hap : alpha ≠ pivot)
    (hbaseAlpha : base alpha = 0)
    (hbaseRetained : ∀ i, i ≠ alpha → 0 < base i)
    (hsum : ∑ i : Fin 6, base i = 1)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext : (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext : threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hfixed : sixNodeCanonicalCubic lam base *
        sixNodeCanonicalCubic lam (threeStepWeightMap lam base) =
      sixNodeNodalPolynomial lam + C (threeStepWeightEnergy lam base))
    (hK : sixNodeExplicitRecoveredQuadratic lam base = (X - C rho) * (X - C sigma))
    (hrho : rho ∈ Icc (lam 1) (lam 2)) (hsigma : sigma ∈ Icc (lam 3) (lam 4))
    (hdeleted : (if upper then sigma else rho) = lam alpha)
    (hself : sixNodeCanonicalCubic lam base ≠
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
    {D : ℝ} (hD : 0 ≤ D) :
    ∃ c M F K : ℝ, 0 < c ∧ 0 ≤ M ∧ 0 ≤ F ∧ 0 ≤ K ∧
      ∀ᶠ p : SixNodeOneFaceWeightChartSpace alpha in nhds 0,
        let d := sixNodeOneFaceCoefficientPivotD upper lam base alpha pivot p
        let a := sixNodeOneFaceCoefficientPhysicalA upper lam base alpha pivot p
        let q := sixNodeOneFaceCoefficientPhysicalQ upper lam base alpha pivot p
        let v := p.2 ^ 2
        let raw := sixNodeOneFaceCoefficientDeletedSource upper lam base alpha pivot p
        0 ≤ d → d ≤ D → v ≤ 1 →
          (raw ≤ -c * (d * a ^ 2) + M * (v * d * |a * q|) + F * (v * q ^ 2)) ∧
            |raw| ≤ K * (d * a ^ 2 + v * q ^ 2) := by
  obtain ⟨A, M, F, hA, hAneg, hM, hF, hraw⟩ :=
    exists_sixNodeOneFaceCoefficient_signed_recovered_decomposition_of_nonSelfDual upper
      hord hap hbaseAlpha hbaseRetained hsum hdet henergy hdetNext henergyNext
        hfixed hK hrho hsigma hdeleted hself
  obtain ⟨c, Mbound, Fbound, K, hc, hMb, hFb, hK, hlocal⟩ :=
    exists_eventually_recovered_rawSource_uniform_bounds
      hA.continuousAt hAneg hM.continuousAt hF.continuousAt hD hraw
  refine ⟨c, Mbound, Fbound, K, hc, hMb, hFb, hK, ?_⟩
  filter_upwards [hlocal] with p hp
  exact fun hd hdD hv ↦ hp hd hdD (sq_nonneg _) hv

end

end ProofProject
