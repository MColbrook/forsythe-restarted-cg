module

public import ProofProject.SixNodeOneFaceMovingNormalSampling
public import ProofProject.SixNodeCompletionFixedForwardCompactness

@[expose] public section


/-!
# Compact sampling of one-face fixed-forward germs

A one-face local inequality is stated in the signed-weight chart.
The direct source adapter then samples it along every subsequence whose
weights converge to the boundary base. This module gives that formal
compactness interface independently of the remaining local Taylor/ideal
calculation.
-/

namespace ProofProject

noncomputable section

open Filter
open scoped Topology

set_option maxHeartbeats 1200000

structure SixNodeOneFaceRawFixedForwardGermData
    (lam base : Fin 6 → ℝ) (m : ℝ) : Type where
  alpha : Fin 6
  pivot : Fin 6
  base_alpha : base alpha = 0
  alpha_ne_pivot : alpha ≠ pivot
  base_sum : ∑ i : Fin 6, base i = 1
  lower_forward : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
    0 ≤ sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p →
      m * sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p ≤
        sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot p
  upper_forward : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
    0 ≤ sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p →
      m * sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p ≤
        sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot p

namespace SixNodePseudoOrbitFactorSequenceData

theorem eventually_fixedForward_along_of_oneFaceGerm
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {alpha pivot : Fin 6}
    (hbaseAlpha : base alpha = 0) (hap : alpha ≠ pivot)
    (hbaseSum : ∑ i : Fin 6, base i = 1)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    {phi : ℕ → ℕ}
    (hw : Tendsto (fun n ↦ w (phi n)) atTop (nhds base))
    {m : ℝ}
    (hlower : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      0 ≤ sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p →
        m * sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p ≤
          sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot p)
    (hupper : ∀ᶠ p in nhds (sixNodeOneFaceWeightChartOrigin alpha),
      0 ≤ sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p →
        m * sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p ≤
          sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot p) :
    (∀ᶠ n in atTop, 0 ≤ data.lowerIncomingNormal (phi n) →
        m * data.lowerIncomingNormal (phi n) ≤
          data.lowerReturnedNormal (phi n)) ∧
      ∀ᶠ n in atTop, 0 ≤ data.upperIncomingNormal (phi n) →
        m * data.upperIncomingNormal (phi n) ≤
          data.upperReturnedNormal (phi n) := by
  let source := fun n ↦ sixNodeOneFaceSourceOfWeight base alpha pivot
    hbaseAlpha hap hbaseSum (w (phi n)) (hwSum (phi n))
  have hsource : Tendsto source atTop
      (nhds (sixNodeOneFaceWeightChartOrigin alpha)) :=
    tendsto_sixNodeOneFaceSourceOfWeight_origin hbaseAlpha hap hbaseSum
      (fun n ↦ hwSum (phi n)) hw
  have hlowerTail := hsource.eventually hlower
  have hupperTail := hsource.eventually hupper
  constructor
  · filter_upwards [hlowerTail] with n hn
    have hprimary := data.sixNodeOneFaceCurrentLowerMovingNormal_sourceOfWeight_eq
      hord hbaseAlpha hap hbaseSum hwSum hwNonneg (phi n)
    have hreturned := data.sixNodeOneFaceReturnedLowerMovingNormal_sourceOfWeight_eq
      hord hbaseAlpha hap hbaseSum hwSum hwNonneg (phi n)
    simpa only [source, hprimary, hreturned] using hn
  · filter_upwards [hupperTail] with n hn
    have hprimary := data.sixNodeOneFaceCurrentUpperMovingNormal_sourceOfWeight_eq
      hord hbaseAlpha hap hbaseSum hwSum hwNonneg (phi n)
    have hreturned := data.sixNodeOneFaceReturnedUpperMovingNormal_sourceOfWeight_eq
      hord hbaseAlpha hap hbaseSum hwSum hwNonneg (phi n)
    simpa only [source, hprimary, hreturned] using hn

end SixNodePseudoOrbitFactorSequenceData

namespace SixNodeClusterSubsequenceFixedForwardData

theorem nonempty_of_oneFaceRawGerm
    {lam base : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    {w : ℕ → Fin 6 → ℝ}
    {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData
      lam w rho sigma rhoReturn sigmaReturn)
    (hwSum : ∀ n, ∑ i : Fin 6, w n i = 1)
    (hwNonneg : ∀ n i, 0 ≤ w n i)
    {m : ℝ}
    (germ : SixNodeOneFaceRawFixedForwardGermData lam base m) :
    Nonempty (SixNodeClusterSubsequenceFixedForwardData data base m) := by
  refine ⟨⟨?_⟩⟩
  intro phi _hphi hw
  exact data.eventually_fixedForward_along_of_oneFaceGerm
    hord germ.base_alpha germ.alpha_ne_pivot germ.base_sum
      hwSum hwNonneg hw germ.lower_forward germ.upper_forward

end SixNodeClusterSubsequenceFixedForwardData

end

end ProofProject
