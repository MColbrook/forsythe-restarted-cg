module

public import ProofProject.SixNodeOneFaceCoefficientLocalBounds
public import ProofProject.SixNodeOneFaceRootIncrementSampling
public import ProofProject.SixNodeFaceCoefficientRawBound

@[expose] public section


/-!
# Uniform estimates in weight space near a positive edge

The same open neighbourhood and constants control every visit of the orbit,
without assuming convergence of the whole weight sequence.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial Set
open scoped BigOperators Topology

set_option maxHeartbeats 12000000

namespace SixNodePseudoOrbitFactorSequenceData

theorem exists_oneFaceCoefficient_localUniform_neighborhood
    (upper : Bool) {lam base : Fin 6 → ℝ} {alpha pivot : Fin 6} {r s : ℝ}
    (hord : SixNodeStrictOrder lam) (hap : alpha ≠ pivot)
    (hselected : alpha = (if upper then 4 else 1))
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
    (hK : sixNodeExplicitRecoveredQuadratic lam base = (X - C r) * (X - C s))
    (hr : r ∈ Icc (lam 1) (lam 2)) (hs : s ∈ Icc (lam 3) (lam 4))
    (hdeleted : (if upper then s else r) = lam alpha)
    (hself : sixNodeCanonicalCubic lam base ≠
      sixNodeCanonicalCubic lam (threeStepWeightMap lam base))
    {w : ℕ → Fin 6 → ℝ} {rho sigma rhoReturn sigmaReturn : ℕ → ℝ}
    (data : SixNodePseudoOrbitFactorSequenceData lam w rho sigma rhoReturn sigmaReturn) :
    ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ base ∈ U ∧
      ∃ c M F K : ℝ, 0 < c ∧ 0 ≤ M ∧ 0 ≤ F ∧ 0 ≤ K ∧
        ∀ n, w n ∈ U → data.faceCoefficientRawBoundAt upper c M F K n := by
  let D := if upper then (lam 2 - lam 1) ^ 2 else (lam 4 - lam 3) ^ 2
  have hD : 0 ≤ D := by cases upper <;> exact sq_nonneg _
  obtain ⟨c, M, F, K, hc, hM, hF, hKb, hlocal⟩ :=
    exists_sixNodeOneFaceCoefficient_local_uniform_raw_bounds_of_nonSelfDual upper
      hord hap hbaseAlpha hbaseRetained hsum hdet henergy hdetNext henergyNext
        hfixed hK hr hs hdeleted hself hD
  let lift := sixNodeOneFaceAmbientSource base alpha pivot hbaseAlpha hap hsum
  have hlift : Continuous lift :=
    continuous_sixNodeOneFaceAmbientSource base alpha pivot hbaseAlpha hap hsum
  have hlift0 : lift base = 0 := sixNodeOneFaceAmbientSource_self hbaseAlpha hap hsum
  have ht : Tendsto lift (nhds base) (nhds 0) := by
    simpa only [hlift0] using hlift.continuousAt.tendsto (x := base)
  obtain ⟨U, hsub, hU, hbaseU⟩ := mem_nhds_iff.mp (ht.eventually hlocal)
  refine ⟨U, hU, hbaseU, c, M, F, K, hc, hM, hF, hKb, ?_⟩
  have hwSum : ∀ n, ∑ i : Fin 6, w n i = 1 := by
    intro n
    simpa [sixNodeCanonicalWeightOrbit] using (data.block n).weight_sum (0 : Fin 4)
  have hwNonneg : ∀ n i, 0 ≤ w n i := by
    intro n i
    have hp : 0 < w n i := by
      simpa [sixNodeCanonicalWeightOrbit] using (data.block n).weight_positive (0 : Fin 4) i
    exact hp.le
  intro n hn
  have hx := hsub hn
  have hsample : lift (w n) =
      sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap hsum (w n) (hwSum n) :=
    sixNodeOneFaceAmbientSource_eq_sourceOfWeight hbaseAlpha hap hsum (hwSum n)
  let p := sixNodeOneFaceSourceOfWeight base alpha pivot hbaseAlpha hap hsum (w n) (hwSum n)
  have hroots := sixNodeOneFace_currentRoots_sourceOfWeight_eq hord
    hbaseAlpha hap hsum data hwSum hwNonneg n
  have hrroots := sixNodeOneFace_returnedRoots_sourceOfWeight_eq hord
    hbaseAlpha hap hsum data hwSum hwNonneg n
  have hlower := data.sixNodeOneFaceCurrentLowerMovingNormal_sourceOfWeight_eq
    hord hbaseAlpha hap hsum hwSum hwNonneg n
  have hupper := data.sixNodeOneFaceCurrentUpperMovingNormal_sourceOfWeight_eq
    hord hbaseAlpha hap hsum hwSum hwNonneg n
  have hrlower := data.sixNodeOneFaceReturnedLowerMovingNormal_sourceOfWeight_eq
    hord hbaseAlpha hap hsum hwSum hwNonneg n
  have hrupper := data.sixNodeOneFaceReturnedUpperMovingNormal_sourceOfWeight_eq
    hord hbaseAlpha hap hsum hwSum hwNonneg n
  have hgap : sixNodeOneFaceCurrentGap lam base alpha pivot p = sigma n - rho n :=
    congrArg₂ (· - ·) hroots.2 hroots.1
  have hrgap : sixNodeOneFaceReturnedGap lam base alpha pivot p = sigmaReturn n - rhoReturn n :=
    congrArg₂ (· - ·) hrroots.2 hrroots.1
  have hv : p.2 ^ 2 = w n alpha := Real.sq_sqrt (hwNonneg n alpha)
  have hvOne : w n alpha ≤ 1 := by
    rw [← hwSum n]
    exact Finset.single_le_sum (fun i _ ↦ hwNonneg n i) (Finset.mem_univ alpha)
  simp only [Set.mem_ofPred_eq] at hx
  rw [hsample] at hx
  change 0 ≤ sixNodeOneFaceCoefficientPivotD upper lam base alpha pivot p → _ at hx
  have hsource : sixNodeOneFaceCoefficientDeletedSource upper lam base alpha pivot p =
      -(if upper then data.upperReturnedNormal n else data.lowerReturnedNormal n) /
          (sigmaReturn n - rhoReturn n) -
        (if upper then data.upperExceptionalPhysicalQ n else data.lowerExceptionalPhysicalQ n) := by
    cases upper
    · change -sixNodeOneFaceReturnedLowerMovingNormal lam base alpha pivot p /
          sixNodeOneFaceReturnedGap lam base alpha pivot p +
        sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p /
          sixNodeOneFaceCurrentGap lam base alpha pivot p = _
      rw [hrlower, hlower, hgap, hrgap]
      simp only [Bool.false_eq_true, ↓reduceIte, lowerExceptionalPhysicalQ]
      ring
    · change -sixNodeOneFaceReturnedUpperMovingNormal lam base alpha pivot p /
          sixNodeOneFaceReturnedGap lam base alpha pivot p +
        sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p /
          sixNodeOneFaceCurrentGap lam base alpha pivot p = _
      rw [hrupper, hupper, hgap, hrgap]
      simp only [↓reduceIte, upperExceptionalPhysicalQ]
      ring
  cases upper
  · change alpha = 1 at hselected
    have hd : sixNodeOneFaceCoefficientPivotD false lam base alpha pivot p =
        sixNodeLowerExceptionalPivotDissipation lam sigma n := by
      change sixNodeUpperRootGapWeight lam (sixNodeOneFaceCurrentUpperRoot lam base alpha pivot p) = _
      rw [hroots.2]
      rfl
    have ha : sixNodeOneFaceCoefficientPhysicalA false lam base alpha pivot p =
        data.lowerExceptionalPhysicalA n := congrArg Neg.neg hupper
    have hq : sixNodeOneFaceCoefficientPhysicalQ false lam base alpha pivot p =
        data.lowerExceptionalPhysicalQ n := by
      change -sixNodeOneFaceCurrentLowerMovingNormal lam base alpha pivot p /
        sixNodeOneFaceCurrentGap lam base alpha pivot p = _
      rw [hlower, hgap]
      rfl
    rw [hd, ha, hq, hv, hsource] at hx
    simpa only [faceCoefficientRawBoundAt, Bool.false_eq_true, ↓reduceIte, hselected] using
      hx (data.lowerExceptionalPivotDissipation_nonnegative n)
        (data.lowerExceptionalPivotDissipation_le_fixedGap_sq n) hvOne
  · change alpha = 4 at hselected
    have hd : sixNodeOneFaceCoefficientPivotD true lam base alpha pivot p =
        sixNodeUpperExceptionalPivotDissipation lam rho n := by
      change sixNodeLowerRootGapWeight lam (sixNodeOneFaceCurrentLowerRoot lam base alpha pivot p) = _
      rw [hroots.1]
      rfl
    have ha : sixNodeOneFaceCoefficientPhysicalA true lam base alpha pivot p =
        data.upperExceptionalPhysicalA n := congrArg Neg.neg hlower
    have hq : sixNodeOneFaceCoefficientPhysicalQ true lam base alpha pivot p =
        data.upperExceptionalPhysicalQ n := by
      change -sixNodeOneFaceCurrentUpperMovingNormal lam base alpha pivot p /
        sixNodeOneFaceCurrentGap lam base alpha pivot p = _
      rw [hupper, hgap]
      rfl
    rw [hd, ha, hq, hv, hsource] at hx
    simpa only [faceCoefficientRawBoundAt, ↓reduceIte, hselected] using
      hx (data.upperExceptionalPivotDissipation_nonnegative n)
        (data.upperExceptionalPivotDissipation_le_fixedGap_sq n) hvOne

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
