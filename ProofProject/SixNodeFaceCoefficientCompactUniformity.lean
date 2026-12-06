module

public import ProofProject.SixNodeFaceCoefficientRawBound
public import ProofProject.SixNodeCompletionCompactActualPrimaryUniformity

@[expose] public section


/-!
# Finite-cover assembly of the upper/lower estimates

A neighbourhood estimate at every cluster weight produces one positive
coercivity constant and common remainder bounds on the entire orbit tail.
No convergence of the weight sequence is used.
-/

namespace ProofProject

noncomputable section

open Filter Set
open scoped BigOperators Topology

set_option maxHeartbeats 8000000

namespace SixNodePseudoOrbitFactorSequenceData

theorem faceCoefficientRawBoundAt_mono
    {lam w rho sigma rhoReturn sigmaReturn}
    (data : SixNodePseudoOrbitFactorSequenceData lam w rho sigma rhoReturn sigmaReturn)
    (upper : Bool) {c M F K c' M' F' K' : ℝ} {n : ℕ}
    (h : data.faceCoefficientRawBoundAt upper c M F K n)
    (hc : c' ≤ c) (hM : M ≤ M') (hF : F ≤ F') (hK : K ≤ K') :
    data.faceCoefficientRawBoundAt upper c' M' F' K' n := by
  let d := if upper then sixNodeUpperExceptionalPivotDissipation lam rho n
    else sixNodeLowerExceptionalPivotDissipation lam sigma n
  let a := if upper then data.upperExceptionalPhysicalA n else data.lowerExceptionalPhysicalA n
  let q := if upper then data.upperExceptionalPhysicalQ n else data.lowerExceptionalPhysicalQ n
  let v := w n (if upper then 4 else 1)
  have hd : 0 ≤ d := by
    cases upper
    · exact data.lowerExceptionalPivotDissipation_nonnegative n
    · exact data.upperExceptionalPivotDissipation_nonnegative n
  have hv : 0 ≤ v := by
    have hpositive := (data.block n).weight_positive (0 : Fin 4) (if upper then 4 else 1)
    exact (show 0 < v by simpa [v, sixNodeCanonicalWeightOrbit] using hpositive).le
  have hb : 0 ≤ d * a ^ 2 := mul_nonneg hd (sq_nonneg _)
  have ht : 0 ≤ v * q ^ 2 := mul_nonneg hv (sq_nonneg _)
  have hm : 0 ≤ v * d * |a * q| := mul_nonneg (mul_nonneg hv hd) (abs_nonneg _)
  change (_ ≤ -c * (d * a ^ 2) + M * (v * d * |a * q|) + F * (v * q ^ 2)) ∧
    _ ≤ K * (d * a ^ 2 + v * q ^ 2) at h
  change (_ ≤ -c' * (d * a ^ 2) + M' * (v * d * |a * q|) + F' * (v * q ^ 2)) ∧
    _ ≤ K' * (d * a ^ 2 + v * q ^ 2)
  exact ⟨h.1.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_right (neg_le_neg hc) hb)
    (mul_le_mul_of_nonneg_right hM hm)) (mul_le_mul_of_nonneg_right hF ht)),
    h.2.trans (mul_le_mul_of_nonneg_right hK (add_nonneg hb ht))⟩

theorem exists_faceCoefficient_uniform_raw_bounds_of_local_at_clusters
    {lam w rho sigma rhoReturn sigmaReturn}
    (data : SixNodePseudoOrbitFactorSequenceData lam w rho sigma rhoReturn sigmaReturn)
    (upper : Bool)
    (hlocal : ∀ base : Fin 6 → ℝ, MapClusterPt base atTop w →
      ∃ U : Set (Fin 6 → ℝ), IsOpen U ∧ base ∈ U ∧
        ∃ c M F K : ℝ, 0 < c ∧ 0 ≤ M ∧ 0 ≤ F ∧ 0 ≤ K ∧
          ∀ n, w n ∈ U → data.faceCoefficientRawBoundAt upper c M F K n) :
    ∃ c M F K : ℝ, 0 < c ∧ 0 ≤ M ∧ 0 ≤ F ∧ 0 ≤ K ∧
      ∀ᶠ n in atTop, data.faceCoefficientRawBoundAt upper c M F K n := by
  classical
  let Cset : Set (Fin 6 → ℝ) := {v | MapClusterPt v atTop w}
  have hw : ∀ n, w n ∈ stdSimplex ℝ (Fin 6) := by
    intro n
    constructor
    · intro i
      have hp := (data.block n).weight_positive (0 : Fin 4) i
      exact (show 0 < w n i by simpa [sixNodeCanonicalWeightOrbit] using hp).le
    · simpa [sixNodeCanonicalWeightOrbit] using (data.block n).weight_sum (0 : Fin 4)
  have hCclosed : IsClosed Cset := isClosed_setOfPred_clusterPt
  have hCcompact : IsCompact Cset :=
    (isCompact_stdSimplex ℝ (Fin 6)).of_isClosed_subset hCclosed
      (fun v hv ↦ (isClosed_stdSimplex ℝ (Fin 6)).mem_of_mapClusterPt hv
        (Filter.Eventually.of_forall hw))
  have hCnonempty : Cset.Nonempty := by
    obtain ⟨v, _, phi, hphi, ht⟩ := (isCompact_stdSimplex ℝ (Fin 6)).tendsto_subseq hw
    exact ⟨v, ht.mapClusterPt.of_comp hphi.tendsto_atTop⟩
  have hcharts := fun center : Cset ↦ hlocal center.1 center.2
  choose U hU hcenter c M F K hc hM hF hK hbound using hcharts
  have hcover : Cset ⊆ ⋃ center : Cset, U center := by
    intro v hv
    exact mem_iUnion.mpr ⟨⟨v, hv⟩, hcenter ⟨v, hv⟩⟩
  obtain ⟨charts, hcoverFinite⟩ := hCcompact.elim_finite_subcover U hU hcover
  have hchartsNe : charts.Nonempty := by
    obtain ⟨v, hv⟩ := hCnonempty
    obtain ⟨center, hmem, _⟩ := mem_iUnion₂.mp (hcoverFinite hv)
    exact ⟨center, hmem⟩
  let c0 := charts.inf' hchartsNe c
  let M0 := ∑ center ∈ charts, M center
  let F0 := ∑ center ∈ charts, F center
  let K0 := ∑ center ∈ charts, K center
  have hc0 : 0 < c0 := (Finset.lt_inf'_iff _).2 (fun center _ ↦ hc center)
  have hM0 : 0 ≤ M0 := Finset.sum_nonneg (fun center _ ↦ hM center)
  have hF0 : 0 ≤ F0 := Finset.sum_nonneg (fun center _ ↦ hF center)
  have hK0 : 0 ≤ K0 := Finset.sum_nonneg (fun center _ ↦ hK center)
  let O : Set (Fin 6 → ℝ) := ⋃ center ∈ charts, U center
  have hO : IsOpen O := isOpen_iUnion fun center ↦ isOpen_iUnion fun _ ↦ hU center
  have heventual : ∀ᶠ n in atTop, w n ∈ O := by
    by_contra hnot
    have hbad : ∃ᶠ n in atTop, w n ∈ stdSimplex ℝ (Fin 6) ∩ Oᶜ :=
      (not_eventually.mp hnot).mono fun n hn ↦ ⟨hw n, hn⟩
    obtain ⟨v, hv, phi, hphi, ht⟩ :=
      ((isCompact_stdSimplex ℝ (Fin 6)).inter_right hO.isClosed_compl).tendsto_subseq' hbad
    exact hv.2 (hcoverFinite (ht.mapClusterPt.of_comp hphi.tendsto_atTop))
  refine ⟨c0, M0, F0, K0, hc0, hM0, hF0, hK0, ?_⟩
  filter_upwards [heventual] with n hn
  obtain ⟨center, hmem, hnU⟩ := mem_iUnion₂.mp hn
  exact data.faceCoefficientRawBoundAt_mono upper (hbound center n hnU)
    (Finset.inf'_le c hmem)
    (Finset.single_le_sum (fun i _ ↦ hM i) hmem)
    (Finset.single_le_sum (fun i _ ↦ hF i) hmem)
    (Finset.single_le_sum (fun i _ ↦ hK i) hmem)

end SixNodePseudoOrbitFactorSequenceData

end

end ProofProject
