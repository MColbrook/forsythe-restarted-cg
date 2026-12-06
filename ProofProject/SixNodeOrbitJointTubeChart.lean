module

public import ProofProject.SixNodeCompletionJointChartTail

@[expose] public section


/-!
# Uniform source tubes for the six-node joint factor charts

`SixNodeOrbitJointChartData` remembers that one particular orbit tangent is
in a selected joint chart.  Boundary Taylor arguments need the stronger fact
which the compact-cover construction actually proves: the selected chart
contains the whole common tangent ball over the moving base.  This file keeps
that information in an explicit existential package.
-/

namespace ProofProject

noncomputable section

open Filter Set

set_option maxHeartbeats 1000000

/-- The compact finite-cover theorem with its full uniform-ball conclusion
retained for an indexed family of moving bases. -/
theorem exists_sixNodeOrbitJointSourceTube_of_compact
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam)
    {K : Set (SixNodeCleanFixedSheetWeight lam)}
    (hK : IsCompact K) (hbaseK : ∀ n, base n ∈ K) :
    ∃ epsilon : ℝ, 0 < epsilon ∧
      ∃ center : ℕ → SixNodeCleanFixedSheetWeight lam,
        ∀ n (z : SixNodeProbabilityTangent), ‖z‖ < epsilon →
          SixNodeJointChartSource hlam (center n)
            (base n : Fin 6 → ℝ) z := by
  classical
  obtain ⟨epsilon, hepsilon, hsource⟩ :=
    exists_uniform_sixNodeJointFactorChart_source_radius_of_compact
      hlam hK
  have hcenter (n : ℕ) : ∃ c ∈ K,
      ∀ z : SixNodeProbabilityTangent, ‖z‖ < epsilon →
        SixNodeJointChartSource hlam c
          (base n : Fin 6 → ℝ) z :=
    hsource (base n) (hbaseK n)
  choose center hcenterK hcenterSource using hcenter
  exact ⟨epsilon, hepsilon, center, hcenterSource⟩

/-- Forget the uniform tube after checking that the actual tangent lies in
it. -/
theorem sixNodeOrbitJointChartData_of_sourceTube
    {lam : Fin 6 → ℝ} {hlam : Function.Injective lam}
    {v : ℕ → Fin 6 → ℝ}
    {hSum : ∀ n, ∑ i : Fin 6, v n i = 1}
    {base center : ℕ → SixNodeCleanFixedSheetWeight lam}
    {epsilon : ℝ}
    (hsource : ∀ n (z : SixNodeProbabilityTangent), ‖z‖ < epsilon →
      SixNodeJointChartSource hlam (center n)
        (base n : Fin 6 → ℝ) z)
    (hsmall : ∀ n,
      ‖SixNodeOrbitJointBaseData.tangent hSum base n‖ < epsilon) :
    SixNodeOrbitJointChartData hlam hSum base center := by
  intro n
  exact hsource n _ (hsmall n)

/-- Exact reconstruction through the selected joint chart for every
probability tangent in the retained common ball. -/
theorem sixNodeJointCoordinateWeight_eq_tangentWeight_of_sourceTube
    {lam : Fin 6 → ℝ} {hlam : Function.Injective lam}
    {base center : ℕ → SixNodeCleanFixedSheetWeight lam}
    {epsilon : ℝ}
    (hsource : ∀ n (z : SixNodeProbabilityTangent), ‖z‖ < epsilon →
      SixNodeJointChartSource hlam (center n)
        (base n : Fin 6 → ℝ) z)
    (n : ℕ) (z : SixNodeProbabilityTangent)
    (hz : ‖z‖ < epsilon) :
    sixNodeJointCoordinateWeight hlam
        (center n).property.1
        (center n).property.2.1
        (center n).property.2.2.1
        (center n).property.2.2.2
        (base n : Fin 6 → ℝ)
        (sixNodeExplicitFactorCoordinates lam
          (sixNodeTangentWeight (base n : Fin 6 → ℝ) z)) =
      sixNodeTangentWeight (base n : Fin 6 → ℝ) z := by
  let v : Fin 6 → ℝ :=
    sixNodeTangentWeight (base n : Fin 6 → ℝ) z
  have hvSum : ∑ i : Fin 6, v i = 1 := by
    dsimp only [v]
    simp only [sixNodeTangentWeight, Finset.sum_add_distrib]
    have hzsum := z.property
    change ∑ i : Fin 6, z.1 i = 0 at hzsum
    rw [(base n).property.2.1, hzsum, add_zero]
  have hbaseSum : ∑ i : Fin 6, (base n : Fin 6 → ℝ) i = 1 :=
    (base n).property.2.1
  have htangent : sixNodeProbabilityTangentBetween v
      (base n : Fin 6 → ℝ) hvSum hbaseSum = z := by
    apply Subtype.ext
    funext i
    simp [v, sixNodeProbabilityTangentBetween,
      sixNodeTangentWeight]
  apply sixNodeJointCoordinateWeight_eq_of_source
    hlam
    (center n).property.1
    (center n).property.2.1
    (center n).property.2.2.1
    (center n).property.2.2.2
    hvSum hbaseSum
    (sixNodeExplicitFactorCoordinates lam v) rfl
  rw [htangent]
  exact hsource n z hz

/-- If a joint chart contains the zero tangent over a clean moving base,
then its inverse and the canonical pointwise inverse reconstruct the same
weight germ.  This is the precise bridge which permits the checked
actual-return jets to be used in a finitely selected joint chart. -/
theorem eventually_sixNodeJointCoordinateWeight_eq_actualCoordinateWeight
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (base center : SixNodeCleanFixedSheetWeight lam)
    (hzero : SixNodeJointChartSource hlam center
      (base : Fin 6 → ℝ) 0) :
    sixNodeJointCoordinateWeight hlam
        center.property.1 center.property.2.1
        center.property.2.2.1 center.property.2.2.2
        (base : Fin 6 → ℝ) =ᶠ[nhds
          (sixNodeExplicitFactorCoordinates lam (base : Fin 6 → ℝ))]
      sixNodeActualCoordinateWeight hlam
        base.property.1 base.property.2.1
        base.property.2.2.1 base.property.2.2.2 := by
  let a := sixNodeExplicitFactorCoordinates lam (base : Fin 6 → ℝ)
  let W := sixNodeActualCoordinateWeight hlam
    base.property.1 base.property.2.1
    base.property.2.2.1 base.property.2.2.2
  let Inv := sixNodeActualFactorCoordinateLocalInverse hlam
    base.property.1 base.property.2.1
    base.property.2.2.1 base.property.2.2.2
  have hInv : Tendsto Inv (nhds a) (nhds 0) := by
    have h := (contDiffAt_sixNodeActualFactorCoordinateLocalInverse
      hlam base.property.1 base.property.2.1
      base.property.2.2.1 base.property.2.2.2).continuousAt
    change Tendsto Inv (nhds a) (nhds (Inv a)) at h
    have hInvBase : Inv a = 0 := by
      exact sixNodeActualFactorCoordinateLocalInverse_base
        hlam base.property.1 base.property.2.1
        base.property.2.2.1 base.property.2.2.2
    rw [hInvBase] at h
    exact h
  have hpair : Tendsto
      (fun x ↦ ((base : Fin 6 → ℝ), Inv x))
      (nhds a) (nhds ((base : Fin 6 → ℝ), 0)) :=
    tendsto_const_nhds.prodMk_nhds hInv
  have hsource : ∀ᶠ x in nhds a,
      ((base : Fin 6 → ℝ), Inv x) ∈
        (sixNodeCleanFixedSheetJointFactorChart hlam center).source := by
    exact hpair.eventually
      ((sixNodeCleanFixedSheetJointFactorChart hlam center).open_source.mem_nhds
        hzero)
  have hcoordinates : ∀ᶠ x in nhds a,
      sixNodeExplicitFactorCoordinates lam (W x) = x := by
    simpa only [W, a] using
      eventually_sixNodeExplicitFactorCoordinates_actualCoordinateWeight
        hlam base.property.1 base.property.2.1
        base.property.2.2.1 base.property.2.2.2
  filter_upwards [hsource, hcoordinates] with x hxsource hxcoordinates
  have hsumW : ∑ i : Fin 6, W x i = 1 := by
    exact sum_sixNodeActualCoordinateWeight hlam
      base.property.1 base.property.2.1
      base.property.2.2.1 base.property.2.2.2 x
  have htangent : sixNodeProbabilityTangentBetween (W x)
      (base : Fin 6 → ℝ) hsumW base.property.2.1 = Inv x := by
    apply Subtype.ext
    funext i
    simp [W, Inv, sixNodeActualCoordinateWeight,
      sixNodeProbabilityTangentBetween, sixNodeTangentWeight]
  apply sixNodeJointCoordinateWeight_eq_of_source
    hlam center.property.1 center.property.2.1
      center.property.2.2.1 center.property.2.2.2
      hsumW base.property.2.1 x hxcoordinates
  rw [htangent]
  exact hxsource

/-- Returned free quadratic coefficients obtained by reconstructing the
root-value fibre with an ordinary joint chart. -/
noncomputable def sixNodeJointActualReturnedQuadraticCoefficients
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (base center : SixNodeCleanFixedSheetWeight lam)
    (rho sigma : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (sixNodeExplicitFactorCoordinates lam
    (threeStepWeightReturn lam
      (sixNodeJointCoordinateWeight hlam
        center.property.1 center.property.2.1
        center.property.2.2.1 center.property.2.2.2
        (base : Fin 6 → ℝ)
        (sixNodeRootValueNormalFibre lam
          (base : Fin 6 → ℝ) rho sigma z)))).2.1

/-- Lower returned root in the joint reconstruction. -/
noncomputable def sixNodeJointActualReturnedLowerRoot
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (base center : SixNodeCleanFixedSheetWeight lam)
    (rho sigma : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  sixNodeLowerRootOfCoefficients
    (sixNodeJointActualReturnedQuadraticCoefficients
      hlam base center rho sigma z)

/-- Upper returned root in the joint reconstruction. -/
noncomputable def sixNodeJointActualReturnedUpperRoot
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (base center : SixNodeCleanFixedSheetWeight lam)
    (rho sigma : ℝ) (z : Fin 2 → ℝ) : ℝ :=
  sixNodeUpperRootOfCoefficients
    (sixNodeJointActualReturnedQuadraticCoefficients
      hlam base center rho sigma z)

/-- The joint-chart returned lower root has exactly the same germ as the
canonical actual returned lower root. -/
theorem eventually_sixNodeJointActualReturnedLowerRoot_eq_actual
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (base center : SixNodeCleanFixedSheetWeight lam)
    (hzero : SixNodeJointChartSource hlam center
      (base : Fin 6 → ℝ) 0)
    (rho sigma : ℝ) :
    sixNodeJointActualReturnedLowerRoot
        hlam base center rho sigma =ᶠ[nhds 0]
      sixNodeActualReturnedLowerRoot hlam
        base.property.1 base.property.2.1
        base.property.2.2.1 base.property.2.2.2 rho sigma := by
  let a := sixNodeExplicitFactorCoordinates lam (base : Fin 6 → ℝ)
  let g : (Fin 2 → ℝ) → SixNodeFactorCoordinateSpace := fun z ↦
    sixNodeRootValueNormalFibre lam
      (base : Fin 6 → ℝ) rho sigma z
  have hg : Tendsto g (nhds 0) (nhds a) := by
    have hcont := (hasFDerivAt_sixNodeRootValueNormalFibre
      lam (base : Fin 6 → ℝ) rho sigma).continuousAt
    change Tendsto g (nhds 0) (nhds (g 0)) at hcont
    have hgzero : g 0 = a := by
      exact sixNodeRootValueNormalFibre_zero
        lam (base : Fin 6 → ℝ) rho sigma
    rw [hgzero] at hcont
    exact hcont
  have hweight :=
    eventually_sixNodeJointCoordinateWeight_eq_actualCoordinateWeight
      hlam base center hzero
  have hpull := hg.eventually hweight
  filter_upwards [hpull] with z hz
  simp only [sixNodeJointActualReturnedLowerRoot,
    sixNodeJointActualReturnedQuadraticCoefficients,
    sixNodeActualReturnedLowerRoot,
    sixNodeActualReturnedQuadraticCoefficients,
    sixNodeActualFactorCoordinateReturn]
  rw [hz]

/-- Upper-root analogue of the preceding germ identity. -/
theorem eventually_sixNodeJointActualReturnedUpperRoot_eq_actual
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (base center : SixNodeCleanFixedSheetWeight lam)
    (hzero : SixNodeJointChartSource hlam center
      (base : Fin 6 → ℝ) 0)
    (rho sigma : ℝ) :
    sixNodeJointActualReturnedUpperRoot
        hlam base center rho sigma =ᶠ[nhds 0]
      sixNodeActualReturnedUpperRoot hlam
        base.property.1 base.property.2.1
        base.property.2.2.1 base.property.2.2.2 rho sigma := by
  let a := sixNodeExplicitFactorCoordinates lam (base : Fin 6 → ℝ)
  let g : (Fin 2 → ℝ) → SixNodeFactorCoordinateSpace := fun z ↦
    sixNodeRootValueNormalFibre lam
      (base : Fin 6 → ℝ) rho sigma z
  have hg : Tendsto g (nhds 0) (nhds a) := by
    have hcont := (hasFDerivAt_sixNodeRootValueNormalFibre
      lam (base : Fin 6 → ℝ) rho sigma).continuousAt
    change Tendsto g (nhds 0) (nhds (g 0)) at hcont
    have hgzero : g 0 = a := by
      exact sixNodeRootValueNormalFibre_zero
        lam (base : Fin 6 → ℝ) rho sigma
    rw [hgzero] at hcont
    exact hcont
  have hweight :=
    eventually_sixNodeJointCoordinateWeight_eq_actualCoordinateWeight
      hlam base center hzero
  have hpull := hg.eventually hweight
  filter_upwards [hpull] with z hz
  simp only [sixNodeJointActualReturnedUpperRoot,
    sixNodeJointActualReturnedQuadraticCoefficients,
    sixNodeActualReturnedUpperRoot,
    sixNodeActualReturnedQuadraticCoefficients,
    sixNodeActualFactorCoordinateReturn]
  rw [hz]

/-- Smoothness of the selected joint-chart lower-root return follows from
the germ identification, with no derivative computation repeated. -/
theorem contDiffAt_sixNodeJointActualReturnedLowerRoot
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (base center : SixNodeCleanFixedSheetWeight lam)
    (hzero : SixNodeJointChartSource hlam center
      (base : Fin 6 → ℝ) 0)
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam (base : Fin 6 → ℝ) =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    ContDiffAt ℝ ⊤
      (sixNodeJointActualReturnedLowerRoot
        hlam base center rho sigma) 0 := by
  apply (contDiffAt_sixNodeActualReturnedLowerRoot
    hlam base.property.1 base.property.2.1
      base.property.2.2.1 base.property.2.2.2 hK hrs).congr_of_eventuallyEq
  exact eventually_sixNodeJointActualReturnedLowerRoot_eq_actual
    hlam base center hzero rho sigma

/-- Smoothness of the selected joint-chart upper-root return. -/
theorem contDiffAt_sixNodeJointActualReturnedUpperRoot
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (base center : SixNodeCleanFixedSheetWeight lam)
    (hzero : SixNodeJointChartSource hlam center
      (base : Fin 6 → ℝ) 0)
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam (base : Fin 6 → ℝ) =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrs : rho < sigma) :
    ContDiffAt ℝ ⊤
      (sixNodeJointActualReturnedUpperRoot
        hlam base center rho sigma) 0 := by
  apply (contDiffAt_sixNodeActualReturnedUpperRoot
    hlam base.property.1 base.property.2.1
      base.property.2.2.1 base.property.2.2.2 hK hrs).congr_of_eventuallyEq
  exact eventually_sixNodeJointActualReturnedUpperRoot_eq_actual
    hlam base center hzero rho sigma

/-- Exact lower-root first jet in an arbitrary selected joint chart. -/
theorem sixNodeJointActualReturnedLowerRoot_fderiv_apply_eq_gap_principal
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (base center : SixNodeCleanFixedSheetWeight lam)
    (hzero : SixNodeJointChartSource hord.injective center
      (base : Fin 6 → ℝ) 0)
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam (base : Fin 6 → ℝ) =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (e : Fin 2 → ℝ) :
    fderiv ℝ
        (sixNodeJointActualReturnedLowerRoot
          hord.injective base center rho sigma) 0 e =
      sixNodeLowerRootGapWeight lam rho *
        sixNodeLowerRootPrincipalCoefficient
          lam (base : Fin 6 → ℝ) rho sigma * e 0 := by
  have hlocal := eventually_sixNodeJointActualReturnedLowerRoot_eq_actual
    hord.injective base center hzero rho sigma
  rw [hlocal.fderiv_eq]
  exact sixNodeActualReturnedLowerRoot_fderiv_apply_eq_gap_principal
    hord base.property.1 base.property.2.1
      base.property.2.2.1 base.property.2.2.2
      hK hrho hsigma e

/-- Exact upper-root first jet in an arbitrary selected joint chart. -/
theorem sixNodeJointActualReturnedUpperRoot_fderiv_apply_eq_gap_principal
    {lam : Fin 6 → ℝ} (hord : SixNodeStrictOrder lam)
    (base center : SixNodeCleanFixedSheetWeight lam)
    (hzero : SixNodeJointChartSource hord.injective center
      (base : Fin 6 → ℝ) 0)
    {rho sigma : ℝ}
    (hK : sixNodeExplicitRecoveredQuadratic lam (base : Fin 6 → ℝ) =
      (Polynomial.X - Polynomial.C rho) *
        (Polynomial.X - Polynomial.C sigma))
    (hrho : rho ∈ Ioo (lam 1) (lam 2))
    (hsigma : sigma ∈ Ioo (lam 3) (lam 4))
    (e : Fin 2 → ℝ) :
    fderiv ℝ
        (sixNodeJointActualReturnedUpperRoot
          hord.injective base center rho sigma) 0 e =
      sixNodeUpperRootGapWeight lam sigma *
        sixNodeUpperRootPrincipalCoefficient
          lam (base : Fin 6 → ℝ) rho sigma * e 1 := by
  have hlocal := eventually_sixNodeJointActualReturnedUpperRoot_eq_actual
    hord.injective base center hzero rho sigma
  rw [hlocal.fderiv_eq]
  exact sixNodeActualReturnedUpperRoot_fderiv_apply_eq_gap_principal
    hord base.property.1 base.property.2.1
      base.property.2.2.1 base.property.2.2.2
      hK hrho hsigma e

/-- A convergent clean-base sequence and a tangent tending to zero enter an
indexed joint source tube after one shift. THIS conclusion retains the whole common tangent ball. -/
theorem exists_shifted_sixNodeOrbitJointSourceTube_of_tendsto_cleanBase
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {v : ℕ → Fin 6 → ℝ}
    (hSum : ∀ n, ∑ i : Fin 6, v n i = 1)
    (base : ℕ → SixNodeCleanFixedSheetWeight lam)
    (baseData : SixNodeOrbitJointBaseData lam v base)
    {baseLimit : SixNodeCleanFixedSheetWeight lam}
    (hbase : Tendsto base Filter.atTop (nhds baseLimit))
    (htangent : Tendsto
      (fun n ↦ SixNodeOrbitJointBaseData.tangent hSum base n)
      Filter.atTop (nhds 0)) :
    ∃ N : ℕ, ∃ epsilon : ℝ, 0 < epsilon ∧
      ∃ center : ℕ → SixNodeCleanFixedSheetWeight lam,
        SixNodeOrbitJointBaseData lam
            (fun n ↦ v (N + n)) (fun n ↦ base (N + n)) ∧
        (∀ n (z : SixNodeProbabilityTangent), ‖z‖ < epsilon →
          SixNodeJointChartSource hlam (center n)
            (base (N + n) : Fin 6 → ℝ) z) ∧
        (∀ n,
          ‖SixNodeOrbitJointBaseData.tangent
            (fun n ↦ hSum (N + n)) (fun n ↦ base (N + n)) n‖ <
              epsilon) ∧
        SixNodeOrbitJointChartData hlam
          (fun n ↦ hSum (N + n)) (fun n ↦ base (N + n)) center := by
  let K : Set (SixNodeCleanFixedSheetWeight lam) :=
    insert baseLimit (Set.range base)
  have hK : IsCompact K := hbase.isCompact_insert_range
  have hbaseK (n : ℕ) : base n ∈ K :=
    Set.mem_insert_iff.mpr (Or.inr ⟨n, rfl⟩)
  obtain ⟨epsilon, hepsilon, centerAll, hsourceAll⟩ :=
    exists_sixNodeOrbitJointSourceTube_of_compact
      hlam base hK hbaseK
  have hsmall : ∀ᶠ n in Filter.atTop,
      ‖SixNodeOrbitJointBaseData.tangent hSum base n‖ < epsilon := by
    have hball := htangent.eventually
      (Metric.ball_mem_nhds (0 : SixNodeProbabilityTangent) hepsilon)
    simpa only [Metric.mem_ball, dist_zero_right] using hball
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsmall
  let center : ℕ → SixNodeCleanFixedSheetWeight lam :=
    fun n ↦ centerAll (N + n)
  have hsource : ∀ n (z : SixNodeProbabilityTangent), ‖z‖ < epsilon →
      SixNodeJointChartSource hlam (center n)
        (base (N + n) : Fin 6 → ℝ) z := by
    intro n z hz
    exact hsourceAll (N + n) z hz
  have hsmallTail : ∀ n,
      ‖SixNodeOrbitJointBaseData.tangent
        (fun n ↦ hSum (N + n)) (fun n ↦ base (N + n)) n‖ <
          epsilon := by
    intro n
    simpa only [SixNodeOrbitJointBaseData.tangent] using
      hN (N + n) (Nat.le_add_right N n)
  have hbaseDataTail : SixNodeOrbitJointBaseData lam
      (fun n ↦ v (N + n)) (fun n ↦ base (N + n)) := by
    intro n
    exact baseData (N + n)
  have hjoint : SixNodeOrbitJointChartData hlam
      (fun n ↦ hSum (N + n)) (fun n ↦ base (N + n)) center :=
    sixNodeOrbitJointChartData_of_sourceTube hsource hsmallTail
  exact ⟨N, epsilon, hepsilon, center, hbaseDataTail,
    hsource, hsmallTail, hjoint⟩

end

end ProofProject
