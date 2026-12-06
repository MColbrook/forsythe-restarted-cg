module

public import ProofProject.SixNodeMovingSheetNormalForm
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Topology.Instances.Matrix

@[expose] public section


/-!
# Openness of the moving six-node clean chart

This module supplies the two point-set-topological facts left explicit by
`SixNodeMovingSheetNormalForm`:

* coprimality of the two canonical cubics persists near a positive clean
 fixed-sheet weight, hence also along the recentered fixed-base weight;
* for every fixed clean base, a metric neighbourhood of that base
 has its between-weight probability tangent of the associated
 local factor chart.

The source neighbourhood is pointwise in the clean base. The inverse
function theorem used to construct the chart does not expose a continuously
varying or uniform source radius as the base moves.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped Topology BigOperators

/-- A fixed-degree polynomial resultant is continuous at a point whenever
all coefficients of the two polynomial families are continuous there. -/
theorem continuousAt_polynomial_resultant_of_continuousAt_coefficients
    {X : Type*} [TopologicalSpace X] {x : X}
    (f g : X → Polynomial ℝ) (m n : ℕ)
    (hf : ∀ k : ℕ, ContinuousAt (fun y ↦ (f y).coeff k) x)
    (hg : ∀ k : ℕ, ContinuousAt (fun y ↦ (g y).coeff k) x) :
    ContinuousAt (fun y ↦ Polynomial.resultant (f y) (g y) m n) x := by
  unfold Polynomial.resultant
  apply continuous_id.matrix_det.continuousAt.comp
  let A : X → Fin (m + n) → Fin (m + n) → ℝ := fun y i j ↦
    Fin.addCases
      (fun j₁ ↦ if (i : ℕ) ∈ Set.Icc (j₁ : ℕ) (j₁ + n)
        then (g y).coeff ((i : ℕ) - (j₁ : ℕ)) else 0)
      (fun j₁ ↦ if (i : ℕ) ∈ Set.Icc (j₁ : ℕ) (j₁ + m)
        then (f y).coeff ((i : ℕ) - (j₁ : ℕ)) else 0) j
  change ContinuousAt (fun y ↦ Matrix.of (A y)) x
  apply (show ContinuousAt (fun y ↦ Matrix.of (A y)) x ↔
      ContinuousAt A x from Iff.rfl).2
  rw [continuousAt_pi]
  intro i
  rw [continuousAt_pi]
  intro j
  induction j using Fin.addCases with
  | left j₁ =>
      simp only [A, Fin.addCases_left]
      split_ifs
      · exact hg ((i : ℕ) - (j₁ : ℕ))
      · exact continuousAt_const
  | right j₁ =>
      simp only [A, Fin.addCases_right]
      split_ifs
      · exact hf ((i : ℕ) - (j₁ : ℕ))
      · exact continuousAt_const

/-- At a positive fixed-sheet weight, the degree-three resultant of the
current and next canonical cubics varies continuously with the weight. -/
theorem continuousAt_sixNodeCanonicalCubic_next_resultant
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w)) :
    ContinuousAt
      (fun v : Fin 6 → ℝ ↦
        Polynomial.resultant
          (sixNodeCanonicalCubic lam v)
          (sixNodeCanonicalCubic lam (threeStepWeightMap lam v)) 3 3) w := by
  have hdet := sixNode_finiteMomentGram_three_det_ne_zero hlam hw
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hnext :=
    sixNode_threeStepWeightMap_positive_of_positive_fixedSheet hlam hw hfixed
  have hdetNext := sixNode_finiteMomentGram_three_det_ne_zero hlam hnext
  have hmap : ContDiffAt ℝ ⊤ (threeStepWeightMap lam) w :=
    contDiffAt_threeStepWeightMap lam hdet hHpos.ne'
  apply continuousAt_polynomial_resultant_of_continuousAt_coefficients
  · intro k
    exact (contDiffAt_sixNodeCanonicalCubic_coeff hdet k).continuousAt
  · intro k
    exact ((contDiffAt_sixNodeCanonicalCubic_coeff hdetNext k).comp w hmap).continuousAt

/-- Coprimality of the current and next canonical cubics is an open
condition at a positive clean fixed-sheet weight.  The proof uses a
fixed `3 × 3` resultant rather than the discontinuous default degree
parameters. -/
theorem eventually_sixNodeCanonicalCubics_coprime_of_positive_cleanFixedSheet
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    ∀ᶠ v in nhds w,
      IsCoprime (sixNodeCanonicalCubic lam v)
        (sixNodeCanonicalCubic lam (threeStepWeightMap lam v)) := by
  let R : (Fin 6 → ℝ) → ℝ := fun v ↦
    Polynomial.resultant
      (sixNodeCanonicalCubic lam v)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam v)) 3 3
  have hRcontinuous : ContinuousAt R w := by
    simpa only [R] using
      continuousAt_sixNodeCanonicalCubic_next_resultant hlam hw hfixed
  have hRw : R w ≠ 0 := by
    have h := Polynomial.resultant_ne_zero
      (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)) hcoprime
    simpa only [R,
      (sixNodeCanonicalCubic_isMonicOfDegree lam w).natDegree_eq,
      (sixNodeCanonicalCubic_isMonicOfDegree lam
        (threeStepWeightMap lam w)).natDegree_eq] using h
  filter_upwards [hRcontinuous.eventually_ne hRw] with v hv
  let P := sixNodeCanonicalCubic lam v
  let Q := sixNodeCanonicalCubic lam (threeStepWeightMap lam v)
  have hP : Polynomial.IsMonicOfDegree P 3 := by
    simpa only [P] using sixNodeCanonicalCubic_isMonicOfDegree lam v
  have hQ : Polynomial.IsMonicOfDegree Q 3 := by
    simpa only [Q] using
      sixNodeCanonicalCubic_isMonicOfDegree lam (threeStepWeightMap lam v)
  have hv' : Polynomial.resultant P Q ≠ 0 := by
    simpa only [R, P, Q, hP.natDegree_eq, hQ.natDegree_eq] using hv
  by_contra hnot
  have hzero : Polynomial.resultant P Q = 0 :=
    Polynomial.resultant_eq_zero_iff.mpr
      ⟨Or.inl hP.monic.ne_zero, hnot⟩
  exact hv' hzero

/-- The fixed-base weight reconstructed from a nearby original-chart
coordinate tends to the original clean fixed weight. -/
theorem tendsto_sixNodeActualCoordinateFixedBase_weight
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    Tendsto
      (fun x ↦ sixNodeActualCoordinateWeight
        hlam hw hsum hfixed hcoprime
          (sixNodeFactorCoordinateFixedBase x))
      (nhds (sixNodeExplicitFactorCoordinates lam w)) (nhds w) := by
  let a := sixNodeExplicitFactorCoordinates lam w
  have hbaseA : sixNodeFactorCoordinateFixedBase a = a := by
    simpa only [a] using
      sixNodeFactorCoordinateFixedBase_explicit_fixedSheet hlam hw hfixed
  have hfixedBaseTendsto : Tendsto sixNodeFactorCoordinateFixedBase
      (nhds a) (nhds a) := by
    have h : Tendsto sixNodeFactorCoordinateFixedBase (nhds a)
        (nhds (sixNodeFactorCoordinateFixedBase a)) :=
      continuous_sixNodeFactorCoordinateFixedBase.continuousAt.tendsto
    change Tendsto sixNodeFactorCoordinateFixedBase (nhds a)
      (nhds (sixNodeFactorCoordinateFixedBase a)) at h
    simpa only [hbaseA] using h
  have hweight :=
    (contDiffAt_sixNodeActualCoordinateWeight
      hlam hw hsum hfixed hcoprime).continuousAt.tendsto
  have hcomp := hweight.comp hfixedBaseTendsto
  simpa only [a, Function.comp_def,
    sixNodeActualCoordinateWeight_base
      hlam hw hsum hfixed hcoprime] using hcomp

/-- Recentered coprimality is eventually preserved in the original clean
factor chart.  Together with
`eventually_sixNodeActualCoordinate_recenter_data`, this supplies every
algebraic hypothesis required to construct the moving clean chart. -/
theorem eventually_sixNodeActualCoordinateFixedBase_coprime
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    ∀ᶠ x in nhds (sixNodeExplicitFactorCoordinates lam w),
      let baseWeight := sixNodeActualCoordinateWeight
        hlam hw hsum hfixed hcoprime
          (sixNodeFactorCoordinateFixedBase x)
      IsCoprime (sixNodeCanonicalCubic lam baseWeight)
        (sixNodeCanonicalCubic lam
          (threeStepWeightMap lam baseWeight)) := by
  have hbaseTendsto := tendsto_sixNodeActualCoordinateFixedBase_weight
    hlam hw hsum hfixed hcoprime
  exact hbaseTendsto.eventually
    (eventually_sixNodeCanonicalCubics_coprime_of_positive_cleanFixedSheet
      hlam hw hfixed hcoprime)

/-- Every fixed clean base has a positive ambient-weight radius on which
the between-weight probability tangent lies of its local
factor chart. This is the precise pointwise neighbourhood form of the
cross-chart overlap condition. -/
theorem exists_sixNodeLocalFactorChart_source_radius
    {lam baseWeight : Fin 6 → ℝ}
    (hlam : Function.Injective lam)
    (hbasePos : ∀ i, 0 < baseWeight i)
    (hbaseSum : ∑ i : Fin 6, baseWeight i = 1)
    (hbaseFixed : sixNodeCanonicalCubic lam baseWeight *
          sixNodeCanonicalCubic lam
            (threeStepWeightMap lam baseWeight) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam baseWeight))
    (hbaseCoprime : IsCoprime
      (sixNodeCanonicalCubic lam baseWeight)
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam baseWeight))) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ (v : Fin 6 → ℝ) (hvSum : ∑ i : Fin 6, v i = 1),
        ‖v - baseWeight‖ < ε →
          sixNodeProbabilityTangentBetween
              v baseWeight hvSum hbaseSum ∈
            (sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
              hlam hbasePos hbaseSum hbaseFixed hbaseCoprime).source := by
  let e := sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
    hlam hbasePos hbaseSum hbaseFixed hbaseCoprime
  have hzero : (0 : SixNodeProbabilityTangent) ∈ e.source := by
    exact zero_mem_sixNodeLocalFactorCoordinateHomeomorph_source
      hlam hbasePos hbaseSum hbaseFixed hbaseCoprime
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp e.open_source 0 hzero
  refine ⟨ε, hε, ?_⟩
  intro v hvSum hv
  apply hball
  simp only [Metric.mem_ball, dist_zero_right]
  change ‖v - baseWeight‖ < ε
  exact hv

/-- Neighbourhoods of a moving base point in the pointwise inverse-function charts.  Near the original clean state, the
recentered weight is itself clean and comes with a positive (base-dependent)
radius whose entire normalized ambient-weight ball maps into the recentered
chart source.  The two exact coordinate identities needed by the moving
normal-form theorem are retained in the package. -/
theorem eventually_sixNodeActualCoordinateFixedBase_cleanChart_source_radius
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    ∀ᶠ x in nhds (sixNodeExplicitFactorCoordinates lam w),
      let v := sixNodeActualCoordinateWeight
        hlam hw hsum hfixed hcoprime x
      let baseWeight := sixNodeActualCoordinateWeight
        hlam hw hsum hfixed hcoprime
          (sixNodeFactorCoordinateFixedBase x)
      sixNodeExplicitFactorCoordinates lam v = x ∧
        sixNodeExplicitFactorCoordinates lam baseWeight =
          sixNodeFactorCoordinateFixedBase x ∧
        ∃ (hbasePos : ∀ i, 0 < baseWeight i)
          (hbaseSum : ∑ i : Fin 6, baseWeight i = 1)
          (hbaseFixed : sixNodeCanonicalCubic lam baseWeight *
                sixNodeCanonicalCubic lam
                  (threeStepWeightMap lam baseWeight) =
              sixNodeNodalPolynomial lam +
                Polynomial.C (threeStepWeightEnergy lam baseWeight))
          (hbaseCoprime : IsCoprime
            (sixNodeCanonicalCubic lam baseWeight)
            (sixNodeCanonicalCubic lam
              (threeStepWeightMap lam baseWeight))),
          ∃ ε : ℝ, 0 < ε ∧
            ∀ (u : Fin 6 → ℝ) (huSum : ∑ i : Fin 6, u i = 1),
              ‖u - baseWeight‖ < ε →
                sixNodeProbabilityTangentBetween
                    u baseWeight huSum hbaseSum ∈
                  (sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
                    hlam hbasePos hbaseSum hbaseFixed
                      hbaseCoprime).source := by
  have hdata := eventually_sixNodeActualCoordinate_recenter_data
    hlam hw hsum hfixed hcoprime
  have hcoprimeBase := eventually_sixNodeActualCoordinateFixedBase_coprime
    hlam hw hsum hfixed hcoprime
  filter_upwards [hdata, hcoprimeBase] with x hx hxcoprime
  dsimp only at hx hxcoprime ⊢
  obtain ⟨hvCoordinates, hbaseCoordinates, hbasePos,
    hbaseSum, hbaseFixed⟩ := hx
  refine ⟨hvCoordinates, hbaseCoordinates, hbasePos,
    hbaseSum, hbaseFixed, hxcoprime, ?_⟩
  exact exists_sixNodeLocalFactorChart_source_radius
    hlam hbasePos hbaseSum hbaseFixed hxcoprime

end

end ProofProject
