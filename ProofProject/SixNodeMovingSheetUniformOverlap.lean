module

public import ProofProject.SixNodeMovingSheetOpenness
public import Mathlib.Topology.Compactness.Compact

@[expose] public section


/-!
# Parameterized source neighbourhoods for moving six-node charts

The ordinary inverse-function theorem constructs each local chart separately.
This module isolates the exact additional topological datum needed to pass
from those pointwise charts to a moving or compact-uniform overlap statement:
openness of the graph of their source sets.
-/

namespace ProofProject

noncomputable section

open Filter Set Polynomial
open scoped Topology BigOperators

/-- The graph of the sources of a parameterized family of open partial
homeomorphisms. Each vertical fibre is open automatically; openness of the
whole graph is the parameterized inverse-function input. -/
def movingOpenPartialHomeomorphSourceGraph
    {B E F : Type*} [TopologicalSpace B] [TopologicalSpace E]
    [TopologicalSpace F]
    (e : B → OpenPartialHomeomorph E F) : Set (B × E) :=
  {p | p.2 ∈ (e p.1).source}

/-- A curve of parameters and points eventually lies in the moving source
as soon as it tends to a point at which the parameterized source graph is a
neighbourhood.  This is the weakest local point-set-topological hypothesis
needed for moving source membership. -/
theorem eventually_mem_movingOpenPartialHomeomorph_source_of_sourceGraph_nhds
    {B E F X : Type*} [TopologicalSpace B] [TopologicalSpace E]
    [TopologicalSpace F] {l : Filter X}
    (e : B → OpenPartialHomeomorph E F)
    {b₀ : B} {z₀ : E} {b : X → B} {z : X → E}
    (hb : Tendsto b l (nhds b₀)) (hz : Tendsto z l (nhds z₀))
    (hgraph : movingOpenPartialHomeomorphSourceGraph e ∈
      nhds (b₀, z₀)) :
    ∀ᶠ x in l, z x ∈ (e (b x)).source := by
  exact (hb.prodMk_nhds hz).eventually hgraph

/-- If the source graph is open and contains `K × {0}` for a compact
parameter set `K`, then all charts over `K` contain one common ball about
zero.  This is the compact-uniform conclusion supplied by Mathlib's
`generalized_tube_lemma`. -/
theorem exists_uniform_movingOpenPartialHomeomorph_source_radius_of_compact
    {B E F : Type*} [TopologicalSpace B] [PseudoMetricSpace E] [Zero E]
    [TopologicalSpace F]
    (e : B → OpenPartialHomeomorph E F) {K : Set B}
    (hK : IsCompact K)
    (hgraph : IsOpen (movingOpenPartialHomeomorphSourceGraph e))
    (hzero : ∀ b ∈ K, (0 : E) ∈ (e b).source) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ b ∈ K, Metric.ball (0 : E) ε ⊆ (e b).source := by
  have hKzero : K ×ˢ ({0} : Set E) ⊆
      movingOpenPartialHomeomorphSourceGraph e := by
    rintro ⟨b, z⟩ ⟨hb, hz⟩
    have hz' : z = 0 := by simpa only [Set.mem_singleton_iff] using hz
    subst z
    exact hzero b hb
  obtain ⟨U, V, hUopen, hVopen, hKU, hzeroV, hUV⟩ :=
    generalized_tube_lemma hK isCompact_singleton hgraph hKzero
  have hzeroMem : (0 : E) ∈ V := hzeroV (Set.mem_singleton 0)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVopen 0 hzeroMem
  refine ⟨ε, hε, ?_⟩
  intro b hb z hz
  have hzV : z ∈ V := hball hz
  have hmem := hUV (show (b, z) ∈ U ×ˢ V from ⟨hKU hb, hzV⟩)
  exact hmem

/-- The proof-free predicate defining a positive, normalized, coprime
six-node fixed-sheet base. -/
def SixNodeCleanFixedSheetWeightCondition
    (lam baseWeight : Fin 6 → ℝ) : Prop :=
  (∀ i, 0 < baseWeight i) ∧
    (∑ i : Fin 6, baseWeight i = 1) ∧
    (sixNodeCanonicalCubic lam baseWeight *
          sixNodeCanonicalCubic lam
            (threeStepWeightMap lam baseWeight) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam baseWeight)) ∧
    IsCoprime (sixNodeCanonicalCubic lam baseWeight)
      (sixNodeCanonicalCubic lam
        (threeStepWeightMap lam baseWeight))

/-- Clean fixed-sheet weights, with the topology induced from the ambient
finite-dimensional weight space. -/
abbrev SixNodeCleanFixedSheetWeight (lam : Fin 6 → ℝ) :=
  {baseWeight : Fin 6 → ℝ //
    SixNodeCleanFixedSheetWeightCondition lam baseWeight}

/-- The existing pointwise inverse-function chart, viewed as a family over
the space of clean fixed-sheet weights. -/
noncomputable def sixNodeCleanFixedSheetLocalFactorChart
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (b : SixNodeCleanFixedSheetWeight lam) :
    OpenPartialHomeomorph SixNodeProbabilityTangent
      SixNodeFactorCoordinateSpace :=
  sixNodeLocalFactorCoordinateHomeomorph_of_cleanFixedSheet
    hlam b.property.1 b.property.2.1 b.property.2.2.1 b.property.2.2.2

theorem zero_mem_sixNodeCleanFixedSheetLocalFactorChart_source
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    (b : SixNodeCleanFixedSheetWeight lam) :
    (0 : SixNodeProbabilityTangent) ∈
      (sixNodeCleanFixedSheetLocalFactorChart hlam b).source := by
  exact zero_mem_sixNodeLocalFactorCoordinateHomeomorph_source
    hlam b.property.1 b.property.2.1 b.property.2.2.1 b.property.2.2.2

/-- Conditional compact-uniform source radius for the actual six-node chart
family.  The sole extra input is openness of the parameterized source graph;
all zero-section membership hypotheses follow from the pointwise inverse
function theorem. -/
theorem exists_uniform_sixNodeCleanFixedSheetLocalFactorChart_source_radius
    {lam : Fin 6 → ℝ} (hlam : Function.Injective lam)
    {K : Set (SixNodeCleanFixedSheetWeight lam)}
    (hK : IsCompact K)
    (hgraph : IsOpen (movingOpenPartialHomeomorphSourceGraph
      (sixNodeCleanFixedSheetLocalFactorChart hlam))) :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ b ∈ K, Metric.ball (0 : SixNodeProbabilityTangent) ε ⊆
        (sixNodeCleanFixedSheetLocalFactorChart hlam b).source := by
  apply exists_uniform_movingOpenPartialHomeomorph_source_radius_of_compact
    (sixNodeCleanFixedSheetLocalFactorChart hlam) hK hgraph
  intro b hb
  exact zero_mem_sixNodeCleanFixedSheetLocalFactorChart_source hlam b

/-- Package a supplied clean fixed-sheet weight as a point of the clean-base
parameter space. -/
def sixNodeCleanFixedSheetWeightOf
    {lam w : Fin 6 → ℝ}
    (hw : ∀ i, 0 < w i) (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w))) :
    SixNodeCleanFixedSheetWeight lam :=
  ⟨w, hw, hsum, hfixed, hcoprime⟩

/-- A total clean-base-valued version of the recentered reconstructed weight.
Off the eventual clean locus it falls back to the original clean base; this
branch is irrelevant in a neighbourhood of the original coordinate. -/
noncomputable def sixNodeRecenteredCleanFixedSheetWeight
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (x : SixNodeFactorCoordinateSpace) :
    SixNodeCleanFixedSheetWeight lam := by
  classical
  let baseWeight := sixNodeActualCoordinateWeight
    hlam hw hsum hfixed hcoprime (sixNodeFactorCoordinateFixedBase x)
  exact if hbase : SixNodeCleanFixedSheetWeightCondition lam baseWeight then
      ⟨baseWeight, hbase⟩
    else
      sixNodeCleanFixedSheetWeightOf hw hsum hfixed hcoprime

/-- The actual between-weight tangent joining the original-chart
reconstruction at `x` to its fixed-base reconstruction. -/
noncomputable def sixNodeRecenteredBetweenTangent
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (x : SixNodeFactorCoordinateSpace) : SixNodeProbabilityTangent :=
  sixNodeProbabilityTangentBetween
    (sixNodeActualCoordinateWeight
      hlam hw hsum hfixed hcoprime x)
    (sixNodeActualCoordinateWeight
      hlam hw hsum hfixed hcoprime
        (sixNodeFactorCoordinateFixedBase x))
    (sum_sixNodeActualCoordinateWeight
      hlam hw hsum hfixed hcoprime x)
    (sum_sixNodeActualCoordinateWeight
      hlam hw hsum hfixed hcoprime
        (sixNodeFactorCoordinateFixedBase x))

/-- The reconstructed fixed-base weight satisfies the bundled clean
condition eventually. -/
theorem eventually_sixNodeActualCoordinateFixedBase_cleanCondition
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
      SixNodeCleanFixedSheetWeightCondition lam
        (sixNodeActualCoordinateWeight
          hlam hw hsum hfixed hcoprime
            (sixNodeFactorCoordinateFixedBase x)) := by
  have hdata := eventually_sixNodeActualCoordinate_recenter_data
    hlam hw hsum hfixed hcoprime
  have hcoprimeBase := eventually_sixNodeActualCoordinateFixedBase_coprime
    hlam hw hsum hfixed hcoprime
  filter_upwards [hdata, hcoprimeBase] with x hx hxcoprime
  dsimp only at hx hxcoprime ⊢
  obtain ⟨-, -, hbasePos, hbaseSum, hbaseFixed⟩ := hx
  exact ⟨hbasePos, hbaseSum, hbaseFixed, hxcoprime⟩

/-- On the eventual clean locus, the bundled moving base has exactly the
reconstructed fixed-base weight as its underlying value. -/
theorem eventually_sixNodeRecenteredCleanFixedSheetWeight_coe_eq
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
      ((sixNodeRecenteredCleanFixedSheetWeight
          hlam hw hsum hfixed hcoprime x :
        SixNodeCleanFixedSheetWeight lam) : Fin 6 → ℝ) =
        sixNodeActualCoordinateWeight
          hlam hw hsum hfixed hcoprime
            (sixNodeFactorCoordinateFixedBase x) := by
  filter_upwards [eventually_sixNodeActualCoordinateFixedBase_cleanCondition
    hlam hw hsum hfixed hcoprime] with x hx
  simp only [sixNodeRecenteredCleanFixedSheetWeight]
  rw [dif_pos hx]

/-- The bundled recentered clean base tends to the original clean base. -/
theorem tendsto_sixNodeRecenteredCleanFixedSheetWeight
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
      (sixNodeRecenteredCleanFixedSheetWeight
        hlam hw hsum hfixed hcoprime)
      (nhds (sixNodeExplicitFactorCoordinates lam w))
      (nhds (sixNodeCleanFixedSheetWeightOf
        hw hsum hfixed hcoprime)) := by
  rw [tendsto_subtype_rng]
  have hbase := tendsto_sixNodeActualCoordinateFixedBase_weight
    hlam hw hsum hfixed hcoprime
  have heq := eventually_sixNodeRecenteredCleanFixedSheetWeight_coe_eq
    hlam hw hsum hfixed hcoprime
  exact hbase.congr' (heq.mono fun _ hx ↦ hx.symm)

/-- The actual tangent joining the original reconstruction to its moving
fixed-base reconstruction tends to zero. -/
theorem tendsto_sixNodeRecenteredBetweenTangent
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
      (sixNodeRecenteredBetweenTangent
        hlam hw hsum hfixed hcoprime)
      (nhds (sixNodeExplicitFactorCoordinates lam w)) (nhds 0) := by
  let W := sixNodeActualCoordinateWeight
    hlam hw hsum hfixed hcoprime
  let B : SixNodeFactorCoordinateSpace → Fin 6 → ℝ := fun x ↦
    W (sixNodeFactorCoordinateFixedBase x)
  have hW : Tendsto W
      (nhds (sixNodeExplicitFactorCoordinates lam w)) (nhds w) := by
    have h := (contDiffAt_sixNodeActualCoordinateWeight
      hlam hw hsum hfixed hcoprime).continuousAt.tendsto
    simpa only [W, sixNodeActualCoordinateWeight_base
      hlam hw hsum hfixed hcoprime] using h
  have hB : Tendsto B
      (nhds (sixNodeExplicitFactorCoordinates lam w)) (nhds w) := by
    simpa only [B, W] using
      tendsto_sixNodeActualCoordinateFixedBase_weight
        hlam hw hsum hfixed hcoprime
  rw [tendsto_subtype_rng]
  have hsub := hW.sub hB
  simpa only [sixNodeRecenteredBetweenTangent,
    sixNodeProbabilityTangentBetween, W, B, sub_self,
    Submodule.coe_zero] using hsub

/-- The moving recentered overlap follows from the exact missing local
parameterized hypothesis: the source graph is a neighbourhood of the
original clean base paired with the zero tangent. -/
theorem eventually_sixNodeRecenteredBetweenTangent_mem_source_of_sourceGraph_nhds
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (hsourceGraph : movingOpenPartialHomeomorphSourceGraph
        (sixNodeCleanFixedSheetLocalFactorChart hlam) ∈
      nhds (sixNodeCleanFixedSheetWeightOf hw hsum hfixed hcoprime,
        (0 : SixNodeProbabilityTangent))) :
    ∀ᶠ x in nhds (sixNodeExplicitFactorCoordinates lam w),
      sixNodeRecenteredBetweenTangent
          hlam hw hsum hfixed hcoprime x ∈
        (sixNodeCleanFixedSheetLocalFactorChart hlam
          (sixNodeRecenteredCleanFixedSheetWeight
            hlam hw hsum hfixed hcoprime x)).source := by
  exact
    eventually_mem_movingOpenPartialHomeomorph_source_of_sourceGraph_nhds
      (sixNodeCleanFixedSheetLocalFactorChart hlam)
      (tendsto_sixNodeRecenteredCleanFixedSheetWeight
        hlam hw hsum hfixed hcoprime)
      (tendsto_sixNodeRecenteredBetweenTangent
        hlam hw hsum hfixed hcoprime)
      hsourceGraph

/-- Global openness of the clean-chart source graph is sufficient for the
unconditional eventual moving overlap.  This is the single parameterized
inverse-function property not supplied by the current Mathlib constructor. -/
theorem eventually_sixNodeRecenteredBetweenTangent_mem_source_of_isOpen_sourceGraph
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (hsourceGraph : IsOpen (movingOpenPartialHomeomorphSourceGraph
      (sixNodeCleanFixedSheetLocalFactorChart hlam))) :
    ∀ᶠ x in nhds (sixNodeExplicitFactorCoordinates lam w),
      sixNodeRecenteredBetweenTangent
          hlam hw hsum hfixed hcoprime x ∈
        (sixNodeCleanFixedSheetLocalFactorChart hlam
          (sixNodeRecenteredCleanFixedSheetWeight
            hlam hw hsum hfixed hcoprime x)).source := by
  apply
    eventually_sixNodeRecenteredBetweenTangent_mem_source_of_sourceGraph_nhds
      hlam hw hsum hfixed hcoprime
  apply hsourceGraph.mem_nhds
  exact zero_mem_sixNodeCleanFixedSheetLocalFactorChart_source hlam
    (sixNodeCleanFixedSheetWeightOf hw hsum hfixed hcoprime)

end

end ProofProject
