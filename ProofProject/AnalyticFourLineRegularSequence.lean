module

public import ProofProject.AnalyticGermCoordinateRegularity
public import ProofProject.FourLineAllBranchSquareDivision

@[expose] public section


/-!
# The analytic four-line regular sequence

For the four allocation lines, write `a = b-c-d`, `g = a*b`, and
`h = c*d`. This file proves the local algebra: after
imposing an independent horizontal coordinate `y`, `g` is regular and
`h` is regular modulo `g`.
-/

namespace ProofProject

noncomputable section

open Filter Set

set_option maxHeartbeats 4000000

/-- Elementary cancellation criterion behind the four-line regular pair.
The three prime ideals are the coordinate planes `y=0`, `y=b=0`, and
`y=a=0`. -/
theorem isSMulRegular_quotient_span_pair_of_fourLine_coordinate_primes
    {R : Type*} [CommRing R]
    {y a b h : R}
    (hyPrime : (Ideal.span ({y} : Set R)).IsPrime)
    (hybPrime : (Ideal.span ({y, b} : Set R)).IsPrime)
    (hyaPrime : (Ideal.span ({y, a} : Set R)).IsPrime)
    (hbNotY : b ∉ Ideal.span ({y} : Set R))
    (hhNotYB : h ∉ Ideal.span ({y, b} : Set R))
    (hhNotYA : h ∉ Ideal.span ({y, a} : Set R)) :
    IsSMulRegular
      (R ⧸ Ideal.span ({y, a * b} : Set R)) h := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro r hhr
  change h * r ∈ Ideal.span ({y, a * b} : Set R) at hhr
  rw [Ideal.mem_span_pair] at hhr
  obtain ⟨u, q, hhrEq⟩ := hhr
  have hhrYB : h * r ∈ Ideal.span ({y, b} : Set R) := by
    rw [Ideal.mem_span_pair]
    refine ⟨u, q * a, ?_⟩
    rw [← hhrEq]
    ring
  have hrYB : r ∈ Ideal.span ({y, b} : Set R) :=
    (hybPrime.mem_or_mem hhrYB).resolve_left hhNotYB
  rw [Ideal.mem_span_pair] at hrYB
  obtain ⟨rY, rB, hrEq⟩ := hrYB
  have hbProductY : b * (h * rB - q * a) ∈
      Ideal.span ({y} : Set R) := by
    rw [Ideal.mem_span_singleton]
    refine ⟨u - h * rY, ?_⟩
    calc
      b * (h * rB - q * a) =
          h * r - h * (rY * y) - q * (a * b) := by
        rw [← hrEq]
        ring
      _ = y * (u - h * rY) := by rw [← hhrEq]; ring
  have hreducedY : h * rB - q * a ∈ Ideal.span ({y} : Set R) :=
    (hyPrime.mem_or_mem hbProductY).resolve_left hbNotY
  rw [Ideal.mem_span_singleton] at hreducedY
  obtain ⟨tY, htY⟩ := hreducedY
  have hrBYA : rB ∈ Ideal.span ({y, a} : Set R) := by
    apply (hyaPrime.mem_or_mem ?_).resolve_left hhNotYA
    rw [Ideal.mem_span_pair]
    refine ⟨tY, q, ?_⟩
    calc
      tY * y + q * a = y * tY + q * a := by ring
      _ = h * rB := by rw [← htY]; ring
  rw [Ideal.mem_span_pair] at hrBYA
  obtain ⟨sY, sA, hsEq⟩ := hrBYA
  change r ∈ Ideal.span ({y, a * b} : Set R)
  rw [Ideal.mem_span_pair]
  refine ⟨rY + sY * b, sA, ?_⟩
  rw [← hrEq, ← hsEq]
  ring

variable {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Four-line source with one passive block and a distinguished horizontal
coordinate: `((((p,y),c),d),b)`. -/
abbrev AnalyticFourLineHorizontalSource :=
  ((((P × ℝ) × ℝ) × ℝ) × ℝ)

/-- Put the horizontal coordinate last. -/
noncomputable def analyticFourLineHorizontalLinearEquiv :
    AnalyticFourLineHorizontalSource (P := P) ≃L[ℝ]
      ((((P × ℝ) × ℝ) × ℝ) × ℝ) :=
  ({
    toFun := fun x ↦ ((((x.1.1.1.1, x.1.1.2), x.1.2), x.2), x.1.1.1.2)
    invFun := fun x ↦ ((((x.1.1.1.1, x.2), x.1.1.1.2), x.1.1.2), x.1.2)
    left_inv := by intro x; rfl
    right_inv := by intro x; rfl
    map_add' := by intro x z; rfl
    map_smul' := by intro t x; rfl
  } : AnalyticFourLineHorizontalSource (P := P) ≃ₗ[ℝ]
      ((((P × ℝ) × ℝ) × ℝ) × ℝ)).toContinuousLinearEquiv

/-- Put `(y,b)` in the final two coordinates, leaving `(p,c,d)` passive. -/
noncomputable def analyticFourLineYBLinearEquiv :
    AnalyticFourLineHorizontalSource (P := P) ≃L[ℝ]
      ((((P × ℝ) × ℝ) × ℝ) × ℝ) :=
  ({
    toFun := fun x ↦ ((((x.1.1.1.1, x.1.1.2), x.1.2), x.1.1.1.2), x.2)
    invFun := fun x ↦ ((((x.1.1.1.1, x.1.2), x.1.1.1.2), x.1.1.2), x.2)
    left_inv := by intro x; rfl
    right_inv := by intro x; rfl
    map_add' := by intro x z; rfl
    map_smul' := by intro t x; rfl
  } : AnalyticFourLineHorizontalSource (P := P) ≃ₗ[ℝ]
      ((((P × ℝ) × ℝ) × ℝ) × ℝ)).toContinuousLinearEquiv

/-- Put `(y,a)` in the final two coordinates, where `a=b-c-d`. -/
noncomputable def analyticFourLineYALinearEquiv :
    AnalyticFourLineHorizontalSource (P := P) ≃L[ℝ]
      ((((P × ℝ) × ℝ) × ℝ) × ℝ) :=
  ({
    toFun := fun x ↦
      ((((x.1.1.1.1, x.1.1.2), x.1.2), x.1.1.1.2),
        x.2 - x.1.1.2 - x.1.2)
    invFun := fun x ↦
      ((((x.1.1.1.1, x.1.2), x.1.1.1.2), x.1.1.2),
        x.2 + x.1.1.1.2 + x.1.1.2)
    left_inv := by intro x; ext <;> simp <;> ring
    right_inv := by intro x; ext <;> simp <;> ring
    map_add' := by intro x z; ext <;> simp <;> ring
    map_smul' := by intro t x; ext <;> simp <;> ring
  } : AnalyticFourLineHorizontalSource (P := P) ≃ₗ[ℝ]
      ((((P × ℝ) × ℝ) × ℝ) × ℝ)).toContinuousLinearEquiv

abbrev AnalyticFourLineGermRing :=
  RealAnalyticGermAt (0 : AnalyticFourLineHorizontalSource (P := P))

def analyticFourLineYGerm : AnalyticFourLineGermRing (P := P) :=
  analyticEquivLastCoordinateGerm
    (analyticFourLineHorizontalLinearEquiv (P := P))

def analyticFourLineAGerm : AnalyticFourLineGermRing (P := P) :=
  analyticEquivLastCoordinateGerm
    (analyticFourLineYALinearEquiv (P := P))

def analyticFourLineBGerm : AnalyticFourLineGermRing (P := P) :=
  analyticEquivLastCoordinateGerm
    (analyticFourLineYBLinearEquiv (P := P))

def analyticFourLineCLinearMap :
    AnalyticFourLineHorizontalSource (P := P) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (P × ℝ) ℝ).comp
    ((ContinuousLinearMap.fst ℝ ((P × ℝ) × ℝ) ℝ).comp
      (ContinuousLinearMap.fst ℝ (((P × ℝ) × ℝ) × ℝ) ℝ))

def analyticFourLineDLinearMap :
    AnalyticFourLineHorizontalSource (P := P) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ((P × ℝ) × ℝ) ℝ).comp
    (ContinuousLinearMap.fst ℝ (((P × ℝ) × ℝ) × ℝ) ℝ)

def analyticFourLineCGerm : AnalyticFourLineGermRing (P := P) :=
  analyticGermOfFun 0 (analyticFourLineCLinearMap (P := P))
    ((analyticFourLineCLinearMap (P := P)).analyticAt 0)

def analyticFourLineDGerm : AnalyticFourLineGermRing (P := P) :=
  analyticGermOfFun 0 (analyticFourLineDLinearMap (P := P))
    ((analyticFourLineDLinearMap (P := P)).analyticAt 0)

def analyticFourLineGGerm : AnalyticFourLineGermRing (P := P) :=
  analyticFourLineAGerm * analyticFourLineBGerm

def analyticFourLineHGerm : AnalyticFourLineGermRing (P := P) :=
  analyticFourLineCGerm * analyticFourLineDGerm

theorem analyticFourLineYGerm_eq_horizontalCoordinate :
    analyticFourLineYGerm (P := P) =
      analyticEquivLastCoordinateGerm
        (analyticFourLineHorizontalLinearEquiv (P := P)) := by
  apply Subtype.ext
  rfl

theorem analyticFourLineYGerm_eq_YBMiddleCoordinate :
    analyticFourLineYGerm (P := P) =
      analyticEquivMiddleCoordinateGerm
        (analyticFourLineYBLinearEquiv (P := P)) := by
  apply Subtype.ext
  rfl

theorem analyticFourLineBGerm_eq_YBLastCoordinate :
    analyticFourLineBGerm (P := P) =
      analyticEquivLastCoordinateGerm
        (analyticFourLineYBLinearEquiv (P := P)) := by
  apply Subtype.ext
  rfl

theorem analyticFourLineYGerm_eq_YAMiddleCoordinate :
    analyticFourLineYGerm (P := P) =
      analyticEquivMiddleCoordinateGerm
        (analyticFourLineYALinearEquiv (P := P)) := by
  apply Subtype.ext
  rfl

theorem analyticFourLineAGerm_eq_YALastCoordinate :
    analyticFourLineAGerm (P := P) =
      analyticEquivLastCoordinateGerm
        (analyticFourLineYALinearEquiv (P := P)) := by
  apply Subtype.ext
  rfl

abbrev AnalyticFourLineFaceSource := (P × ℝ) × ℝ

def analyticFourLineFaceCLinearMap :
    AnalyticFourLineFaceSource (P := P) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ P ℝ).comp
    (ContinuousLinearMap.fst ℝ (P × ℝ) ℝ)

def analyticFourLineFaceDLinearMap :
    AnalyticFourLineFaceSource (P := P) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ (P × ℝ) ℝ

def analyticFourLineFaceCGerm :
    RealAnalyticGermAt (0 : AnalyticFourLineFaceSource (P := P)) :=
  analyticGermOfFun 0 (analyticFourLineFaceCLinearMap (P := P))
    ((analyticFourLineFaceCLinearMap (P := P)).analyticAt 0)

def analyticFourLineFaceDGerm :
    RealAnalyticGermAt (0 : AnalyticFourLineFaceSource (P := P)) :=
  analyticGermOfFun 0 (analyticFourLineFaceDLinearMap (P := P))
    ((analyticFourLineFaceDLinearMap (P := P)).analyticAt 0)

def analyticFourLineFaceHGerm :
    RealAnalyticGermAt (0 : AnalyticFourLineFaceSource (P := P)) :=
  analyticFourLineFaceCGerm * analyticFourLineFaceDGerm

theorem analyticFourLineFaceCLinearMap_ne_zero :
    analyticFourLineFaceCLinearMap (P := P) ≠ 0 := by
  intro h
  have hv := congrFun (congrArg DFunLike.coe h) (((0 : P), 1), 0)
  simp [analyticFourLineFaceCLinearMap] at hv

theorem analyticFourLineFaceDLinearMap_ne_zero :
    analyticFourLineFaceDLinearMap (P := P) ≠ 0 := by
  intro h
  have hv := congrFun (congrArg DFunLike.coe h) (((0 : P), 0), 1)
  simp [analyticFourLineFaceDLinearMap] at hv

theorem analyticFourLineFaceHGerm_ne_zero :
    analyticFourLineFaceHGerm (P := P) ≠ 0 := by
  apply mul_ne_zero
  · exact analyticGermOfContinuousLinearMap_ne_zero _
      analyticFourLineFaceCLinearMap_ne_zero
  · exact analyticGermOfContinuousLinearMap_ne_zero _
      analyticFourLineFaceDLinearMap_ne_zero

theorem analyticFourLine_span_y_isPrime :
    (Ideal.span ({analyticFourLineYGerm (P := P)} :
      Set (AnalyticFourLineGermRing (P := P)))).IsPrime := by
  rw [analyticFourLineYGerm_eq_horizontalCoordinate]
  infer_instance

theorem analyticFourLine_span_y_b_isPrime :
    (Ideal.span ({analyticFourLineYGerm (P := P),
      analyticFourLineBGerm (P := P)} :
        Set (AnalyticFourLineGermRing (P := P)))).IsPrime := by
  rw [analyticFourLineYGerm_eq_YBMiddleCoordinate,
    analyticFourLineBGerm_eq_YBLastCoordinate]
  infer_instance

theorem analyticFourLine_span_y_a_isPrime :
    (Ideal.span ({analyticFourLineYGerm (P := P),
      analyticFourLineAGerm (P := P)} :
        Set (AnalyticFourLineGermRing (P := P)))).IsPrime := by
  rw [analyticFourLineYGerm_eq_YAMiddleCoordinate,
    analyticFourLineAGerm_eq_YALastCoordinate]
  infer_instance

theorem analyticGermSlicePairEquiv_YB_h :
    analyticGermSlicePairEquiv
        (analyticFourLineYBLinearEquiv (P := P))
        (analyticFourLineHGerm (P := P)) =
      analyticFourLineFaceHGerm (P := P) := by
  apply Subtype.ext
  change ((fun q : AnalyticFourLineFaceSource (P := P) ↦
      q.1.2 * q.2) : Filter.Germ
        (nhds (0 : AnalyticFourLineFaceSource (P := P))) ℝ) =
    ((fun q : AnalyticFourLineFaceSource (P := P) ↦
      q.1.2 * q.2) : Filter.Germ
        (nhds (0 : AnalyticFourLineFaceSource (P := P))) ℝ)
  rfl

theorem analyticGermSlicePairEquiv_YA_h :
    analyticGermSlicePairEquiv
        (analyticFourLineYALinearEquiv (P := P))
        (analyticFourLineHGerm (P := P)) =
      analyticFourLineFaceHGerm (P := P) := by
  apply Subtype.ext
  change ((fun q : AnalyticFourLineFaceSource (P := P) ↦
      q.1.2 * q.2) : Filter.Germ
        (nhds (0 : AnalyticFourLineFaceSource (P := P))) ℝ) =
    ((fun q : AnalyticFourLineFaceSource (P := P) ↦
      q.1.2 * q.2) : Filter.Germ
        (nhds (0 : AnalyticFourLineFaceSource (P := P))) ℝ)
  rfl

theorem analyticFourLine_h_not_mem_span_y_b :
    analyticFourLineHGerm (P := P) ∉
      Ideal.span ({analyticFourLineYGerm (P := P),
        analyticFourLineBGerm (P := P)} :
          Set (AnalyticFourLineGermRing (P := P))) := by
  intro hmem
  have hker : analyticFourLineHGerm (P := P) ∈
      RingHom.ker (analyticGermSlicePairEquiv
        (analyticFourLineYBLinearEquiv (P := P))) := by
    rw [analyticGermSlicePairEquiv_ker_eq_span_coordinates,
      ← analyticFourLineYGerm_eq_YBMiddleCoordinate,
      ← analyticFourLineBGerm_eq_YBLastCoordinate]
    exact hmem
  have hz := RingHom.mem_ker.mp hker
  rw [analyticGermSlicePairEquiv_YB_h] at hz
  exact analyticFourLineFaceHGerm_ne_zero hz

theorem analyticFourLine_h_not_mem_span_y_a :
    analyticFourLineHGerm (P := P) ∉
      Ideal.span ({analyticFourLineYGerm (P := P),
        analyticFourLineAGerm (P := P)} :
          Set (AnalyticFourLineGermRing (P := P))) := by
  intro hmem
  have hker : analyticFourLineHGerm (P := P) ∈
      RingHom.ker (analyticGermSlicePairEquiv
        (analyticFourLineYALinearEquiv (P := P))) := by
    rw [analyticGermSlicePairEquiv_ker_eq_span_coordinates,
      ← analyticFourLineYGerm_eq_YAMiddleCoordinate,
      ← analyticFourLineAGerm_eq_YALastCoordinate]
    exact hmem
  have hz := RingHom.mem_ker.mp hker
  rw [analyticGermSlicePairEquiv_YA_h] at hz
  exact analyticFourLineFaceHGerm_ne_zero hz

abbrev AnalyticFourLineHorizontalFaceSource :=
  ((P × ℝ) × ℝ) × ℝ

def analyticFourLineHorizontalFaceBLinearMap :
    AnalyticFourLineHorizontalFaceSource (P := P) →L[ℝ] ℝ :=
  ContinuousLinearMap.snd ℝ ((P × ℝ) × ℝ) ℝ

def analyticFourLineHorizontalFaceCLinearMap :
    AnalyticFourLineHorizontalFaceSource (P := P) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ P ℝ).comp
    ((ContinuousLinearMap.fst ℝ (P × ℝ) ℝ).comp
      (ContinuousLinearMap.fst ℝ ((P × ℝ) × ℝ) ℝ))

def analyticFourLineHorizontalFaceDLinearMap :
    AnalyticFourLineHorizontalFaceSource (P := P) →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (P × ℝ) ℝ).comp
    (ContinuousLinearMap.fst ℝ ((P × ℝ) × ℝ) ℝ)

def analyticFourLineHorizontalFaceALinearMap :
    AnalyticFourLineHorizontalFaceSource (P := P) →L[ℝ] ℝ :=
  analyticFourLineHorizontalFaceBLinearMap -
    analyticFourLineHorizontalFaceCLinearMap -
      analyticFourLineHorizontalFaceDLinearMap

def analyticFourLineHorizontalFaceAGerm :
    RealAnalyticGermAt
      (0 : AnalyticFourLineHorizontalFaceSource (P := P)) :=
  analyticGermOfFun 0
    (analyticFourLineHorizontalFaceALinearMap (P := P))
      ((analyticFourLineHorizontalFaceALinearMap (P := P)).analyticAt 0)

def analyticFourLineHorizontalFaceBGerm :
    RealAnalyticGermAt
      (0 : AnalyticFourLineHorizontalFaceSource (P := P)) :=
  analyticGermOfFun 0
    (analyticFourLineHorizontalFaceBLinearMap (P := P))
      ((analyticFourLineHorizontalFaceBLinearMap (P := P)).analyticAt 0)

theorem analyticFourLineHorizontalFaceALinearMap_ne_zero :
    analyticFourLineHorizontalFaceALinearMap (P := P) ≠ 0 := by
  intro h
  have hv := congrFun (congrArg DFunLike.coe h)
    ((((0 : P), 0), 0), 1)
  simp [analyticFourLineHorizontalFaceALinearMap,
    analyticFourLineHorizontalFaceBLinearMap,
    analyticFourLineHorizontalFaceCLinearMap,
    analyticFourLineHorizontalFaceDLinearMap] at hv

theorem analyticFourLineHorizontalFaceBLinearMap_ne_zero :
    analyticFourLineHorizontalFaceBLinearMap (P := P) ≠ 0 := by
  intro h
  have hv := congrFun (congrArg DFunLike.coe h)
    ((((0 : P), 0), 0), 1)
  simp [analyticFourLineHorizontalFaceBLinearMap] at hv

theorem analyticGermSliceEquiv_y_a :
    analyticGermSliceEquiv
        (analyticFourLineHorizontalLinearEquiv (P := P))
        (analyticFourLineAGerm (P := P)) =
      analyticFourLineHorizontalFaceAGerm (P := P) := by
  apply Subtype.ext
  change ((fun x : AnalyticFourLineHorizontalFaceSource (P := P) ↦
      x.2 - x.1.1.2 - x.1.2) : Filter.Germ
        (nhds (0 : AnalyticFourLineHorizontalFaceSource (P := P))) ℝ) =
    ((fun x : AnalyticFourLineHorizontalFaceSource (P := P) ↦
      x.2 - x.1.1.2 - x.1.2) : Filter.Germ
        (nhds (0 : AnalyticFourLineHorizontalFaceSource (P := P))) ℝ)
  rfl

theorem analyticGermSliceEquiv_y_b :
    analyticGermSliceEquiv
        (analyticFourLineHorizontalLinearEquiv (P := P))
        (analyticFourLineBGerm (P := P)) =
      analyticFourLineHorizontalFaceBGerm (P := P) := by
  apply Subtype.ext
  change ((fun x : AnalyticFourLineHorizontalFaceSource (P := P) ↦
      x.2) : Filter.Germ
        (nhds (0 : AnalyticFourLineHorizontalFaceSource (P := P))) ℝ) =
    ((fun x : AnalyticFourLineHorizontalFaceSource (P := P) ↦
      x.2) : Filter.Germ
        (nhds (0 : AnalyticFourLineHorizontalFaceSource (P := P))) ℝ)
  rfl

theorem analyticFourLine_a_not_mem_span_y :
    analyticFourLineAGerm (P := P) ∉
      Ideal.span ({analyticFourLineYGerm (P := P)} :
        Set (AnalyticFourLineGermRing (P := P))) := by
  intro hmem
  have hker : analyticFourLineAGerm (P := P) ∈
      RingHom.ker (analyticGermSliceEquiv
        (analyticFourLineHorizontalLinearEquiv (P := P))) := by
    rw [analyticGermSliceEquiv_ker_eq_span_lastCoordinate,
      ← analyticFourLineYGerm_eq_horizontalCoordinate]
    exact hmem
  have hz := RingHom.mem_ker.mp hker
  rw [analyticGermSliceEquiv_y_a] at hz
  exact (analyticGermOfContinuousLinearMap_ne_zero _
    analyticFourLineHorizontalFaceALinearMap_ne_zero) hz

theorem analyticFourLine_b_not_mem_span_y :
    analyticFourLineBGerm (P := P) ∉
      Ideal.span ({analyticFourLineYGerm (P := P)} :
        Set (AnalyticFourLineGermRing (P := P))) := by
  intro hmem
  have hker : analyticFourLineBGerm (P := P) ∈
      RingHom.ker (analyticGermSliceEquiv
        (analyticFourLineHorizontalLinearEquiv (P := P))) := by
    rw [analyticGermSliceEquiv_ker_eq_span_lastCoordinate,
      ← analyticFourLineYGerm_eq_horizontalCoordinate]
    exact hmem
  have hz := RingHom.mem_ker.mp hker
  rw [analyticGermSliceEquiv_y_b] at hz
  exact (analyticGermOfContinuousLinearMap_ne_zero _
    analyticFourLineHorizontalFaceBLinearMap_ne_zero) hz

theorem analyticFourLine_g_not_mem_span_y :
    analyticFourLineGGerm (P := P) ∉
      Ideal.span ({analyticFourLineYGerm (P := P)} :
        Set (AnalyticFourLineGermRing (P := P))) := by
  intro hmem
  exact (analyticFourLine_span_y_isPrime.mem_or_mem hmem).elim
    analyticFourLine_a_not_mem_span_y analyticFourLine_b_not_mem_span_y

/-- First member of the concrete analytic regular sequence. -/
theorem analyticFourLine_g_isSMulRegular_mod_y :
    IsSMulRegular
      (AnalyticFourLineGermRing (P := P) ⧸
        Ideal.span ({analyticFourLineYGerm (P := P)} :
          Set (AnalyticFourLineGermRing (P := P))))
      (analyticFourLineGGerm (P := P)) := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro r hgr
  exact (analyticFourLine_span_y_isPrime.mem_or_mem hgr).resolve_left
    analyticFourLine_g_not_mem_span_y

/-- Second member of the concrete analytic regular sequence. -/
theorem analyticFourLine_h_isSMulRegular_mod_y_g :
    IsSMulRegular
      (AnalyticFourLineGermRing (P := P) ⧸
        Ideal.span ({analyticFourLineYGerm (P := P),
          analyticFourLineGGerm (P := P)} :
            Set (AnalyticFourLineGermRing (P := P))))
      (analyticFourLineHGerm (P := P)) := by
  change IsSMulRegular
    (AnalyticFourLineGermRing (P := P) ⧸
      Ideal.span ({analyticFourLineYGerm (P := P),
        analyticFourLineAGerm (P := P) *
          analyticFourLineBGerm (P := P)} :
            Set (AnalyticFourLineGermRing (P := P))))
    (analyticFourLineCGerm (P := P) *
      analyticFourLineDGerm (P := P))
  exact isSMulRegular_quotient_span_pair_of_fourLine_coordinate_primes
    analyticFourLine_span_y_isPrime
    analyticFourLine_span_y_b_isPrime
    analyticFourLine_span_y_a_isPrime
    analyticFourLine_b_not_mem_span_y
    analyticFourLine_h_not_mem_span_y_b
    analyticFourLine_h_not_mem_span_y_a

end

end ProofProject
