module

public import ProofProject.SmoothParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.TaylorIntegral

@[expose] public section


/-!
# Smooth first-order Hadamard division

The shooting formulation of Hopf bifurcation divides a return-map defect by
the prescribed amplitude. This module gives the exact integral extension
at zero amplitude, so no piecewise division by a real scalar is introduced.
-/

namespace ProofProject

noncomputable section

open scoped Interval

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Integral first-order coefficient along one distinguished direction. -/
def firstOrderHadamardCoefficient
    (f : E → F) (x e : E) (a : ℝ) : F :=
  ∫ t in 0..1, fderiv ℝ f (x + t • (a • e)) e

/-- At zero amplitude the Hadamard coefficient is the ordinary directional
derivative. -/
@[simp] theorem firstOrderHadamardCoefficient_zero
    (f : E → F) (x e : E) :
    firstOrderHadamardCoefficient f x e 0 = fderiv ℝ f x e := by
  simp [firstOrderHadamardCoefficient]

/-- Exact first-order Taylor/Hadamard factorization. -/
theorem map_add_smul_eq_firstOrderHadamard
    {f : E → F} {x e : E} {a : ℝ}
    (hf : ∀ t : ℝ, t ∈ Set.Icc 0 1 →
      ContDiffAt ℝ 1 f (x + t • (a • e))) :
    f (x + a • e) =
      f x + a • firstOrderHadamardCoefficient f x e a := by
  have hTaylor := map_add_eq_sum_add_integral_iteratedFDeriv
    (f := f) (x := x) (y := a • e) (n := 0) hf
  simpa [firstOrderHadamardCoefficient, Finset.sum_range_succ,
    map_smul, ContinuousLinearMap.map_smul, smul_smul,
    ← intervalIntegral.integral_smul] using hTaylor

/-- If the zero-amplitude face vanishes, the amplitude is an exact factor. -/
theorem map_add_smul_eq_smul_firstOrderHadamard
    {f : E → F} {x e : E} {a : ℝ}
    (hf : ∀ t : ℝ, t ∈ Set.Icc 0 1 →
      ContDiffAt ℝ 1 f (x + t • (a • e)))
    (hface : f x = 0) :
    f (x + a • e) =
      a • firstOrderHadamardCoefficient f x e a := by
  rw [map_add_smul_eq_firstOrderHadamard hf, hface, zero_add]

/-- For a globally `C²` map the first-order coefficient is continuously
differentiable in the base point and amplitude. -/
theorem contDiff_firstOrderHadamardCoefficient
    [FiniteDimensional ℝ E]
    {f : E → F} (hf : ContDiff ℝ 2 f) (e : E) :
    ContDiff ℝ 1 (fun p : E × ℝ ↦
      firstOrderHadamardCoefficient f p.1 e p.2) := by
  let G : (E × ℝ) → ℝ → F := fun p t ↦
    fderiv ℝ f (p.1 + t • (p.2 • e)) e
  have hdf : ContDiff ℝ 1 (fderiv ℝ f) := by
    exact hf.fderiv_right (m := 1) (by norm_num)
  have hline : ContDiff ℝ 1
      (fun q : (E × ℝ) × ℝ ↦
        q.1.1 + q.2 • (q.1.2 • e)) := by
    fun_prop
  have hcompose : ContDiff ℝ 1
      (fun q : (E × ℝ) × ℝ ↦
        fderiv ℝ f (q.1.1 + q.2 • (q.1.2 • e))) := by
    exact hdf.comp hline
  let evalE : (E →L[ℝ] F) →L[ℝ] F :=
    ContinuousLinearMap.apply ℝ F e
  have hG : ContDiff ℝ 1 G.uncurry := by
    have hraw := evalE.contDiff.comp hcompose
    change ContDiff ℝ 1 (fun q : (E × ℝ) × ℝ ↦
      fderiv ℝ f (q.1.1 + q.2 • (q.1.2 • e)) e)
    simpa [Function.comp_def, evalE, smul_smul] using hraw
  have hInt := contDiff_intervalIntegral_of_contDiff
    (n := 1) (a := (0 : ℝ)) (b := 1) hG
  simpa [G, firstOrderHadamardCoefficient] using hInt

section Parameterized

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Hadamard coefficient in the last real coordinate, with `P` passive. -/
def parameterizedFirstOrderHadamardCoefficient
    (f : P × ℝ → F) (p : P × ℝ) : F :=
  firstOrderHadamardCoefficient f (p.1, 0) (0, 1) p.2

/-- Zero-amplitude value of the parameterized quotient. -/
@[simp] theorem parameterizedFirstOrderHadamardCoefficient_zero
    (f : P × ℝ → F) (p : P) :
    parameterizedFirstOrderHadamardCoefficient f (p, 0) =
      fderiv ℝ f (p, 0) (0, 1) := by
  simp [parameterizedFirstOrderHadamardCoefficient]

/-- A globally `C²` parameterized map has a `C¹` first-order quotient in
its last real coordinate. -/
theorem contDiff_parameterizedFirstOrderHadamardCoefficient
    [FiniteDimensional ℝ P]
    {f : P × ℝ → F} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (parameterizedFirstOrderHadamardCoefficient f) := by
  have hcoeff := contDiff_firstOrderHadamardCoefficient
    (E := P × ℝ) hf (0, 1)
  have hinsert : ContDiff ℝ 1
      (fun p : P × ℝ ↦ ((p.1, (0 : ℝ)), p.2)) := by
    fun_prop
  have hcomp := hcoeff.comp hinsert
  change ContDiff ℝ 1 (fun p : P × ℝ ↦
    firstOrderHadamardCoefficient f (p.1, 0) (0, 1) p.2)
  simpa [Function.comp_def] using hcomp

/-- Exact parameterized first-order division on any segment on which the map
is `C¹`. -/
theorem parameterized_eq_face_add_smul_firstOrderHadamard
    {f : P × ℝ → F} {p : P} {a : ℝ}
    (hf : ∀ t : ℝ, t ∈ Set.Icc 0 1 →
      ContDiffAt ℝ 1 f (p, t * a)) :
    f (p, a) = f (p, 0) +
      a • parameterizedFirstOrderHadamardCoefficient f (p, a) := by
  have h := map_add_smul_eq_firstOrderHadamard
    (f := f) (x := (p, (0 : ℝ))) (e := (0, 1)) (a := a) (by
      intro t ht
      simpa [smul_eq_mul] using hf t ht)
  simpa [parameterizedFirstOrderHadamardCoefficient, smul_eq_mul] using h

end Parameterized

end

end ProofProject
