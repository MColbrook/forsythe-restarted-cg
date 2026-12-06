module

public import ProofProject.SmoothHadamardRegularDivision

@[expose] public section


/-!
# Nested regular Hadamard division in two normal coordinates

This module gives the common analytic core of the two reflected endpoint
arguments. Coordinates are ordered as `(((r, y), s), z)`, where `z` is the
primary normal, `s` is the opposite normal, `y` is the opposite signed
amplitude, and `r` denotes all remaining passive variables.

If a `C⁴` germ vanishes at `s = z = 0` and its first `s` derivative also
vanishes there, then it has the exact form

`f = z * L + s² * C`

with both coefficients `C²`. No symmetry or support-face assertion is used
here; those are properties of the particular collision germ and can be
checked after this common division.
-/

namespace ProofProject

noncomputable section

open Filter Set

set_option maxHeartbeats 2400000

variable {R : Type}
  [NormedAddCommGroup R] [NormedSpace ℝ R] [FiniteDimensional ℝ R]

/-- Nested second-order division, with the primary normal in the last
coordinate and the opposite normal immediately before it. -/
theorem exists_contDiffAt_primary_linear_opposite_sq_decomposition
    {f : (((R × ℝ) × ℝ) × ℝ) → ℝ} {r₀ : R}
    (hf : ContDiffAt ℝ 4 f (((r₀, 0), 0), 0))
    (hcorner : ∀ᶠ ry in nhds (r₀, 0), f ((ry, 0), 0) = 0)
    (hoppositeLinear : ∀ᶠ ry in nhds (r₀, 0),
      fderiv ℝ (fun p : (R × ℝ) × ℝ ↦ f (p, 0))
        (ry, 0) (0, 1) = 0) :
    ∃ L C : (((R × ℝ) × ℝ) × ℝ) → ℝ,
      ContDiffAt ℝ 2 L (((r₀, 0), 0), 0) ∧
      ContDiffAt ℝ 2 C (((r₀, 0), 0), 0) ∧
      (∀ᶠ p in nhds (((r₀, 0), 0), 0),
        f p = p.2 * L p + p.1.2 ^ 2 * C p) ∧
      L (((r₀, 0), 0), 0) =
        fderiv ℝ f (((r₀, 0), 0), 0) (0, 1) ∧
      (∀ p, C p = C (p.1, 0)) := by
  let base : (((R × ℝ) × ℝ) × ℝ) := (((r₀, 0), 0), 0)
  let f₀ : ((R × ℝ) × ℝ) → ℝ := fun p ↦ f (p, 0)
  have hinsert : ContDiff ℝ 4
      (fun p : (R × ℝ) × ℝ ↦ (p, (0 : ℝ))) := by
    fun_prop
  have hf₀ : ContDiffAt ℝ 4 f₀ ((r₀, 0), 0) := by
    change ContDiffAt ℝ 4 (fun p : (R × ℝ) × ℝ ↦ f (p, 0))
      ((r₀, 0), 0)
    exact hf.comp ((r₀, 0), 0) hinsert.contDiffAt
  obtain ⟨C₀, hC₀, hC₀factor⟩ :=
    exists_contDiffAt_sq_factor_last
      (P := R × ℝ) (F := ℝ) (n := 2)
      hf₀ hcorner hoppositeLinear
  let A := parameterizedSecondOrderHadamardCoefficient f
  have hA : ContDiffAt ℝ 2 A base := by
    exact contDiffAt_parameterizedSecondOrderHadamardCoefficient hf
  let resetPrimary : (((R × ℝ) × ℝ) × ℝ) →
      (((R × ℝ) × ℝ) × ℝ) := fun p ↦ (p.1, 0)
  let primaryDirection : (((R × ℝ) × ℝ) × ℝ) := (0, 1)
  let D : (((R × ℝ) × ℝ) × ℝ) → ℝ :=
    fun p ↦ fderiv ℝ f (resetPrimary p) primaryDirection
  have hreset : ContDiff ℝ 3 resetPrimary := by
    dsimp [resetPrimary]
    fun_prop
  have hresetBase : resetPrimary base = base := by
    rfl
  have hdf : ContDiffAt ℝ 3 (fderiv ℝ f) base :=
    hf.fderiv_right (m := 3) (by norm_num)
  have hdfReset : ContDiffAt ℝ 3
      (fun p ↦ fderiv ℝ f (resetPrimary p)) base := by
    have houter : ContDiffAt ℝ 3 (fderiv ℝ f) (resetPrimary base) := by
      rw [hresetBase]
      exact hdf
    exact houter.comp base hreset.contDiffAt
  have heval : ContDiff ℝ 3
      (fun T : ((((R × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ) ↦
        T primaryDirection) := by
    fun_prop
  have hD : ContDiffAt ℝ 3 D base := by
    change ContDiffAt ℝ 3
      (fun p ↦ (fderiv ℝ f (resetPrimary p)) primaryDirection) base
    exact heval.contDiffAt.comp base hdfReset
  let L : (((R × ℝ) × ℝ) × ℝ) → ℝ :=
    fun p ↦ D p + p.2 * A p
  let C : (((R × ℝ) × ℝ) × ℝ) → ℝ :=
    fun p ↦ C₀ p.1
  have hL : ContDiffAt ℝ 2 L base := by
    dsimp [L]
    have hz : ContDiffAt ℝ 2
        (fun p : (((R × ℝ) × ℝ) × ℝ) ↦ p.2) base := by
      fun_prop
    exact (hD.of_le (by norm_num)).add
      (hz.mul hA)
  have hC : ContDiffAt ℝ 2 C base := by
    change ContDiffAt ℝ 2 (fun p ↦ C₀ p.1) base
    have hfst : ContDiffAt ℝ 2
        (fun p : (((R × ℝ) × ℝ) × ℝ) ↦ p.1) base := by
      fun_prop
    exact hC₀.comp base hfst
  have hsmooth : ∀ᶠ z in nhds base, ContDiffAt ℝ 2 f z :=
    (hf.of_le (by norm_num)).eventually (by simp)
  let line :
      (((((R × ℝ) × ℝ) × ℝ) × ℝ)) →
        (((R × ℝ) × ℝ) × ℝ) :=
    fun q ↦ (q.1.1, q.2 * q.1.2)
  have hsegments : ∀ᶠ p in nhds base,
      ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (line (p, t)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hcont : ContinuousAt line (base, t) := by
      dsimp [line]
      fun_prop
    have hlineBase : line (base, t) = base := by
      simp [line, base]
    change Tendsto line (nhds (base, t)) (nhds (line (base, t))) at hcont
    rw [hlineBase] at hcont
    exact hcont hsmooth
  have hfst : ContinuousAt
      (fun p : (((R × ℝ) × ℝ) × ℝ) ↦ p.1) base := by
    fun_prop
  have hfactor := hfst hC₀factor
  refine ⟨L, C, hL, hC, ?_, ?_, ?_⟩
  · filter_upwards [hsegments, hfactor] with p hp hfac
    have hTaylor := map_add_smul_eq_secondOrderHadamard
      (f := f) (x := (p.1, 0)) (e := primaryDirection) (a := p.2)
      (by
        intro t ht
        simpa [line, primaryDirection, smul_eq_mul] using hp t ht)
    have hpcoord : (p.1, 0) + p.2 • primaryDirection = p := by
      ext <;> simp [primaryDirection]
    rw [hpcoord] at hTaylor
    have hfac' : f (p.1, 0) = p.1.2 ^ 2 * C p := by
      simpa [f₀, C, smul_eq_mul] using hfac
    rw [hTaylor, hfac']
    simp only [smul_eq_mul]
    dsimp [L, D, A, resetPrimary, primaryDirection]
    unfold parameterizedSecondOrderHadamardCoefficient
    ring
  · simp [L, D, base, resetPrimary, primaryDirection]
  · intro p
    rfl

end

end ProofProject
