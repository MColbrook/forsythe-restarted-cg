module

public import ProofProject.SmoothHadamardRegularity

@[expose] public section


/-!
# Regular parameterized square division

This strengthens the continuous square-factor theorem by retaining the
explicit Hadamard coefficient.  A `C^(n+2)` even face-vanishing germ is
therefore divided by the square of the signed amplitude with a `C^n`
quotient.
-/

namespace ProofProject

noncomputable section

open Filter Set

set_option maxHeartbeats 2400000

variable {P F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Finite-regularity second-order Hadamard division in the last real
coordinate.  This is the version to use when the vanishing of the linear
term is known geometrically rather than obtained from a reflection
symmetry. -/
theorem exists_contDiffAt_sq_factor_last
    {n : ℕ} {f : P × ℝ → F} {p₀ : P}
    (hf : ContDiffAt ℝ (n + 2) f (p₀, 0))
    (hface : ∀ᶠ p in nhds p₀, f (p, 0) = 0)
    (hlinear : ∀ᶠ p in nhds p₀,
      fderiv ℝ f (p, 0) (0, 1) = 0) :
    ∃ q : P × ℝ → F,
      ContDiffAt ℝ n q (p₀, 0) ∧
      ∀ᶠ p in nhds (p₀, 0), f p = p.2 ^ 2 • q p := by
  let q := parameterizedSecondOrderHadamardCoefficient f
  have hq : ContDiffAt ℝ n q (p₀, 0) :=
    contDiffAt_parameterizedSecondOrderHadamardCoefficient hf
  refine ⟨q, hq, ?_⟩
  have hf2 : ContDiffAt ℝ 2 f (p₀, 0) :=
    hf.of_le (by norm_num)
  have hsmooth : ∀ᶠ z in nhds (p₀, 0), ContDiffAt ℝ 2 f z :=
    hf2.eventually (by simp)
  let line : ((P × ℝ) × ℝ) → P × ℝ :=
    fun z ↦ (z.1.1, z.2 * z.1.2)
  have hsegments : ∀ᶠ p : P × ℝ in nhds (p₀, 0),
      ∀ t ∈ Icc (0 : ℝ) 1,
        ContDiffAt ℝ 2 f (line (p, t)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hcont : ContinuousAt line (((p₀, 0), t)) := by
      dsimp [line]
      fun_prop
    have hline0 : line ((p₀, 0), t) = (p₀, 0) := by
      simp [line]
    change Tendsto line (nhds ((p₀, 0), t))
      (nhds (line ((p₀, 0), t))) at hcont
    rw [hline0] at hcont
    exact hcont hsmooth
  have hfst : ContinuousAt (fun p : P × ℝ ↦ p.1) (p₀, 0) := by
    fun_prop
  have hface' : ∀ᶠ p : P × ℝ in nhds (p₀, 0),
      f (p.1, 0) = 0 := hfst hface
  have hlinear' : ∀ᶠ p : P × ℝ in nhds (p₀, 0),
      fderiv ℝ f (p.1, 0) (0, 1) = 0 := hfst hlinear
  filter_upwards [hsegments, hface', hlinear'] with p hp hfp hlp
  have hTaylor := map_add_smul_eq_sq_smul_secondOrderHadamard
    (f := f) (x := (p.1, 0)) (e := (0, 1)) (a := p.2)
    (by
      intro t ht
      simpa [line, smul_eq_mul] using hp t ht)
    hfp hlp
  simpa [q, parameterizedSecondOrderHadamardCoefficient,
    smul_eq_mul] using hTaylor

/-- Finite-regularity even Hadamard division in the last real coordinate. -/
theorem exists_contDiffAt_sq_factor_last_of_even_face
    {n : ℕ} {f : P × ℝ → F} {p₀ : P}
    (hf : ContDiffAt ℝ (n + 2) f (p₀, 0))
    (hface : ∀ᶠ p in nhds p₀, f (p, 0) = 0)
    (heven : (fun p : P × ℝ ↦ f (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] f) :
    ∃ q : P × ℝ → F,
      ContDiffAt ℝ n q (p₀, 0) ∧
      ∀ᶠ p in nhds (p₀, 0), f p = p.2 ^ 2 • q p := by
  have hf2 : ContDiffAt ℝ 2 f (p₀, 0) :=
    hf.of_le (by norm_num)
  have hlinear : ∀ᶠ p in nhds p₀,
      fderiv ℝ f (p, 0) (0, 1) = 0 :=
    eventually_fderiv_last_eq_zero_of_eventually_even
      (hf2.of_le (by norm_num)) heven
  exact exists_contDiffAt_sq_factor_last hf hface hlinear

end

end ProofProject
