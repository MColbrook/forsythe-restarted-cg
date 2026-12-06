module

public import ProofProject.SmoothFirstOrderRegularity

@[expose] public section


/-!
# Regular parameterized first-order division

A `C^(n+1)` germ that vanishes on the zero face is exactly the last
coordinate times a `C^n` quotient.  The quotient is the explicit integral
Hadamard coefficient, so the theorem introduces no choice or unchecked
division at the face.
-/

namespace ProofProject

noncomputable section

open Filter Set

set_option maxHeartbeats 2400000

variable {P F : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Local exact first-order Taylor identity using the explicit regular
Hadamard coefficient. -/
theorem eventually_parameterized_eq_face_add_smul_firstOrderHadamard
    {n : ℕ} {f : P × ℝ → F} {p₀ : P}
    (hf : ContDiffAt ℝ (n + 1) f (p₀, 0)) :
    ∀ᶠ p in nhds (p₀, 0),
      f p = f (p.1, 0) +
        p.2 • parameterizedFirstOrderHadamardCoefficient f p := by
  have hf1 : ContDiffAt ℝ 1 f (p₀, 0) :=
    hf.of_le (by norm_num)
  have hsmooth : ∀ᶠ z in nhds (p₀, 0), ContDiffAt ℝ 1 f z :=
    hf1.eventually (by simp)
  let line : ((P × ℝ) × ℝ) → P × ℝ :=
    fun z ↦ (z.1.1, z.2 * z.1.2)
  have hsegments : ∀ᶠ p : P × ℝ in nhds (p₀, 0),
      ∀ t ∈ Icc (0 : ℝ) 1,
        ContDiffAt ℝ 1 f (line (p, t)) := by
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
  filter_upwards [hsegments] with p hp
  exact parameterized_eq_face_add_smul_firstOrderHadamard
    (f := f) (p := p.1) (a := p.2) (by
      intro t ht
      simpa [line] using hp t ht)

/-- Finite-regularity first-order Hadamard division in the last real
coordinate. -/
theorem exists_contDiffAt_factor_last
    {n : ℕ} {f : P × ℝ → F} {p₀ : P}
    (hf : ContDiffAt ℝ (n + 1) f (p₀, 0))
    (hface : ∀ᶠ p in nhds p₀, f (p, 0) = 0) :
    ∃ q : P × ℝ → F,
      ContDiffAt ℝ n q (p₀, 0) ∧
      ∀ᶠ p in nhds (p₀, 0), f p = p.2 • q p := by
  let q := parameterizedFirstOrderHadamardCoefficient f
  have hq : ContDiffAt ℝ n q (p₀, 0) :=
    contDiffAt_parameterizedFirstOrderHadamardCoefficient hf
  refine ⟨q, hq, ?_⟩
  have hf1 : ContDiffAt ℝ 1 f (p₀, 0) :=
    hf.of_le (by norm_num)
  have hsmooth : ∀ᶠ z in nhds (p₀, 0), ContDiffAt ℝ 1 f z :=
    hf1.eventually (by simp)
  let line : ((P × ℝ) × ℝ) → P × ℝ :=
    fun z ↦ (z.1.1, z.2 * z.1.2)
  have hsegments : ∀ᶠ p : P × ℝ in nhds (p₀, 0),
      ∀ t ∈ Icc (0 : ℝ) 1,
        ContDiffAt ℝ 1 f (line (p, t)) := by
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
  filter_upwards [hsegments, hface'] with p hp hfp
  have hHadamard := parameterized_eq_face_add_smul_firstOrderHadamard
    (f := f) (p := p.1) (a := p.2) (by
      intro t ht
      simpa [line] using hp t ht)
  rw [hHadamard, hfp, zero_add]

end

end ProofProject
