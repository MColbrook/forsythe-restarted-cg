module

public import ProofProject.SmoothHadamardRegularity

@[expose] public section


/-!
# Square division at a rank-one normal crossing

The quadratic-gcd collision has one linear normal and one residual
normal-crossing coordinate. In coordinates `(p,u,v,z)`, the fixed ideal has
the model `(z,u*v)`. This module gives the final elementary Hadamard step:
if the trace at `z = 0` is divisible by `(u*v)^2` and its first `z` derivative
is divisible by `u*v`, then the full germ belongs to `(z,u*v)^2`.

This statement does not assert the tied-Morse coordinate model.
It isolates that geometric input from the subsequent smooth division.
-/

namespace ProofProject

noncomputable section

open Filter Set

set_option maxHeartbeats 2400000

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- In coordinates `(((p,u),v),z)`, normal-crossing square data on the
`z = 0` face gives an exact square decomposition in the pair `(z,u*v)`.
All three coefficients retain `n` derivatives from `C^(n+2)` input. -/
theorem exists_contDiffAt_normalCrossing_pair_sq_decomposition_last_three
    {n : ℕ} {f : ((P × ℝ) × ℝ) × ℝ → ℝ} {p₀ : P}
    {faceSquare faceCross : (P × ℝ) × ℝ → ℝ}
    (hf : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞) f (((p₀, 0), 0), 0))
    (hfaceSquare : ContDiffAt ℝ (↑n : WithTop ℕ∞)
      faceSquare ((p₀, 0), 0))
    (hfaceCross : ContDiffAt ℝ (↑n : WithTop ℕ∞)
      faceCross ((p₀, 0), 0))
    (hvalue : ∀ᶠ q in nhds ((p₀, 0), 0),
      f (q, 0) = (q.1.2 * q.2) ^ 2 * faceSquare q)
    (hprimary : ∀ᶠ q in nhds ((p₀, 0), 0),
      fderiv ℝ f (q, 0) (0, 1) =
        (q.1.2 * q.2) * faceCross q) :
    ∃ quad cross opposite : ((P × ℝ) × ℝ) × ℝ → ℝ,
      ContDiffAt ℝ (↑n : WithTop ℕ∞) quad (((p₀, 0), 0), 0) ∧
      ContDiffAt ℝ (↑n : WithTop ℕ∞) cross (((p₀, 0), 0), 0) ∧
      ContDiffAt ℝ (↑n : WithTop ℕ∞) opposite (((p₀, 0), 0), 0) ∧
      ∀ᶠ x in nhds (((p₀, 0), 0), 0),
        f x = x.2 ^ 2 * quad x +
          x.2 * (x.1.1.2 * x.1.2) * cross x +
          (x.1.1.2 * x.1.2) ^ 2 * opposite x := by
  let Face := (P × ℝ) × ℝ
  let base : Face × ℝ := (((p₀, 0), 0), 0)
  let quad : Face × ℝ → ℝ :=
    parameterizedSecondOrderHadamardCoefficient f
  let cross : Face × ℝ → ℝ := fun x ↦ faceCross x.1
  let opposite : Face × ℝ → ℝ := fun x ↦ faceSquare x.1
  have hquad : ContDiffAt ℝ (↑n : WithTop ℕ∞) quad base := by
    simpa only [quad, Face, base] using
      (contDiffAt_parameterizedSecondOrderHadamardCoefficient hf)
  have hcross : ContDiffAt ℝ (↑n : WithTop ℕ∞) cross base := by
    have hfst : ContDiffAt ℝ (↑n : WithTop ℕ∞)
        (fun x : Face × ℝ ↦ x.1) base := by
      fun_prop
    exact hfaceCross.comp base hfst
  have hopposite : ContDiffAt ℝ (↑n : WithTop ℕ∞) opposite base := by
    have hfst : ContDiffAt ℝ (↑n : WithTop ℕ∞)
        (fun x : Face × ℝ ↦ x.1) base := by
      fun_prop
    exact hfaceSquare.comp base hfst
  have hfTwo : ContDiffAt ℝ 2 f base := by
    simpa only [Face, base] using hf.of_le (by norm_num)
  have hsmooth : ∀ᶠ x in nhds base, ContDiffAt ℝ 2 f x :=
    hfTwo.eventually (by simp)
  let line : ((Face × ℝ) × ℝ) → Face × ℝ := fun q ↦
    (q.1.1, q.2 * q.1.2)
  have hsegments : ∀ᶠ x in nhds base,
      ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (line (x, t)) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t ht
    have hcont : ContinuousAt line (base, t) := by
      dsimp only [line]
      fun_prop
    have hlineBase : line (base, t) = base := by
      simp [line, base]
    change Tendsto line (nhds (base, t)) (nhds (line (base, t))) at hcont
    rw [hlineBase] at hcont
    exact hcont hsmooth
  have hfst : ContinuousAt (fun x : Face × ℝ ↦ x.1) base := by
    fun_prop
  have hvalue' : ∀ᶠ x in nhds base,
      f (x.1, 0) = (x.1.1.2 * x.1.2) ^ 2 * opposite x := by
    have h := hfst.tendsto.eventually hvalue
    simpa only [opposite] using h
  have hprimary' : ∀ᶠ x in nhds base,
      fderiv ℝ f (x.1, 0) (0, 1) =
        (x.1.1.2 * x.1.2) * cross x := by
    have h := hfst.tendsto.eventually hprimary
    simpa only [cross] using h
  refine ⟨quad, cross, opposite, hquad, hcross, hopposite, ?_⟩
  filter_upwards [hsegments, hvalue', hprimary'] with x hx hval hlin
  have hTaylor := map_add_smul_eq_secondOrderHadamard
    (f := f) (x := (x.1, (0 : ℝ))) (e := (0, 1)) (a := x.2)
    (by
      intro t ht
      simpa [line, smul_eq_mul] using hx t ht)
  have hxcoord : (x.1, (0 : ℝ)) + x.2 • (0, 1) = x := by
    ext <;> simp
  rw [hxcoord] at hTaylor
  change f x = x.2 ^ 2 * quad x +
    x.2 * (x.1.1.2 * x.1.2) * cross x +
      (x.1.1.2 * x.1.2) ^ 2 * opposite x
  rw [hTaylor, hval, hlin]
  simp only [smul_eq_mul]
  dsimp only [quad, parameterizedSecondOrderHadamardCoefficient]
  ring

/-- Replacing the crossing generator `t` by `s = unit*t + z*d` does not
change the generated square.  The explicit coefficients below avoid any
appeal to ideal theory. -/
theorem normalCrossing_pair_sq_decomposition_change_opposite
    {E : Type} {f z t s unit unitInv d a b c : E → ℝ} {l : Filter E}
    (hinv : ∀ᶠ x in l, unitInv x * unit x = 1)
    (hs : ∀ᶠ x in l, s x = unit x * t x + z x * d x)
    (hf : ∀ᶠ x in l, f x = z x ^ 2 * a x + z x * t x * b x + t x ^ 2 * c x) :
    ∀ᶠ x in l,
      f x = z x ^ 2 *
          (a x - unitInv x * d x * b x +
            unitInv x ^ 2 * d x ^ 2 * c x) +
        z x * s x *
          (unitInv x * b x - 2 * unitInv x ^ 2 * d x * c x) +
        s x ^ 2 * (unitInv x ^ 2 * c x) := by
  filter_upwards [hinv, hs, hf] with x hunit hsx hfx
  have ht : t x = unitInv x * (s x - z x * d x) := by
    calc
      t x = 1 * t x := by ring
      _ = (unitInv x * unit x) * t x := by rw [hunit]
      _ = unitInv x * (s x - z x * d x) := by rw [hsx]; ring
  rw [hfx, ht]
  ring

end

end ProofProject
