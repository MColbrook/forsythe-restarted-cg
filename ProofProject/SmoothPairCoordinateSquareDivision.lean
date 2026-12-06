module

public import ProofProject.SmoothFirstOrderRegularDivision
public import ProofProject.SmoothHadamardRegularDivision

@[expose] public section


/-!
# Finite-smoothness ordinary square division in two coordinate normals

This is the retained-regularity version of `PairCoordinateSquareDivision`.
For coordinates `((p,s),z)`, a `C^(n+2)` scalar germ whose value and two
normal first derivatives vanish on the corner has an exact decomposition

`f = z^2 a + z*s*b + s^2*c`

with all three coefficients `C^n` at the base point.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 2400000

variable {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- Exact two-normal quadratic decomposition retaining `n` derivatives of
all three coefficients. -/
theorem exists_contDiffAt_pair_sq_decomposition_last_two
    {n : ℕ} {f : (P × ℝ) × ℝ → ℝ} {p₀ : P}
    (hf : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞) f ((p₀, 0), 0))
    (hcorner : ∀ᶠ p in nhds p₀, f ((p, 0), 0) = 0)
    (hlinearS : ∀ᶠ p in nhds p₀,
      fderiv ℝ (fun ps : P × ℝ ↦ f (ps, 0)) (p, 0) (0, 1) = 0)
    (hlinearZ : ∀ᶠ p in nhds p₀,
      fderiv ℝ f ((p, 0), 0) (0, 1) = 0) :
    ∃ a b c : (P × ℝ) × ℝ → ℝ,
      ContDiffAt ℝ (↑n : WithTop ℕ∞) a ((p₀, 0), 0) ∧
      ContDiffAt ℝ (↑n : WithTop ℕ∞) b ((p₀, 0), 0) ∧
      ContDiffAt ℝ (↑n : WithTop ℕ∞) c ((p₀, 0), 0) ∧
      ∀ᶠ x in nhds ((p₀, 0), 0),
        f x = x.2 ^ 2 * a x + x.2 * x.1.2 * b x +
          x.1.2 ^ 2 * c x := by
  let base : (P × ℝ) × ℝ := ((p₀, 0), 0)
  let A : (P × ℝ) × ℝ → ℝ :=
    parameterizedFirstOrderHadamardCoefficient f
  have hf' : ContDiffAt ℝ (↑((n + 1) + 1) : WithTop ℕ∞) f base := by
    simpa only [base, Nat.add_assoc] using hf
  have hA : ContDiffAt ℝ (↑(n + 1) : WithTop ℕ∞) A base := by
    simpa only [A] using
      (contDiffAt_parameterizedFirstOrderHadamardCoefficient
        (P := P × ℝ) (F := ℝ) (n := n + 1) hf')
  have hTaylor : ∀ᶠ x in nhds base,
      f x = f (x.1, 0) + x.2 * A x := by
    simpa only [A, smul_eq_mul] using
      (eventually_parameterized_eq_face_add_smul_firstOrderHadamard
        (P := P × ℝ) (F := ℝ) (n := n + 1) hf')
  let f₀ : P × ℝ → ℝ := fun ps ↦ f (ps, 0)
  have hf₀ : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞) f₀ (p₀, 0) := by
    have hinsert : ContDiffAt ℝ (↑(n + 2) : WithTop ℕ∞)
        (fun ps : P × ℝ ↦ (ps, (0 : ℝ))) (p₀, 0) := by
      fun_prop
    exact hf.comp (p₀, 0) hinsert
  obtain ⟨c₀, hc₀, hcfactor⟩ :=
    exists_contDiffAt_sq_factor_last
      (P := P) (F := ℝ) (n := n) hf₀ hcorner hlinearS
  let c : (P × ℝ) × ℝ → ℝ := fun x ↦ c₀ x.1
  have hc : ContDiffAt ℝ (↑n : WithTop ℕ∞) c base := by
    have hfst : ContDiffAt ℝ (↑n : WithTop ℕ∞)
        (fun x : (P × ℝ) × ℝ ↦ x.1) base := by
      fun_prop
    have hc₀' : ContDiffAt ℝ (↑n : WithTop ℕ∞) c₀ base.1 := by
      simpa only [base] using hc₀
    exact hc₀'.comp base hfst
  let A₀ : P × ℝ → ℝ := fun ps ↦ A (ps, 0)
  have hA₀ : ContDiffAt ℝ (↑(n + 1) : WithTop ℕ∞) A₀ (p₀, 0) := by
    have hinsert : ContDiffAt ℝ (↑(n + 1) : WithTop ℕ∞)
        (fun ps : P × ℝ ↦ (ps, (0 : ℝ))) (p₀, 0) := by
      fun_prop
    exact hA.comp (p₀, 0) hinsert
  have hA₀face : ∀ᶠ p in nhds p₀, A₀ (p, 0) = 0 := by
    filter_upwards [hlinearZ] with p hp
    simpa [A₀, A] using hp
  obtain ⟨b₀, hb₀, hbfactor⟩ :=
    exists_contDiffAt_factor_last
      (P := P) (F := ℝ) (n := n) hA₀ hA₀face
  let b : (P × ℝ) × ℝ → ℝ := fun x ↦ b₀ x.1
  have hb : ContDiffAt ℝ (↑n : WithTop ℕ∞) b base := by
    have hfst : ContDiffAt ℝ (↑n : WithTop ℕ∞)
        (fun x : (P × ℝ) × ℝ ↦ x.1) base := by
      fun_prop
    have hb₀' : ContDiffAt ℝ (↑n : WithTop ℕ∞) b₀ base.1 := by
      simpa only [base] using hb₀
    exact hb₀'.comp base hfst
  let deltaA : (P × ℝ) × ℝ → ℝ := fun x ↦
    A x - A (x.1, 0)
  have hdeltaA : ContDiffAt ℝ (↑(n + 1) : WithTop ℕ∞) deltaA base := by
    have hreset : ContDiffAt ℝ (↑(n + 1) : WithTop ℕ∞)
        (fun x : (P × ℝ) × ℝ ↦ (x.1, (0 : ℝ))) base := by
      fun_prop
    have hAreset : ContDiffAt ℝ (↑(n + 1) : WithTop ℕ∞)
        (fun x ↦ A (x.1, 0)) base := by
      have hout : ContDiffAt ℝ (↑(n + 1) : WithTop ℕ∞) A (base.1, 0) := by
        simpa only [base] using hA
      exact hout.comp base hreset
    exact hA.sub hAreset
  have hdeltaFace : ∀ᶠ ps in nhds (p₀, 0),
      deltaA (ps, 0) = 0 := by
    filter_upwards [] with ps
    simp only [deltaA, sub_self]
  obtain ⟨a, ha, hafactor⟩ :=
    exists_contDiffAt_factor_last
      (P := P × ℝ) (F := ℝ) (n := n) hdeltaA hdeltaFace
  have hfstTendsto : Tendsto
      (fun x : (P × ℝ) × ℝ ↦ x.1)
      (nhds base) (nhds (p₀, 0)) := by
    have hfst : ContinuousAt
        (fun x : (P × ℝ) × ℝ ↦ x.1) base := by
      fun_prop
    simpa only [base] using hfst.tendsto
  have hcfactor' : ∀ᶠ x in nhds base,
      f₀ x.1 = x.1.2 ^ 2 * c x := by
    have h := hfstTendsto.eventually hcfactor
    simpa only [c, smul_eq_mul] using h
  have hbfactor' : ∀ᶠ x in nhds base,
      A₀ x.1 = x.1.2 * b x := by
    have h := hfstTendsto.eventually hbfactor
    simpa only [b, smul_eq_mul] using h
  refine ⟨a, b, c, ha, hb, hc, ?_⟩
  filter_upwards [hTaylor, hcfactor', hbfactor', hafactor] with
      x htx hcx hbx hax
  change f x = x.2 ^ 2 * a x + x.2 * x.1.2 * b x +
    x.1.2 ^ 2 * c x
  change f x = f₀ x.1 + x.2 * A x at htx
  change A₀ x.1 = x.1.2 * b x at hbx
  change deltaA x = x.2 * a x at hax
  have hAexpand : A x = A₀ x.1 + deltaA x := by
    simp only [A₀, deltaA, add_sub_cancel]
  rw [htx, hcx, hAexpand, hbx, hax]
  ring

end

end ProofProject
