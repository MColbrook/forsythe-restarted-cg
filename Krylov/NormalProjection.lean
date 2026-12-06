module

public import Krylov.Normal

/-! # Polynomial Krylov minimization in the original inner product space

We take the active spectral projections on their orthogonal direct sum. The
polynomial action and the residual norm identities are derived from their
defining identities. No GMRES iteration identity is assumed of a projection.
-/

@[expose] public section
noncomputable section
open Polynomial Filter Topology
open scoped BigOperators InnerProductSpace

namespace ForsytheKrylov.NormalProjection

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

structure Resolution (A : E →ₗ[ℂ] E) (x : ι → ℂ) where
  proj : ι → E →L[ℂ] E
  sum_proj : ∀ v, ∑ i, proj i v = v
  orthogonal : ∀ {i j}, i ≠ j → ∀ u v, inner ℂ (proj i u) (proj j v) = 0
  intertwines : ∀ i v, proj i (A v) = x i • proj i v

def IsRun (A : E →ₗ[ℂ] E) (s : ℕ) (r : ℕ → E) (p : ℕ → ℂ[X]) : Prop :=
  ∀ k, (p k).degree ≤ s ∧ (p k).eval 0 = 1 ∧
    (∀ q : ℂ[X], q.degree ≤ s → q.eval 0 = 1 →
      ‖aeval A (p k) (r k)‖^2 ≤ ‖aeval A q (r k)‖^2) ∧ r (k+1) = aeval A (p k) (r k)

namespace Resolution
variable {A : E →ₗ[ℂ] E} {x : ι → ℂ} (P : Resolution A x)

theorem mass (v : E) : Normal.mass (fun i => P.proj i v) = ‖v‖^2 := by
  have h (i : ι) : (∑ j, inner ℂ (P.proj i v) (P.proj j v)) =
      inner ℂ (P.proj i v) (P.proj i v) := Finset.sum_eq_single i
        (fun j _ hji => P.orthogonal hji.symm v v) (by simp)
  calc
    Normal.mass (fun i => P.proj i v) = ‖∑ i, P.proj i v‖^2 := by
      rw [@norm_sq_eq_re_inner ℂ, sum_inner]
      simp only [inner_sum, h, map_sum, Normal.mass, @norm_sq_eq_re_inner ℂ]
    _ = _ := congrArg (fun u : E => ‖u‖^2) (P.sum_proj v)

private theorem proj_pow (i : ι) (v : E) (k : ℕ) :
    P.proj i ((A^k) v) = x i^k • P.proj i v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, P.intertwines, ih, pow_succ', mul_smul]

theorem proj_polynomial (i : ι) (v : E) (p : ℂ[X]) :
    P.proj i (aeval A p v) = p.eval (x i) • P.proj i v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_smul]
  | monomial k a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X,
      Polynomial.aeval_C, Module.End.mul_apply, Algebra.algebraMap_eq_smul_one]
    simp [P.proj_pow, mul_smul]

theorem toSpectralRun {s : ℕ} (hcard : Fintype.card ι = s+1)
    (r : ℕ → E) (p : ℕ → ℂ[X]) (hr : IsRun A s r p) :
    Normal.IsSpectralRun x (fun k i => P.proj i (r k)) p := by
  have hdeg (q : ℂ[X]) : q.degree ≤ s ↔ q.degree < Fintype.card ι := by
    rw [hcard]
    by_cases hq : q = 0
    · simp [hq]
    · rw [Polynomial.degree_eq_natDegree hq]
      exact_mod_cast (Nat.lt_succ_iff (m := q.natDegree) (n := s)).symm
  have he (k : ℕ) (q : ℂ[X]) :
      Normal.mass (fun i => q.eval (x i) • P.proj i (r k)) = ‖aeval A q (r k)‖^2 := by
    simp_rw [← P.proj_polynomial]
    exact P.mass _
  intro k
  obtain ⟨hd, hp, hmin, hrec⟩ := hr k
  refine ⟨(hdeg _).mp hd, hp, fun q hqd hq0 => ?_, fun i => ?_⟩
  · rw [he, he]
    exact hmin q ((hdeg _).mpr hqd) hq0
  · change P.proj i (r (k+1)) = _
    rw [hrec, P.proj_polynomial]

end Resolution

theorem real_cardinal (x : ι → ℝ) (i : ι) :
    Normal.cardinal (fun j => (x j : ℂ)) i =
      (((Lagrange.basis Finset.univ x i).eval 0 : ℝ) : ℂ) := by
  simp [Normal.cardinal, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod]

def unitVector (v : E) : E := (↑(‖v‖⁻¹) : ℂ) • v

theorem operator_law [Nonempty ι] {A : E →ₗ[ℂ] E} {x : ι → ℂ} (P : Resolution A x)
    (s : ℕ) (hcard : Fintype.card ι = s+1) (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0)
    (r : ℕ → E) (p : ℕ → ℂ[X]) (hr : IsRun A s r p) (hactive : ∀ i, P.proj i (r 0) ≠ 0) :
    let L := Normal.cardinal x
    let w := fun k i => ‖P.proj i (r k)‖^2 / ‖r k‖^2
    (∀ k i, P.proj i (r k) ≠ 0 ∧ w (k+2) i = w k i ∧
      P.proj i (unitVector (r (k+2))) = Normal.phase (L i) • P.proj i (unitVector (r k))) ∧
    (∀ k, ‖r (k+1)‖/‖r k‖ = (Real.sqrt (∑ i, Complex.normSq (L i) / w 0 i))⁻¹) ∧
    ∀ j : ℕ, (∃ z, Tendsto (fun k => unitVector (r (2*k+j))) atTop (𝓝 z)) ↔
      ∀ i, (L i).im = 0 := by
  let u := fun k i => P.proj i (r k)
  have hs := P.toSpectralRun hcard r p hr
  have hm (k) : Normal.mass (u k) = ‖r k‖^2 := P.mass _
  have hy (k i) : Normal.direction (u k) i = P.proj i (unitVector (r k)) := by
    simp [Normal.direction, hm, unitVector, u]
  have hw (k i) : Normal.weight (u k) i = ‖P.proj i (r k)‖^2 / ‖r k‖^2 := by rw [Normal.weight, hm]
  refine ⟨fun k i => ⟨Normal.all_active x hx h0 u p hs hactive k i,
    ?_, ?_⟩, fun k => ?_, fun j => ?_⟩
  · simpa only [hw] using congrFun (Normal.run_weights_two x hx h0 u p hs hactive k) i
  · simpa only [hy] using Normal.run_phases_two x hx h0 u p hs hactive k i
  · simpa only [hm, Real.sqrt_sq (norm_nonneg _), Normal.denominator, hw] using
      Normal.run_ratio x hx h0 u p hs hactive k
  · rw [← Normal.run_parity_convergence x hx h0 u p hs hactive j]
    constructor
    · rintro ⟨z,hz⟩
      refine ⟨fun i => P.proj i z, tendsto_pi_nhds.mpr fun i => ?_⟩
      simpa only [hy, Function.comp_def] using ((P.proj i).continuous.tendsto z).comp hz
    · rintro ⟨z,hz⟩
      refine ⟨∑ i, z i, ?_⟩
      have hh := tendsto_finsetSum Finset.univ (fun i _ => (tendsto_pi_nhds.mp hz) i)
      simpa only [hy, P.sum_proj] using hh

/-- At grade s+1 on a real spectrum the normalized residuals are exactly two-periodic. -/
theorem real_grade_succ [Nonempty ι] {A : E →ₗ[ℂ] E} {x : ι → ℝ}
    (P : Resolution A (fun i => (x i : ℂ))) (s : ℕ) (hcard : Fintype.card ι = s+1)
    (hx : Function.Injective x) (h0 : ∀ i, x i ≠ 0)
    (r : ℕ → E) (p : ℕ → ℂ[X]) (hr : IsRun A s r p) (hactive : ∀ i, P.proj i (r 0) ≠ 0)
    (k : ℕ) : unitVector (r (k+2)) = unitVector (r k) := by
  have hxi := Complex.ofReal_injective.comp hx
  have hx0 (i : ι) : (↑(x i) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (h0 i)
  have hphase := (operator_law P s hcard hxi hx0 r p hr hactive).1 k
  calc
    unitVector (r (k+2)) = ∑ i, P.proj i (unitVector (r (k+2))) := (P.sum_proj _).symm
    _ = ∑ i, P.proj i (unitVector (r k)) := by
      apply Finset.sum_congr rfl
      intro i _
      have hreal : (Normal.cardinal (fun j => (x j : ℂ)) i).im = 0 := by rw [real_cardinal]; rfl
      have hh := (hphase i).2.2
      change _ = Normal.phase (Normal.cardinal (fun j => (x j : ℂ)) i) • _ at hh
      have hone : Normal.phase (Normal.cardinal (fun j => (x j : ℂ)) i) = 1 :=
        (Normal.phase_eq_one_iff _ (Normal.cardinal_ne_zero _ hxi hx0 i)).mpr hreal
      rw [hone, one_smul] at hh
      exact hh
    _ = _ := P.sum_proj _

end ForsytheKrylov.NormalProjection
