module

public import ProofProject.SpectralAnalyticPolynomialFamilies

@[expose] public section


/-!
# Coefficientwise recentering of analytic polynomial families

Analyticity of a fixed-degree polynomial family at a displaced parameter is
most robustly transported through its finitely many coefficients.  This
module supplies the reverse direction to interpolation: local analyticity of
the coefficients through the degree bound implies joint analyticity of
polynomial evaluation at every evaluation point.

-/

namespace ProofProject

noncomputable section

open Filter Polynomial

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The finite coefficient expansion used on a local degree-`n` locus. -/
def spectralTruncatedPolynomialEval (n : ℕ) (P : E → ℝ[X])
    (yt : E × ℝ) : ℝ :=
  ∑ k : Fin (n + 1), (P yt.1).coeff (k : ℕ) * yt.2 ^ (k : ℕ)

theorem spectralTruncatedPolynomialEval_analyticAt
    {n : ℕ} {P : E → ℝ[X]} {x : E} {t : ℝ}
    (hcoeff : ∀ k : Fin (n + 1),
      AnalyticAt ℝ (fun y ↦ (P y).coeff (k : ℕ)) x) :
    AnalyticAt ℝ (spectralTruncatedPolynomialEval n P) (x, t) := by
  unfold spectralTruncatedPolynomialEval
  apply Finset.univ.analyticAt_fun_sum
  intro k _hk
  have hcoefficient : AnalyticAt ℝ
      (fun yt : E × ℝ ↦ (P yt.1).coeff (k : ℕ)) (x, t) := by
    change AnalyticAt ℝ
      ((fun y ↦ (P y).coeff (k : ℕ)) ∘ Prod.fst) (x, t)
    exact (hcoeff k).comp analyticAt_fst
  exact hcoefficient.mul (analyticAt_snd.pow (k : ℕ))

/-- Finite coefficient analyticity plus a local degree bound gives joint
analyticity of evaluation at an arbitrary point. -/
theorem parameterizedPolynomialEval_analyticAt_of_finite_coefficients
    {n : ℕ} {P : E → ℝ[X]} {x : E} {t : ℝ}
    (hcoeff : ∀ k : Fin (n + 1),
      AnalyticAt ℝ (fun y ↦ (P y).coeff (k : ℕ)) x)
    (hdegree : ∀ᶠ y in nhds x, (P y).natDegree ≤ n) :
    AnalyticAt ℝ (fun yt : E × ℝ ↦ (P yt.1).eval yt.2) (x, t) := by
  have htruncated :=
    spectralTruncatedPolynomialEval_analyticAt (t := t) hcoeff
  have hdegreePair : ∀ᶠ yt : E × ℝ in nhds (x, t),
      (P yt.1).natDegree ≤ n :=
    (show Tendsto (fun yt : E × ℝ ↦ yt.1) (nhds (x, t)) (nhds x)
      from continuousAt_fst).eventually hdegree
  have heq : (fun yt : E × ℝ ↦ (P yt.1).eval yt.2) =ᶠ[nhds (x, t)]
      spectralTruncatedPolynomialEval n P := by
    filter_upwards [hdegreePair] with yt hdeg
    unfold spectralTruncatedPolynomialEval
    let f : ℕ → ℝ := fun k ↦ (P yt.1).coeff k * yt.2 ^ k
    calc
      (P yt.1).eval yt.2 = ∑ k ∈ Finset.range (n + 1), f k := by
        exact Polynomial.eval_eq_sum_range'
          (Nat.lt_succ_of_le hdeg) yt.2
      _ = ∑ k : Fin (n + 1), f (k : ℕ) := by
        exact (Fin.sum_univ_eq_sum_range f (n + 1)).symm
  exact htruncated.congr heq.symm

/-- A neighborhood supplied by a degree domain can be reused after
recentring at any of its interior points. -/
theorem eventually_degree_le_of_mem_interior
    {n : ℕ} {P : E → ℝ[X]} {D : Set E} {x : E}
    (hx : x ∈ interior D) (hdegree : ∀ y ∈ D, (P y).natDegree ≤ n) :
    ∀ᶠ y in nhds x, (P y).natDegree ≤ n := by
  filter_upwards [(IsOpen.mem_nhds isOpen_interior hx)] with y hy
  exact hdegree y (interior_subset hy)

end

end ProofProject
