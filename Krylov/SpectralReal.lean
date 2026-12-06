module
public import Krylov.HermitianMinimal
public import Krylov.NormalReal
public import Krylov.NormalSpectral

/-! A complex minimum-residual polynomial on a real spectrum acts on
each nonzero residual component by its real part. This reduction retains
the sign of the component on successive restarts. -/
@[expose] public section
noncomputable section
open Polynomial Filter
open scoped BigOperators Topology
namespace ForsytheKrylov.SpectralReal
variable {ι : Type*} [Fintype ι]

theorem eval_re (p : ℂ[X]) (t : ℝ) :
    (NormalReal.coeffRe p).eval t = (p.eval (t : ℂ)).re := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [NormalReal.coeffRe_add, hp, hq]
  | monomial k a =>
    simp [NormalReal.coeffRe_monomial, eval_monomial, ← Complex.ofReal_pow, Complex.mul_re]

def cmass (x w : ι → ℝ) (p : ℂ[X]) :=
  ∑ i, w i * Complex.normSq (p.eval (x i : ℂ))

theorem mass_cast (x w : ι → ℝ) (p : ℝ[X]) :
    cmass x w (p.map Complex.ofRealHom) = Hermitian.energy x w p := by
  unfold cmass Hermitian.energy
  apply Finset.sum_congr rfl
  intro i _
  change _ * Complex.normSq ((p.map Complex.ofRealHom).eval (Complex.ofRealHom (x i))) = _
  rw [Polynomial.eval_map_apply]
  simp [Complex.normSq_apply, pow_two]

theorem mass_split (x w : ι → ℝ) (p : ℂ[X]) :
    cmass x w p = Hermitian.energy x w (NormalReal.coeffRe p) +
      ∑ i, w i * ((p.eval (x i : ℂ)).im)^2 := by
  unfold cmass Hermitian.energy
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_re, Complex.normSq_apply]
  ring

/-- The imaginary part can survive only at a node of zero weight. -/
theorem real_minimum (s : ℕ) (x w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (p : ℂ[X]) (hd : p.degree ≤ s) (h₀ : p.eval 0 = 1)
    (hm : ∀ q : ℂ[X], q.degree ≤ s → q.eval 0 = 1 → cmass x w p ≤ cmass x w q) :
    Hermitian.minimizes s x w (NormalReal.coeffRe p) ∧
      ∀ i, w i ≠ 0 → (p.eval (x i : ℂ)).im = 0 := by
  let q := NormalReal.coeffRe p
  have hdq : q.degree ≤ s := (NormalReal.coeffRe_degree _).trans hd
  have hq₀ := NormalReal.coeffRe_zero p h₀
  have limit (g : ℝ[X]) (hg : g.degree ≤ s) (hg₀ : g.eval 0 = 1) :
      cmass x w p ≤ Hermitian.energy x w g := by
    rw [← mass_cast]
    apply hm _ (Polynomial.degree_map_le.trans hg)
    simpa [Polynomial.coeff_zero_eq_eval_zero] using congrArg Complex.ofReal (show g.coeff 0 = 1 by simpa [Polynomial.coeff_zero_eq_eval_zero] using hg₀)
  have hnon (i : ι) : 0 ≤ w i * ((p.eval (x i : ℂ)).im)^2 := mul_nonneg (hw i) (sq_nonneg _)
  have hz : ∑ i, w i * ((p.eval (x i : ℂ)).im)^2 = 0 := by
    have h := limit q hdq hq₀
    rw [mass_split] at h
    exact le_antisymm (by dsimp [q] at h; linarith) (Finset.sum_nonneg fun i _ => hnon i)
  have he : cmass x w p = Hermitian.energy x w q := by rw [mass_split, hz, add_zero]
  constructor
  · refine ⟨⟨hq₀, Polynomial.natDegree_le_iff_degree_le.mpr hdq⟩, ?_⟩
    intro g hg
    rw [← he]
    exact limit g (Polynomial.natDegree_le_iff_degree_le.mp hg.2) hg.1
  · intro i hi
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hnon i)).mp hz i (Finset.mem_univ i)
    exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp ((mul_eq_zero.mp h).resolve_left hi)

end ForsytheKrylov.SpectralReal
