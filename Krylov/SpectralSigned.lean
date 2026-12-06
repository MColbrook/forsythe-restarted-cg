module
public import Krylov.SpectralReal

/-! Signed coordinates in the directions of the initial spectral projections. -/
@[expose] public section
noncomputable section
open Polynomial
open scoped BigOperators
namespace ForsytheKrylov.SpectralReal
variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℂ E]

def amplitude (x : ι → ℝ) (u : ι → E) (q : ℕ → ℝ[X]) : ℕ → ι → ℝ
  | 0, i => ‖u i‖
  | k+1, i => (q k).eval (x i) * amplitude x u q k i

/-- Squared spectral norms determine the objective. The signed coordinates
reconstruct the component vectors themselves, including after a component vanishes. -/
theorem signed_coordinates_norm (s : ℕ) (x : ι → ℝ) (u : ℕ → ι → E)
    (p : ℕ → ℂ[X]) (L : ℕ → ℝ) (hL : ∀ k, 0 < L k)
    (mass : ∀ k, ∑ i, ‖u k i‖^2 = L k^2)
    (active : ∀ i, u 0 i ≠ 0)
    (opt : ∀ k, (p k).degree ≤ s ∧ (p k).eval 0 = 1 ∧
      ∀ g : ℂ[X], g.degree ≤ s → g.eval 0 = 1 →
        cmass x (fun i => ‖u k i‖^2) (p k) ≤ cmass x (fun i => ‖u k i‖^2) g)
    (step : ∀ k i, u (k+1) i = (p k).eval (x i : ℂ) • u k i) :
    ∃ (y : ℕ → ι → ℝ) (q : ℕ → ℝ[X]) (v : ι → E),
      Hermitian.SignedRun s x y q ∧ (∀ i, ‖v i‖ = 1) ∧
      (∀ k, Hermitian.energy x (Hermitian.weights y k) (q k) = (L (k+1)/L k)^2) ∧
      ∀ k i, u k i = ((L k * y k i : ℝ) : ℂ) • v i := by
  let q := fun k => NormalReal.coeffRe (p k)
  let v := fun i => ((‖u 0 i‖⁻¹ : ℝ) : ℂ) • u 0 i
  let a := amplitude x (u 0) q
  let y := fun k i => a k i/L k
  have hm (k : ℕ) := real_minimum s x (fun i => ‖u k i‖^2)
    (fun i => sq_nonneg _) (p k) (opt k).1 (opt k).2.1 (opt k).2.2
  have hv (i : ι) : ‖v i‖ = 1 := by
    simp [v,norm_smul, norm_ne_zero_iff.mpr (active i)]
  have ha (k : ℕ) (i : ι) : u k i = (a k i : ℂ) • v i := by
    induction k with
    | zero =>
      simp [a, amplitude, v, smul_smul, norm_ne_zero_iff.mpr (active i)]
    | succ k ih =>
      rw [step]
      change _ = (↑((q k).eval (x i) * a k i) : ℂ) • v i
      rw [Complex.ofReal_mul, mul_smul, ← ih]
      by_cases hz : u k i = 0
      · simp [hz]
      · congr 1
        apply Complex.ext
        · simp [q, eval_re]
        · simpa using (hm k).2 i (pow_ne_zero 2 (norm_ne_zero_iff.mpr hz))
  have hsq (k : ℕ) (i : ι) : ‖u k i‖^2 = a k i^2 := by
    conv_lhs => rw [ha k i, norm_smul, hv, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsum (k : ℕ) : ∑ i, a k i^2 = L k^2 := by simpa only [hsq] using mass k
  have he (k : ℕ) (g : ℝ[X]) : Hermitian.energy x (Hermitian.weights y k) g =
      Hermitian.energy x (fun i => ‖u k i‖^2) g / L k^2 := by
    unfold Hermitian.energy
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Hermitian.weights, y, div_pow, hsq]
    ring
  have hnext (k : ℕ) : Hermitian.energy x (Hermitian.weights y k) (q k) = (L (k+1)/L k)^2 := by
    rw [he,div_pow,← hsum (k+1)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change ‖u k i‖^2 * _ = ((q k).eval (x i) * a k i)^2
    rw [hsq]; ring
  refine ⟨y,q,v,⟨?_, ?_, ?_, ?_⟩,hv,hnext,?_⟩
  · intro k
    simp only [y,div_pow,← Finset.sum_div, hsum, div_self (pow_ne_zero 2 (hL k).ne')]
  · intro k
    refine ⟨(hm k).1.1, fun g hg => ?_⟩
    rw [he, he]
    exact div_le_div_of_nonneg_right ((hm k).1.2 g hg) (sq_nonneg _)
  · intro k
    rw [hnext]
    exact pow_pos (div_pos (hL _) (hL _)) _
  · intro k i
    rw [hnext, Real.sqrt_sq (div_nonneg (hL _).le (hL _).le)]
    change (q k).eval (x i)*a k i/L (k+1) = (q k).eval (x i)*(a k i/L k)/(L (k+1)/L k)
    field_simp [(hL k).ne', (hL (k+1)).ne']
  · intro k i
    have h : L k * y k i = a k i := by dsimp [y]; field_simp [(hL k).ne']
    rw [h, ha k i]

theorem signed_coordinates (s : ℕ) (x : ι → ℝ) (u : ℕ → ι → E)
    (p : ℕ → ℂ[X]) (L : ℕ → ℝ) (hL : ∀ k, 0 < L k)
    (mass : ∀ k, ∑ i, ‖u k i‖^2 = L k^2)
    (active : ∀ i, u 0 i ≠ 0)
    (opt : ∀ k, (p k).degree ≤ s ∧ (p k).eval 0 = 1 ∧
      ∀ g : ℂ[X], g.degree ≤ s → g.eval 0 = 1 →
        cmass x (fun i => ‖u k i‖^2) (p k) ≤ cmass x (fun i => ‖u k i‖^2) g)
    (step : ∀ k i, u (k+1) i = (p k).eval (x i : ℂ) • u k i) :
    ∃ (y : ℕ → ι → ℝ) (q : ℕ → ℝ[X]) (v : ι → E),
      Hermitian.SignedRun s x y q ∧ (∀ i, ‖v i‖ = 1) ∧
      ∀ k i, u k i = ((L k * y k i : ℝ) : ℂ) • v i := by
  obtain ⟨y,q,v,hr,hv,_,he⟩ := signed_coordinates_norm s x u p L hL mass active opt step
  exact ⟨y,q,v,hr,hv,he⟩

end ForsytheKrylov.SpectralReal
