module
public import Krylov.HermitianSixGeometry
public import RestartedCG.SixNodeDualRootFromOrbit
/-! # Interior sign changes of the reciprocal dual polynomial

The finite nodal sign argument is adapted from
`RestartedCG.sixNodeDualRootFromOrbit`. It only uses positivity of
the tilted weights and the three alternating gaps of each phase cubic.
-/
@[expose] public section
noncomputable section
open Filter Polynomial RestartedCG
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian

def AlternatingCubic (e : Fin 6 → ℝ) (p : ℝ[X]) : Prop :=
  ∃ x∈Set.Ioo (e 0) (e 1), ∃ y∈Set.Ioo (e 2) (e 3), ∃ z∈Set.Ioo (e 4) (e 5),
    p=(X-C x)*(X-C y)*(X-C z)

theorem six_interior_signs (e : Fin 6 → ℝ) (A : Finset ℝ) (K P : ℕ → ℝ[X]) (Pe Po : ℝ[X])
    (w : ℕ → ℝ → ℝ) (H : ℕ → ℝ) (he : StrictMono e) :
    let J := Finset.univ.image e
    let S := J∪A
    (∀ p, p=Pe ∨ p=Po → AlternatingCubic e p) →
    (∀ g∈A, g∈Set.Ioo (e 0) (e 1) ∨ g∈Set.Ioo (e 2) (e 3) ∨ g∈Set.Ioo (e 4) (e 5)) →
    (∀ k,0<H k) → (∀ k t, t∈S → 0<w k t) →
    (∀ k t,t∈S → w k t*(P k).eval t=H k*(K k).eval t/(Lagrange.nodal S id).derivative.eval t) →
    (∀ t∈S,Tendsto (fun k => (P (2*k)).eval t) atTop (𝓝 (Pe.eval t))) →
    (∀ t∈S,Tendsto (fun k => (P (2*k+1)).eval t) atTop (𝓝 (Po.eval t))) →
    ∀ᶠ n in atTop, (K n).eval (e 1)*(K n).eval (e 2)<0 ∧ (K n).eval (e 3)*(K n).eval (e 4)<0 := by
  intro J S hCubic hExterior hHK hw hDual hPe hPo
  have hNode (i : Fin 6) : e i ∈ J := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have heS (i : Fin 6) : e i ∈ S := Finset.mem_union_left A (hNode i)
  have h12 := he (show (1 : Fin 6) < 2 from by decide)
  have h23 := he (show (2 : Fin 6) < 3 from by decide)
  have h34 := he (show (3 : Fin 6) < 4 from by decide)
  have hCorePairs (x : ℝ) (hx : x ∈ J) :
      (x ≤ e 1 ∨ e 2 ≤ x) ∧ (x ≤ e 3 ∨ e 4 ≤ x) := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    constructor
    · by_cases hi : i.val ≤ 1
      · exact Or.inl (he.monotone hi)
      · exact Or.inr (he.monotone (show (2 : Fin 6).val ≤ i.val from by omega))
    · by_cases hi : i.val ≤ 3
      · exact Or.inl (he.monotone hi)
      · exact Or.inr (he.monotone (show (4 : Fin 6).val ≤ i.val from by omega))
  have hFullPairs (x : ℝ) (hx : x ∈ S) :
      (x ≤ e 1 ∨ e 2 ≤ x) ∧ (x ≤ e 3 ∨ e 4 ≤ x) := by
    rcases Finset.mem_union.mp hx with h | h
    · exact hCorePairs x h
    rcases hExterior x h with h | h | h
    · exact ⟨Or.inl h.2.le, Or.inl ((h.2.trans (h12.trans h23)).le)⟩
    · exact ⟨Or.inr h.1.le, Or.inl h.2.le⟩
    · exact ⟨Or.inr ((h23.trans (h34.trans h.1)).le), Or.inr h.1.le⟩
  have hPairSign (p : ℝ[X]) (hp : p = Pe ∨ p = Po) :
      0 < p.eval (e 1) * p.eval (e 2) ∧ 0 < p.eval (e 3) * p.eval (e 4) := by
    obtain ⟨x, hx, y, hy, z, hz, Hpoly⟩ := hCubic p hp
    have hPos (a : ℝ) (h₁ : x < a) (h₂ : a < y) (h₃ : a < z) : 0 < p.eval a := by
      simp only [Hpoly, eval_mul, eval_sub, eval_X, eval_C]
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (sub_pos.mpr h₁) (sub_neg.mpr h₂))
        (sub_neg.mpr h₃)
    have hNeg (a : ℝ) (h₁ : x < a) (h₂ : y < a) (h₃ : a < z) : p.eval a < 0 := by
      simp only [Hpoly, eval_mul, eval_sub, eval_X, eval_C]
      exact mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)) (sub_neg.mpr h₃)
    exact ⟨mul_pos
      (hPos _ hx.2 (h12.trans hy.1) (h12.trans (h23.trans (h34.trans hz.1))))
      (hPos _ (hx.2.trans h12) hy.1 (h23.trans (h34.trans hz.1))),
      mul_pos_of_neg_of_neg
      (hNeg _ (hx.2.trans (h12.trans h23)) hy.2 (h34.trans hz.1))
      (hNeg _ (hx.2.trans (h12.trans (h23.trans h34))) (hy.2.trans h34) hz.1)⟩
  have hEvent (a b : Fin 6)
      (hE : 0 < Pe.eval (e a) * Pe.eval (e b)) (hO : 0 < Po.eval (e a) * Po.eval (e b)) :
      ∀ᶠ n in atTop, 0 < (P n).eval (e a) * (P n).eval (e b) := by
    obtain ⟨Nₑ, hₑ⟩ := eventually_atTop.mp
      (((hPe _ (heS a)).mul (hPe _ (heS b))).eventually_const_lt hE)
    obtain ⟨Nₒ, hₒ⟩ := eventually_atTop.mp
      (((hPo _ (heS a)).mul (hPo _ (heS b))).eventually_const_lt hO)
    refine eventually_atTop.mpr ⟨2 * max Nₑ Nₒ, fun n hn ↦ ?_⟩
    let m := n / 2
    have hm : n = 2 * m + n % 2 := (Nat.div_add_mod n 2).symm
    have hMe : Nₑ ≤ max Nₑ Nₒ := le_max_left _ _
    have hMo : Nₒ ≤ max Nₑ Nₒ := le_max_right _ _
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · rw [h, add_zero] at hm
      rw [hm]
      exact hₑ m (by omega)
    · rw [h] at hm
      rw [hm]
      exact hₒ m (by omega)
  have hEven := hPairSign Pe (Or.inl rfl)
  have hOdd := hPairSign Po (Or.inr rfl)
  have hDualSign : ∀ᶠ n in atTop,
      (K n).eval (e 1) * (K n).eval (e 2) < 0 ∧ (K n).eval (e 3) * (K n).eval (e 4) < 0 := by
    filter_upwards [(hEvent 1 2 hEven.1 hOdd.1).and (hEvent 3 4 hEven.2 hOdd.2)] with n hn
    exact ⟨dualGapSignChange S _ _ (K n) (P n) (w n) (H n) (heS 1) (heS 2) h12
      (fun x hx ↦ (hFullPairs x hx).1) (hHK n) (hw n _ (heS 1)) (hw n _ (heS 2))
      hn.1 (hDual n),
      dualGapSignChange S _ _ (K n) (P n) (w n) (H n) (heS 3) (heS 4) h34
      (fun x hx ↦ (hFullPairs x hx).2) (hHK n) (hw n _ (heS 3)) (hw n _ (heS 4))
      hn.2 (hDual n)⟩
  exact hDualSign

end ForsytheKrylov.Hermitian
