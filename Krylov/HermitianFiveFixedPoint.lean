module
public import Krylov.HermitianFiveTest

/-! # Exclusion at a single, distinct off-spectrum trial point -/
@[expose] public section
noncomputable section
open Polynomial Set Filter RestartedCG
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian

theorem five_fixed_point_exclusion (J : Finset ℝ) (z g h C : ℝ) (H : ℕ → ℝ)
    (M : ℝ[X]) (q K : ℕ → ℝ[X]) (hJ : J.card=5) (hz : z∉J) (hgz : g≠z) (hg : g∉J)
    (hM : M.IsMonicOfDegree 6) (hh : 0<h) (hMg : M.eval g<0) (hMz : 0<M.eval z)
    (hn : ∀ t∈J, M.eval t≠0) (hHp : ∀ k, 0<H k) (hHl : ∀ k, H k≤h)
    (hH : Tendsto H atTop (𝓝 h)) (hC : 0≤C) :
    let D := Lagrange.nodal J id
    let T := insert z J
    let S := insert g T
    D.eval g/D.eval z<0 → 0<D.eval g*(z-g) →
    (∀ k, (q k-M).natDegree≤5) →
    (∀ k t, t∈S → |(q k-M).eval t/M.eval t|≤C*(h-H k)) →
    (∀ᶠ k in atTop, ∀ t∈S, (q k).eval t≠0 ∧ (K k).eval t≠0 ∧ (K (k+1)).eval t≠0) →
    (∀ᶠ k in atTop, ∀ t∈insert g J,
      Real.log (h*((q k).eval t*(K k).eval t/(H (k+1)*(K (k+1)).eval t))/M.eval t)=0) →
    (∀ᶠ k in atTop, 0 ≤ Real.log (h*((q k).eval z*(K k).eval z/
        (H (k+1)*(K (k+1)).eval z))/M.eval z)) →
    ∀ φ : ℕ → ℕ, StrictMono φ → Tendsto (fun k ↦ (K (φ k)).eval g) atTop (𝓝 0) →
      (∀ t∈T, ∃ v≠0, Tendsto (fun k ↦ (K (φ k)).eval t) atTop (𝓝 v)) → False := by
  intro D T S hr hs hd hbound hNZ hexact hsign φ hφ hKg hKlim
  obtain ⟨a,ag,az,atotal,hcan⟩ := five_test_coefficients J z g M hJ hz hgz hg hM hMg hMz hn hr hs
  let v := fun k t ↦ (q k-M).eval t / M.eval t
  let b := fun k t ↦ Real.log ((K k).eval t)
  have hgS : g∈S := Finset.mem_insert_self _ _
  have hgT : g∉T := by simp [T,hgz,hg]
  have hMg' (t) (ht : t∈S) : M.eval t≠0 := by
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact hMg.ne
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact hMz.ne'
    · exact hn _ ht
  apply weighted_log_exclusion S g hgS a H b v h C ag atotal hh hC hHp hHl hH hbound
    (fun k ↦ hcan _ (hd k)) _ φ hφ
  · have hs' : Tendsto (fun k ↦ (K (φ k)).eval g) atTop (𝓝[≠] (0:ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨hKg,(hφ.tendsto_atTop.eventually hNZ).mono fun _ h ↦ (h g hgS).2.1⟩
    exact Real.tendsto_log_nhdsNE_zero.comp hs'
  · intro t ht
    have htT : t∈T := by simpa only [S,Finset.erase_insert hgT] using ht
    obtain ⟨u,hu,htend⟩ := hKlim t htT
    exact ⟨Real.log u,(Real.continuousAt_log hu).tendsto.comp htend⟩
  · filter_upwards [hNZ,hexact,hsign] with k hk hk' hkz
    apply Finset.sum_nonpos; intro t ht
    have ⟨hq,hk0,hk1⟩ := hk t ht
    have hpos := (hHp (k+1)).ne'
    have hmt := hMg' t ht
    have harg : 1+v k t=(q k).eval t/M.eval t := by
      dsimp only [v]; rw [eval_sub,sub_div,div_self hmt]; ring
    have hinc : Real.log (1+v k t)+Real.log (h/H (k+1))+b k t-b (k+1) t =
        Real.log (h*((q k).eval t*(K k).eval t/(H (k+1)*(K (k+1)).eval t))/M.eval t) := by
      simp only [b,harg]
      have hm := mul_ne_zero hq hk0
      have hd := mul_ne_zero hpos hk1
      have hn' := div_ne_zero hm hd
      rw [Real.log_div hq hmt,Real.log_div hh.ne' hpos,Real.log_div (mul_ne_zero hh.ne' hn') hmt,
        Real.log_mul hh.ne' hn',Real.log_div hm hd,Real.log_mul hq hk0,Real.log_mul hpos hk1]
      ring
    rw [hinc]
    by_cases eqz : t=z
    · subst t; exact mul_nonpos_of_nonpos_of_nonneg az.le hkz
    · have ht' : t∈insert g J := by
        rcases Finset.mem_insert.mp ht with e|ht'
        · exact Finset.mem_insert.mpr (Or.inl e)
        · exact Finset.mem_insert_of_mem ((Finset.mem_insert.mp ht').resolve_left eqz)
      rw [hk' t ht',mul_zero]

end ForsytheKrylov.Hermitian
