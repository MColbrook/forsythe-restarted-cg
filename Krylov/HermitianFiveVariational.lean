module
public import Krylov.HermitianFiveFixedPoint
public import RestartedCG.FiniteOrthogonalSimpleRealRoots
public import RestartedCG.FiveNodeTestInterval

/-! # A fixed variational evaluation beyond all limiting dual roots

The minimum comparison and return ratio are the five-node variational estimates of Colbrook,
Stepaniants and Townsend.
-/
@[expose] public section
noncomputable section
open Polynomial Set Filter RestartedCG
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian

theorem right_variational_log (J A : Finset ℝ) (P K : ℕ → ℝ[X]) (Pe Po : ℝ[X])
    (H : ℕ → ℝ) (ν : ℕ → ℝ → ℝ) (s d : ℕ) (h β z : ℝ) :
    let S := J∪A
    let M := Pe*Po
    let D := Lagrange.nodal J id
    let DS := Lagrange.nodal S id
    Disjoint J A → S.Nonempty → 0<d → d<S.card → s<S.card →
    β<z → (∀ g∈A, g≤β) → z∉S → D.eval z<0 →
    Pe.eval z<0 → Po.eval z<0 →
    (∀ k, (P k).natDegree ≤ s) → Pe.natDegree ≤ s → Po.natDegree ≤ s →
    tendstoPolynomialCoefficients (fun k ↦ P (2*k)) Pe →
    tendstoPolynomialCoefficients (fun k ↦ P (2*k+1)) Po →
    Tendsto (fun k ↦ (P k*P (k+1)).eval z) atTop (𝓝 (M.eval z)) →
    0<h → (∀ k, 0<H k) → Tendsto H atTop (𝓝 h) →
    (∀ k, (K k).IsMonicOfDegree d) → (∀ k t, t∈S → 0<ν k t) →
    (∀ k (q : ℝ[X]), q.natDegree<d → (∑ t∈S, ν k t*(K k*q).eval t)=0) →
    (∀ k t, t∈S → ν k t*(K k).eval t=(P k).eval t/(H k*DS.derivative.eval t)) →
    (∀ k t, t∈S → ν (k+2) t*((K (k+1)).eval t)^2=
      H k/H (k+1)*(ν k t*((K k).eval t)^2)) →
    (∀ φ : ℕ → ℕ, StrictMono φ → ∃ (ψ : ℕ → ℕ) (R : ℝ[X]), StrictMono ψ ∧
      R.natDegree≤d ∧ (∀ t, R.IsRoot t → t≤β) ∧
      tendstoPolynomialCoefficients (fun k ↦ K (φ (ψ k))) R ∧
      tendstoPolynomialCoefficients (fun k ↦ K (φ (ψ k)+1)) R) →
    ∀ᶠ k in atTop, (P k*P (k+1)).eval z≠0 ∧ (K k).eval z≠0 ∧ (K (k+1)).eval z≠0 ∧
      0≤Real.log (h*((P k*P (k+1)).eval z*(K k).eval z/
        (H (k+1)*(K (k+1)).eval z))/M.eval z) := by
  intro S M D DS hJA hS hd hdS hsS hβ hA hz hDz hPe hPo hPd hedeg hodeg hEc hOc
    hq hh hHp hH hK hν hOrth hDual hTrans hCommon
  have hReal (k : ℕ) := finiteOrthogonalSimpleRealRoots S (ν k) (K k) d (hK k) hdS (hν k) (hOrth k)
  have hUpper (k : ℕ) (t : ℝ) (ht : (K k).IsRoot t) : t≤S.max' hS := by
    obtain ⟨_,_,_,hr,hInside,_⟩ := hReal k
    obtain ⟨_,_,v,hv,hv'⟩ := hInside t ((hr t).mp ht)
    exact hv'.2.le.trans (Finset.le_max' S v hv)
  obtain ⟨radius,hrad,hTest⟩ := fiveNodeTestInterval s d z β (S.max' hS) P K Pe Po
    hβ hPe hPo hPd hedeg hodeg hEc hOc (fun k ↦ (hK k).natDegree_eq.le) hUpper (by
      intro φ hφ; obtain ⟨ψ,R,hψ,hR,hr,hc,_⟩ := hCommon φ hφ
      exact ⟨ψ,R,hψ,hR,hc,hr⟩)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hTest
  have ht k (hk : N≤k) := hN k hk z (Metric.mem_ball_self hrad)
  have hprod : 0 < DS.eval z * D.eval z := by
    have hfac : DS.eval z = D.eval z*(Lagrange.nodal A id).eval z := by
      simp only [DS,D,S,Lagrange.eval_nodal,Finset.prod_union hJA]
    rw [hfac,mul_right_comm]
    exact mul_pos (mul_self_pos.mpr hDz.ne)
      (by rw [Lagrange.eval_nodal]; exact Finset.prod_pos fun t ht' ↦ sub_pos.mpr ((hA t ht').trans_lt hβ))
  have hSplits (k) : (K k).IsMonicOfDegree d ∧ (K k).Splits ∧ (K k).roots.Nodup := by
    obtain ⟨R,_,hfac,_,_,_⟩ := hReal k
    refine ⟨hK k,?_,?_⟩
    · rw [hfac]; exact Splits.prod fun _ _ ↦ Splits.X_sub_C _
    · rw [hfac,roots_prod_X_sub_C]; exact R.nodup
  let U : Set ℝ := {z}
  have hsign := ForsytheCG.fiveNodeUniformLogSign S J U P K ν H M h d N hd hh hH hHp
    (fun k ↦ (degree_le_of_natDegree_le (hPd k)).trans_lt (by exact_mod_cast hsS)) hSplits
    (fun k t ht' ↦ (hν k t ht').le) hOrth hDual hTrans (by
      rintro t (rfl : t=z)
      exact ⟨hz,by simpa only [M,eval_mul] using mul_pos_of_neg_of_neg hPe hPo,hprod⟩)
    (by rintro k hk t (rfl : t=z); exact ht k hk)
    (by rintro t (rfl : t=z); simpa only [eval_mul] using hq) (by
      intro φ hφ; obtain ⟨ψ,R,hψ,hR,hr,hc,hc'⟩ := hCommon φ hφ
      exact ⟨ψ,R,hψ,hR,fun t (e : t=z) hn ↦ hβ.not_ge (hr z (e ▸ hn)),hc,hc'⟩)
  filter_upwards [eventually_ge_atTop N] with k hk
  have h1 := ht k hk
  have h2 := ht (k+1) (by omega)
  refine ⟨by rw [eval_mul]; exact mul_ne_zero h1.1.ne h2.1.ne,
    fun eq ↦ (lt_irrefl z) (h1.2 z eq),fun eq ↦ (lt_irrefl z) (h2.2 z eq),?_⟩
  have hsg := hsign k hk z (Set.mem_singleton z)
  by_contra! hn
  have hn' : Real.log (h*ForsytheCG.fiveNodeReturnRatio P K H k z/M.eval z) < 0 := by
    simpa only [eval_mul,ForsytheCG.fiveNodeReturnRatio] using hn
  exact (not_lt_of_ge hsg) (div_pos_of_neg_of_neg hn' hDz)

end ForsytheKrylov.Hermitian
