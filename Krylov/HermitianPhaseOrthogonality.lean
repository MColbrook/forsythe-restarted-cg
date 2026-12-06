module
public import Krylov.HermitianReciprocalSet
/-! # Orthogonality of a reflected limiting phase polynomial -/
@[expose] public section
noncomputable section
open Filter Polynomial RestartedCG Set
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem phase_core_orthogonality {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx : Function.Injective x) (hx0 : ∀ i, x i≠0) (r : SignedRun s x y p)
    {h : ℝ} {Q P : ℝ[X]} (hq0 : Q.eval 0=1) (hqdeg : Q.natDegree≤2*s)
    (hH : Tendsto (fun k => energy x (weights y k) (p k)) atTop (𝓝 h))
    (hQ : ∀ j, Tendsto (fun k => (p k*p (k+1)).coeff j) atTop (𝓝 (Q.coeff j)))
    (b : ℕ) (hP : admissible s P)
    (hc : ∀ j, Tendsto (fun k => (p (2*k+b)).coeff j) atTop (𝓝 (P.coeff j)))
    (J : Finset ℝ) (hJ : ∀ i, Q.eval (x i)=h → (x i)⁻¹∈J) :
    (reflect s P).IsMonicOfDegree s ∧ ∃ (T : Finset ℝ) (v : ℝ → ℝ), T⊆J ∧ s<T.card ∧
      (∀ t∈T, 0<v t) ∧ ∀ q : ℝ[X], q.natDegree < s → (∑ t∈T,v t*(reflect s P*q).eval t)=0 := by
  let w := weights y
  let z := fun i => (x i)⁻¹
  have hz : Function.Injective z := inv_injective.comp hx
  let n := fun k => 2*k+b
  have hn : StrictMono n := strictMono_nat_of_lt_succ (by intro k; dsimp [n]; omega)
  have hw (k i) : w k i ∈ Icc 0 1 := by
    refine ⟨sq_nonneg _,?_⟩
    rw [←r.unit k]; exact Finset.single_le_sum (fun i _ => sq_nonneg (y k i)) (Finset.mem_univ i)
  obtain ⟨W,hW,φ,hφ,ht⟩ := (isCompact_Icc : IsCompact (Icc (0 : ι→ℝ) 1)).tendsto_subseq
    (x:=w ∘ n) (fun k => ⟨fun i => (hw _ i).1,fun i => (hw _ i).2⟩)
  have hwt (i : ι) := tendsto_pi_nhds.mp ht i
  have hmin : minimizes s x W P := by
    refine ⟨hP,fun q hq => ?_⟩
    have hpE : Tendsto (fun k => energy x (w (n (φ k))) (p (n (φ k)))) atTop (𝓝 (energy x W P)) := by
      apply tendsto_finsetSum _; intro i _
      exact (hwt i).mul (((coefficient_eval_limit (fun k => (r.minimum (n k)).1.2) hP.2 hc (x i)).comp hφ.tendsto_atTop).pow 2)
    have hqE : Tendsto (fun k => energy x (w (n (φ k))) q) atTop (𝓝 (energy x W q)) :=
      tendsto_finsetSum _ fun i _ => (hwt i).mul_const _
    exact le_of_tendsto_of_tendsto' hpE hqE fun k => (r.minimum _).2 q hq
  have hsu := support_of_limits hx0 (fun k i => sq_nonneg (y k i)) r.unit r.minimum r.positive r.weight_step
    hq0 hqdeg hH hQ W (n ∘ φ) (hn.comp hφ).tendsto_atTop ht
  let U := Finset.univ.filter (fun i => 0 < W i)
  let T := U.image z
  have hi (i) (hu : i∈U) : Q.eval (x i)=h := hsu.1 _ (Finset.mem_image_of_mem x hu)
  have hcard : s<T.card := by
    have h := hsu.2.1
    simpa [activeValues,U,T,Finset.card_image_of_injective _ hx,Finset.card_image_of_injective _ hz] using h
  haveI : Nonempty ι := by
    obtain ⟨u,hu⟩ := Finset.card_pos.mp (show 0<T.card by omega)
    obtain ⟨i,_,_⟩ := Finset.mem_image.mp hu
    exact ⟨i⟩
  let v := fun t => x (Function.invFun z t)^(2*s)*W (Function.invFun z t)
  have hv i : v (z i)=x i^(2*s)*W i := by simp [v,Function.leftInverse_invFun hz i]
  refine ⟨⟨(reflected_monic hP).2,(reflected_monic hP).1⟩,T,v,?_,hcard,?_,?_⟩
  · intro t ht; obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp ht; exact hJ i (hi i hi')
  · intro t ht; obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp ht
    rw [hv,show 2*s=s*2 by omega,pow_mul]
    exact mul_pos (sq_pos_of_ne_zero (pow_ne_zero _ (hx0 i))) (Finset.mem_filter.mp hi').2
  · intro q hq
    rw [show T=U.image z from rfl,Finset.sum_image hz.injOn]
    simp only [hv,eval_mul,←mul_assoc]
    have horth := reciprocal_orthogonality hx0 hmin q (degree_le_natDegree.trans_lt (by exact_mod_cast hq))
    refine Eq.trans ?_ horth
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have h0 : W i=0 := le_antisymm (le_of_not_gt fun hp => hi (Finset.mem_filter.mpr ⟨by simp,hp⟩)) (hW.1 i)
    simp [h0]

end ForsytheKrylov.Hermitian
