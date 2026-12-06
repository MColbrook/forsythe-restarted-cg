module
public import Krylov.HermitianMap
public import Krylov.HermitianMinimal
public import Krylov.HermitianLimits

/-! # Regularity on the closure of a Hermitian residual orbit -/
@[expose] public section
noncomputable section
open Filter Polynomial Set ProofProject
open scoped BigOperators Topology Classical
namespace ForsytheKrylov.Hermitian.Map
variable {ι : Type*} [Fintype ι]

theorem regular_of_subsystem {s : ℕ} {x w : ι → ℝ} (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0)
    (hw : ∀ i, 0 ≤ w i) (node : Fin s ↪ ι) (hn : ∀ j, 0 < w (node j)) : regular s x w :=
  finiteMomentGram_det_ne_zero_of_positive_subsystem (fun i => (x i)⁻¹) (tilt s x w) node
    ((inv_injective.comp hx).comp node.injective) (fun i => mul_nonneg (sq_nonneg _) (hw i))
    (fun j => mul_pos (sq_pos_of_ne_zero (pow_ne_zero _ (hx0 _))) (hn j))

theorem regular_on_closure {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0) (r : SignedRun s x y p)
    (W : ι → ℝ) (hW : W ∈ closure (range (weights y))) : regular s x W := by
  classical
  let w := weights y
  obtain ⟨hm,_,_,_,_⟩ := energy_limit (fun k i => sq_nonneg (y k i)) r.unit r.minimum r.positive r.weight_step
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hW
  choose f hf using hu
  have hlt : ∀ i, Tendsto (fun k => w (f k) i) atTop (𝓝 (W i)) := by
    intro i
    simpa only [w,hf] using tendsto_pi_nhds.mp ht i
  have hw i : 0 ≤ W i := ge_of_tendsto' (hlt i) (fun n => sq_nonneg _)
  let J := Finset.univ.filter (fun i => 0 < W i)
  have hgrade := limiting_grade (r.positive 0) (fun k => hm (Nat.zero_le k)) r.minimum hlt (J.image x)
    (by rintro _ ht; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht; exact hx0 i)
    (fun i hi => Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨by simp,lt_of_le_of_ne (hw i) hi.symm⟩))
  have hc : Fintype.card (Fin s) ≤ Fintype.card J := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using (Nat.le_succ s).trans (hgrade.trans Finset.card_image_le)
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hc
  exact regular_of_subsystem hx hx0 hw (g.trans (Function.Embedding.subtype (fun i => i ∈ J)))
    (fun j => (Finset.mem_filter.mp (g j).2).2)

theorem actual {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hs : 0 < s) (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0) (r : SignedRun s x y p)
    (k : ℕ) :
    (∀ i, P s x (weights y k) i=(p k).eval (x i)) ∧
    H s x (weights y k)=energy x (weights y k) (p k) ∧ T s x (weights y k)=weights y (k+1) := by
  have hd := regular_on_closure hx hx0 r (weights y k) (subset_closure (mem_range_self _))
  have hp := eval_eq_minimizer hs hx0 hd (r.minimum k)
  have hH : H s x (weights y k)=energy x (weights y k) (p k) := by simp [H,energy,hp]
  exact ⟨hp,hH,funext fun i => by rw [T,hp,hH,r.weight_step]⟩

/-- Both restart maps and their energies stay regular in a neighbourhood of
every point in the orbit closure. Compactness therefore gives a uniform
Lipschitz constant on a smaller neighbourhood. -/
theorem return_regular {s : ℕ} {x : ι → ℝ} {y : ℕ → ι → ℝ} {p : ℕ → ℝ[X]}
    (hs : 0 < s) (hx : Function.Injective x) (hx0 : ∀ i, x i ≠ 0) (r : SignedRun s x y p) :
    let w := weights y
    let K := closure (range w)
    IsCompact K ∧ ∀ W ∈ K, regular s x W ∧ 0 < H s x W ∧ T s x W ∈ K ∧
      ContDiffAt ℝ 1 (T s x ∘ T s x) W := by
  intro w K
  have hKsub : K ⊆ Icc (0 : ι → ℝ) 1 := by
    apply closure_minimal _ isClosed_Icc
    rintro _ ⟨k,rfl⟩
    refine ⟨fun i => sq_nonneg _,fun i => ?_⟩
    change y k i^2 ≤ 1
    rw [←r.unit k]
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ _)
  have hk : IsCompact K := isCompact_Icc.of_isClosed_subset isClosed_closure hKsub
  have hd := regular_on_closure hx hx0 r
  obtain ⟨hm,_,_,_,_⟩ := energy_limit (fun k i => sq_nonneg (y k i)) r.unit r.minimum r.positive r.weight_step
  have hp (W) (hw : W ∈ K) : 0 < H s x W := by
    obtain ⟨v,hv,hvlim⟩ := mem_closure_iff_seq_limit.mp hw
    choose f hf using hv
    have hL := (H_analytic (hd W hw)).continuousAt.tendsto.comp hvlim
    apply (r.positive 0).trans_le (ge_of_tendsto' hL (fun n => ?_))
    change _ ≤ H s x (v n)
    rw [←hf n,(actual hs hx hx0 r _).2.1]
    exact hm (Nat.zero_le _)
  have hmem (W) (hw : W ∈ K) : T s x W ∈ K := by
    obtain ⟨v,hv,hvlim⟩ := mem_closure_iff_seq_limit.mp hw
    choose f hf using hv
    refine isClosed_closure.mem_of_tendsto ((T_analytic (hd W hw) (hp W hw).ne').continuousAt.tendsto.comp hvlim)
      (Eventually.of_forall fun n => ?_)
    change T s x (v n) ∈ K
    rw [←hf n,(actual hs hx hx0 r _).2.2]
    exact subset_closure (mem_range_self _)
  exact ⟨hk,fun W hw => ⟨hd W hw,hp W hw,hmem W hw,
    ((T_analytic (hd _ (hmem W hw)) (hp _ (hmem W hw)).ne').comp (T_analytic (hd W hw) (hp W hw).ne')).contDiffAt⟩⟩

end ForsytheKrylov.Hermitian.Map
