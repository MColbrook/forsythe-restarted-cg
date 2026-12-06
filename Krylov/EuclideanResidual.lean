module
public import Krylov.Cyclic
public import Krylov.HermitianContract

/-! The affine iterate and affine residual formulations of real GMRES. -/
@[expose] public section
noncomputable section
open Finset Matrix WithLp
open scoped BigOperators
namespace KrylovAnalysis.EuclideanResidual
open Cyclic ForsytheKrylov.HermitianContract
variable {n s : ℕ}
abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
def embed (v : Vec n) : Space n := toLp 2 v
def op (A : Mat n) : Space n →ₗ[ℝ] Space n :=
  (Matrix.toEuclideanCLM (n:=Fin n) (𝕜:=ℝ) A).toLinearMap

theorem norm_embed (v : Vec n) : ‖embed v‖ = length v := by
  simp [EuclideanSpace.norm_eq, embed, length, dotProduct,pow_two]

theorem op_power (A : Mat n) (k : ℕ) (v : Vec n) :
    (op A ^ k) (embed v) = embed ((A^k).mulVec v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Module.End.mul_apply,ih,pow_succ',← Matrix.mulVec_mulVec]
    rfl

theorem attainable_fin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →ₗ[ℝ] E) (v u : E) (s : ℕ) :
    u ∈ attainable A v s ↔ ∃ c : Fin s → ℝ, u = v + ∑ j, c j • (A^(j.val+1)) v := by
  rw [attainable_iff]
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨fun j => a j.val,by rw [Fin.sum_univ_eq_sum_range (fun j => a j • (A^(j+1)) v)]⟩
  · rintro ⟨a,rfl⟩
    let b := fun j : ℕ => if h : j<s then a ⟨j,h⟩ else 0
    refine ⟨b,?_⟩
    rw [← Fin.sum_univ_eq_sum_range (fun j => b j • (A^(j+1)) v)]
    simp [b]

theorem residual_update (A : Mat n) (b x : Vec n) (c : Fin s → ℝ) :
    res A b (x + ∑ j, c j • (A^j.val).mulVec (res A b x)) =
      res A b x + ∑ j, (-c j) • (A^(j.val+1)).mulVec (res A b x) := by
  let r := res A b x
  change b-A.mulVec (x + ∑ j, c j • (A^j.val).mulVec r) = r+_
  rw [Matrix.mulVec_add,Matrix.mulVec_sum,sub_add_eq_sub_sub,sub_eq_add_neg (b - A.mulVec x),
    ← Finset.sum_neg_distrib]
  apply congrArg (r+·)
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mulVec_smul,Matrix.mulVec_mulVec,pow_succ',neg_smul]

theorem candidates (A : Mat n) (b x : Vec n) (v : Space n) :
    v ∈ attainable (op A) (embed (res A b x)) s ↔
      ∃ z ∈ space s A (res A b x) x, v = embed (res A b z) := by
  rw [attainable_fin]
  constructor
  · rintro ⟨a,rfl⟩
    refine ⟨_,⟨fun j => -a j,rfl⟩,?_⟩
    rw [residual_update]
    simp_rw [op_power]
    ext i
    simp [embed,Finset.sum_apply]
  · rintro ⟨_,⟨a,rfl⟩,rfl⟩
    refine ⟨fun j => -a j,?_⟩
    rw [residual_update]
    simp_rw [op_power]
    ext i
    simp [embed,Finset.sum_apply]

theorem convex_candidates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →ₗ[ℝ] E) (v : E) {w z : E} (hw : w ∈ attainable A v s)
    (hz : z ∈ attainable A v s) : (2:ℝ)⁻¹ • (w+z) ∈ attainable A v s := by
  obtain ⟨a,rfl⟩ := (attainable_fin _ _ _ _).1 hw
  obtain ⟨b,rfl⟩ := (attainable_fin _ _ _ _).1 hz
  apply (attainable_fin _ _ _ _).2
  refine ⟨fun j => (2:ℝ)⁻¹*(a j+b j),?_⟩
  have hv : (2:ℝ)⁻¹ • (v+v) = v := by rw [← two_smul ℝ v, smul_smul]; norm_num
  simp_rw [mul_smul,add_smul]
  rw [← Finset.smul_sum,Finset.sum_add_distrib, ← hv] 
  module

theorem unique_min {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →ₗ[ℝ] E) (v : E) {w z : E}
    (hw : isMinimum (attainable A v s) (fun y => ‖y‖^2) w)
    (hz : isMinimum (attainable A v s) (fun y => ‖y‖^2) z) : w=z := by
  have hmid := hw.2 _ (convex_candidates A v hw.1 hz.1)
  have heq := le_antisymm (hw.2 z hz.1) (hz.2 w hw.1)
  dsimp only at hmid heq
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : 0<(2:ℝ)⁻¹)] at hmid
  have hp := parallelogram_law_with_norm ℝ w z
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  nlinarith [norm_nonneg (w-z)]

def minRun (B : Space n →ₗ[ℝ] Space n) (s : ℕ) (r : ℕ → Space n) : Prop :=
  ∀ k, isMinimum (attainable B (r k) s) (fun v => ‖v‖^2) (r (k+1))

theorem of_iterates (A : Mat n) (b x₀ : Vec n) (x : ℕ → Vec n)
    (h : run s A b x₀ x (fun z => length (res A b z))) (hn : ∀ k, res A b (x k) ≠ 0) :
    minRun (op A) s (fun k => embed (res A b (x k))) := by
  intro k
  obtain ⟨hsp,hm,_⟩ := h.2 k (hn k)
  refine ⟨(candidates _ _ _ _).2 ⟨x (k+1),hsp,rfl⟩,fun v hv => ?_⟩
  obtain ⟨z,hz,rfl⟩ := (candidates _ _ _ _).1 hv
  simp only [norm_embed]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hm z hz) _

theorem to_iterates (A : Mat n) (unit : IsUnit A.det) (s : ℕ) (r : ℕ → Space n)
    (h : minRun (op A) s r) :
    ∃ (b : Vec n) (x : ℕ → Vec n), run s A b (x 0) x (fun z => length (res A b z)) ∧
      ∀ k, embed (res A b (x k)) = r k := by
  let b : Vec n := 0
  let x := fun k => A⁻¹.mulVec (-(r k).ofLp)
  have hx (k) : res A b (x k) = (r k).ofLp := by
    simp [res,b,x,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv A unit]
  have he (k) : embed (res A b (x k)) = r k := by rw [hx]; rfl
  have inj : Function.Injective (fun z => embed (res A b z)) := by
    intro u v huv
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det A).mpr unit)
    exact sub_right_inj.mp (congrArg ofLp huv)
  refine ⟨b,x,⟨rfl,fun k _ => ?_⟩,he⟩
  have hmin := h k
  rw [← he (k+1),← he k] at hmin
  obtain ⟨v,hv,hv'⟩ := (candidates _ _ _ _).1 hmin.1
  refine ⟨inj hv' ▸ hv, ?_, ?_⟩
  · intro z hz
    have hh := hmin.2 _ ((candidates _ _ _ _).2 ⟨z,hz,rfl⟩)
    simp only [norm_embed] at hh
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (Real.sqrt_nonneg _) hh
  · intro z hz hopt
    apply inj
    apply unique_min _ _ _ hmin
    refine ⟨(candidates _ _ _ _).2 ⟨z,hz,rfl⟩,fun v hv => ?_⟩
    obtain ⟨w,hw,rfl⟩ := (candidates _ _ _ _).1 hv
    simp only [norm_embed]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hopt w hw) _

end KrylovAnalysis.EuclideanResidual
