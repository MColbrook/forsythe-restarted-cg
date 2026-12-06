module
public import Mathlib

@[expose] public section
namespace KrylovAnalysis.Cyclic
open Finset
open scoped BigOperators
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Attainable residuals through order s: start with v and add arbitrary
multiples of Av,...,A^s v. -/
def attainable (A : E →ₗ[ℝ] E) (v : E) : ℕ → Set E
  | 0 => {v}
  | s+1 => {y | ∃ x ∈ attainable A v s, ∃ c : ℝ, y = x + c • (A^(s+1)) v}

/-- The affine Krylov description of the recursive candidate set. -/
theorem attainable_iff (A : E →ₗ[ℝ] E) (v y : E) (s : ℕ) :
    y ∈ attainable A v s ↔ ∃ c : ℕ → ℝ, y = v + ∑ j ∈ range s, c j • (A^(j+1)) v := by
  induction s generalizing y with
  | zero => simp [attainable]
  | succ s ih =>
    constructor
    · rintro ⟨w,hw,c,rfl⟩
      obtain ⟨a,rfl⟩ := (ih w).1 hw
      refine ⟨Function.update a s c, ?_⟩
      rw [sum_range_succ, Function.update_self, ← add_assoc]
      have he : (∑ j ∈ range s, Function.update a s c j • (A^(j+1)) v) =
          ∑ j ∈ range s, a j • (A^(j+1)) v := by
        apply sum_congr rfl
        intro j hj
        rw [Function.update_of_ne (mem_range.mp hj).ne]
      rw [he]
    · rintro ⟨a,rfl⟩
      refine ⟨_, (ih _).2 ⟨a,rfl⟩, a s, ?_⟩
      rw [sum_range_succ, add_assoc]

variable {d : ℕ} [NeZero d]
abbrev Blocks (d : ℕ) (E : Type*) := ZMod d → E

def singleBlock (i : ZMod d) (u : E) : Blocks d E := fun j ↦ if j = i then u else 0

def shift (R : E →ₗ[ℝ] E) : Blocks d E →ₗ[ℝ] Blocks d E where
  toFun x := fun j ↦ R (x (j-1))
  map_add' x y := by ext j; simp
  map_smul' c x := by ext j; simp

omit [NeZero d] in
theorem shiftPower (R : E →ₗ[ℝ] E) (u : E) (k : ℕ) :
    ((shift (d := d) R)^k) (singleBlock 0 u) = singleBlock (k : ZMod d) ((R^k) u) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ' R, Module.End.mul_apply, ih]
    funext j
    by_cases hj : j = (k : ZMod d)+1
    · simp [shift, singleBlock, hj, Module.End.mul_apply]
    · have h' : j-1 ≠ (k : ZMod d) := fun h ↦ hj (sub_eq_iff_eq_add.mp h)
      simp [shift, singleBlock, hj, h']

omit [NeZero d] in
private theorem single_add (u v : E) (c : ℝ) :
    singleBlock (0 : ZMod d) (u+c • v) = singleBlock 0 u+c • singleBlock 0 v := by
  funext j
  by_cases hj : j=0 <;> simp [singleBlock, hj]

/-- The projection of the full affine Krylov space onto the initial block is
the reduced affine Krylov space, and every reduced candidate lifts with zero
entries in all the other blocks. -/
theorem attainable_reduction (R : E →ₗ[ℝ] E) (u : E) (s : ℕ) :
    (∀ w ∈ attainable (shift (d := d) R) (singleBlock 0 u) s,
      w 0 ∈ attainable (R^d) u (s/d)) ∧
    (∀ v ∈ attainable (R^d) u (s/d),
      singleBlock 0 v ∈ attainable (shift (d := d) R) (singleBlock 0 u) s) := by
  induction s with
  | zero => simp [attainable, singleBlock]
  | succ s ih =>
    by_cases hd : d ∣ s+1
    · have hz : ((s+1 : ℕ) : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
      have hdiv := Nat.succ_div_of_dvd hd
      have hpow : R^(s+1) = (R^d)^(s/d+1) := by
        rw [← pow_mul, ← hdiv, Nat.mul_div_cancel' hd]
      rw [hdiv]
      constructor
      · rintro w ⟨x, hx, c, rfl⟩
        refine ⟨x 0, ih.1 x hx, c, ?_⟩
        simp [shiftPower, hz, hpow, singleBlock]
      · rintro v ⟨v₀, hv, c, rfl⟩
        refine ⟨singleBlock 0 v₀, ih.2 v₀ hv, c, ?_⟩
        rw [shiftPower, hz, hpow, single_add]
    · have hz : ((s+1 : ℕ) : ZMod d) ≠ 0 := fun h ↦ hd ((ZMod.natCast_eq_zero_iff _ _).1 h)
      rw [Nat.succ_div_of_not_dvd hd]
      constructor
      · rintro w ⟨x,hx,c,rfl⟩
        have hn : (0 : ZMod d) ≠ (s : ZMod d)+1 := by simpa using Ne.symm hz
        simpa [shiftPower, singleBlock, hn] using ih.1 x hx
      · intro v hv
        exact ⟨_, ih.2 v hv, 0, by simp⟩

/-- The squared Hilbert direct-sum norm used in a GMRES cycle. -/
def blockEnergy (w : Blocks d E) : ℝ := ∑ j, ‖w j‖^2

omit [NormedSpace ℝ E] in
theorem singleEnergy (u : E) : blockEnergy (singleBlock (0 : ZMod d) u) = ‖u‖^2 := by
  classical
  simp [blockEnergy, singleBlock, apply_ite]

omit [NormedSpace ℝ E] in
theorem first_le (w : Blocks d E) : ‖w 0‖^2 ≤ blockEnergy w :=
  single_le_sum (f := fun j ↦ ‖w j‖^2) (fun _ _ ↦ sq_nonneg _) (mem_univ 0)

omit [NormedSpace ℝ E] in
theorem equal_first (w : Blocks d E) (he : blockEnergy w ≤ ‖w 0‖^2) :
    w = singleBlock 0 (w 0) := by
  classical
  have he' := le_antisymm he (first_le w)
  have hsum : ∑ j ∈ (univ.erase (0 : ZMod d)), ‖w j‖^2 = 0 := by
    have := sum_erase_add univ (fun j ↦ ‖w j‖^2) (mem_univ 0)
    change (∑ j, ‖w j‖^2) = _ at he'
    linarith
  funext j
  by_cases hj : j=0
  · simp [hj, singleBlock]
  · have h := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg ‖w j‖)).1 hsum j
      (mem_erase.mpr ⟨hj, mem_univ _⟩)
    simpa [singleBlock, hj] using (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

def isMinimum {X : Type*} (S : Set X) (f : X → ℝ) (x : X) : Prop :=
  x ∈ S ∧ ∀ y ∈ S, f x ≤ f y

/-- Exact equivalence of the full and reduced GMRES cycles, including ties
between different polynomials representing the same residual. -/
theorem cycle (R : E →ₗ[ℝ] E) (u : E) (s : ℕ) (w : Blocks d E) :
    isMinimum (attainable (shift R) (singleBlock 0 u) s) blockEnergy w ↔
    w = singleBlock 0 (w 0) ∧ isMinimum (attainable (R^d) u (s/d)) (fun x ↦ ‖x‖^2) (w 0) := by
  obtain ⟨project,lift⟩ := attainable_reduction (d := d) R u s
  constructor
  · rintro ⟨hw,hmin⟩
    have hp := project w hw
    have hle := hmin _ (lift (w 0) hp)
    rw [singleEnergy] at hle
    refine ⟨equal_first w hle, hp, fun v hv ↦ ?_⟩
    exact (first_le w).trans ((hmin _ (lift v hv)).trans (singleEnergy v).le)
  · rintro ⟨hw,hp,hmin⟩
    refine ⟨hw ▸ lift (w 0) hp, fun v hv ↦ ?_⟩
    calc
      blockEnergy w = ‖w 0‖^2 := (congrArg blockEnergy hw).trans (singleEnergy _)
      _ ≤ ‖v 0‖^2 := hmin _ (project v hv)
      _ ≤ blockEnergy v := first_le v

/-- Every full restart from the first block stays there. The reduced trajectory
has restart length s/d, including the degree-zero (stationary) case. -/
theorem run (R : E →ₗ[ℝ] E) (u : E) (s : ℕ) (r : ℕ → Blocks d E)
    (hinit : r 0 = singleBlock 0 u)
    (hrun : ∀ k, isMinimum (attainable (shift R) (r k) s) blockEnergy (r (k+1))) :
    (∀ k, r k = singleBlock 0 (r k 0)) ∧
    (∀ k, isMinimum (attainable (R^d) (r k 0) (s/d)) (fun x ↦ ‖x‖^2) (r (k+1) 0)) ∧
    (s < d → ∀ k, r k = singleBlock 0 u) := by
  have hs (k : ℕ) : r k = singleBlock 0 (r k 0) := by
    induction k with
    | zero => simp [hinit, singleBlock]
    | succ k ih =>
      have hm : isMinimum (attainable (shift R) (singleBlock 0 (r k 0)) s)
          blockEnergy (r (k+1)) := by rw [← ih]; exact hrun k
      exact ((cycle R (r k 0) s (r (k+1))).1 hm).1
  have hred (k : ℕ) := (cycle R (r k 0) s (r (k+1))).1
    (show isMinimum (attainable (shift R) (singleBlock 0 (r k 0)) s) blockEnergy (r (k+1))
      from by rw [← hs k]; exact hrun k)
  refine ⟨hs, fun k ↦ (hred k).2, fun hsd k ↦ ?_⟩
  induction k with
  | zero => exact hinit
  | succ k ih =>
    have hv := (hred k).2.1
    rw [Nat.div_eq_of_lt hsd] at hv
    have he : r (k+1) 0 = r k 0 := hv
    rw [hs (k+1), he, ih]
    simp [singleBlock]

end
end KrylovAnalysis.Cyclic
