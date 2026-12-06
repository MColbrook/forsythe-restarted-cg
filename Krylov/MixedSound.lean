module

public import Krylov.MixedArithmetic
public import Mathlib

@[expose] public section

/-! Real semantics of the signed quartic's dyadic arithmetic evidence. -/

namespace KrylovAnalysis.Mixed

theorem bothTrue {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  simpa only [Bool.and_eq_true] using h

def Holds (b : Band) (x : ℝ) : Prop :=
  (b.lo : ℝ) ≤ x * (scale : ℝ) ∧ x * (scale : ℝ) ≤ (b.hi : ℝ)

noncomputable def value (input previous : Nat → ℝ) : Op → ℝ
  | .input i => input i
  | .const n d => n / (d : ℝ)
  | .neg i => - previous i
  | .add i j => previous i + previous j
  | .mul i j => previous i * previous j
  | .inv i => (previous i)⁻¹

private theorem positive_scale : 0 < (scale : ℝ) := by norm_num [scale]

private lemma line_upper {l u x c M : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (h₁ : l*c ≤ M) (h₂ : u*c ≤ M) : x*c ≤ M := by
  rcases le_total 0 c with hc | hc
  · exact (mul_le_mul_of_nonneg_right hu hc).trans h₂
  · exact (mul_le_mul_of_nonpos_right hl hc).trans h₁

private lemma line_lower {l u x c M : ℝ} (hl : l ≤ x) (hu : x ≤ u)
    (h₁ : M ≤ l*c) (h₂ : M ≤ u*c) : M ≤ x*c := by
  rcases le_total 0 c with hc | hc
  · exact h₁.trans (mul_le_mul_of_nonneg_right hl hc)
  · exact h₂.trans (mul_le_mul_of_nonpos_right hu hc)

private lemma rect_lower {l u x L U y m : ℝ} (hx : l ≤ x ∧ x ≤ u) (hy : L ≤ y ∧ y ≤ U)
    (a : m ≤ l*L) (b : m ≤ l*U) (c : m ≤ u*L) (d : m ≤ u*U) : m ≤ x*y := by
  apply line_lower hx.1 hx.2
  · rw [mul_comm]
    exact line_lower hy.1 hy.2 (by simpa [mul_comm] using a) (by simpa [mul_comm] using b)
  · rw [mul_comm]
    exact line_lower hy.1 hy.2 (by simpa [mul_comm] using c) (by simpa [mul_comm] using d)

private lemma rect_upper {l u x L U y m : ℝ} (hx : l ≤ x ∧ x ≤ u) (hy : L ≤ y ∧ y ≤ U)
    (a : l*L ≤ m) (b : l*U ≤ m) (c : u*L ≤ m) (d : u*U ≤ m) : x*y ≤ m := by
  apply line_upper hx.1 hx.2
  · rw [mul_comm]
    exact line_upper hy.1 hy.2 (by simpa [mul_comm] using a) (by simpa [mul_comm] using b)
  · rw [mul_comm]
    exact line_upper hy.1 hy.2 (by simpa [mul_comm] using c) (by simpa [mul_comm] using d)

/-- Soundness of one instruction, including its strict domain check for the reciprocal. -/
theorem valid_sound {inputs : Array Band} {src : Nat → Band} {k : Nat} {op : Op} {b : Band}
    {ins prev : Nat → ℝ}
    (hi : ∀ i < inputs.size, Holds inputs[i]! (ins i))
    (hp : ∀ i < k, Holds (src i) (prev i))
    (h : valid inputs src k op b = true) : Holds b (value ins prev op) := by
  have ds := positive_scale
  cases op with
  | input i =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_,⟨⟨hk,hl⟩,hu⟩⟩ := h
    exact ⟨le_trans (by exact_mod_cast hl) (hi i hk).1, le_trans (hi i hk).2 (by exact_mod_cast hu)⟩
  | const n d =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_,⟨⟨hd,hl⟩,hu⟩⟩ := h
    have hdl : 0 < (d:ℝ) := by exact_mod_cast hd
    have l : (b.lo:ℝ)*d ≤ (n:ℝ)*scale := by exact_mod_cast hl
    have u : (n:ℝ)*scale ≤ (b.hi:ℝ)*d := by exact_mod_cast hu
    change (b.lo:ℝ) ≤ n/(d:ℝ)*scale ∧ n/(d:ℝ)*scale ≤ (b.hi:ℝ)
    rw [div_mul_eq_mul_div]
    exact ⟨(le_div_iff₀ hdl).2 l,(div_le_iff₀ hdl).2 u⟩
  | neg i =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_,⟨⟨hk,hl⟩,hu⟩⟩ := h
    obtain ⟨hl',hu'⟩ := hp i hk
    have l : (b.lo:ℝ) ≤ -((src i).hi:ℝ) := by exact_mod_cast hl
    have u : -((src i).lo:ℝ) ≤ (b.hi:ℝ) := by exact_mod_cast hu
    exact ⟨by simpa [value,neg_mul] using l.trans (neg_le_neg hu'),
      by simpa [value,neg_mul] using (neg_le_neg hl').trans u⟩
  | add i j =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_,⟨⟨⟨ki,kj⟩,hl⟩,hu⟩⟩ := h
    have l : (b.lo:ℝ) ≤ ((src i).lo:ℝ) + (src j).lo := by exact_mod_cast hl
    have u : ((src i).hi:ℝ) + (src j).hi ≤ (b.hi:ℝ) := by exact_mod_cast hu
    exact ⟨by simpa [value,add_mul] using l.trans (add_le_add (hp i ki).1 (hp j kj).1),
      by simpa [value,add_mul] using (add_le_add (hp i ki).2 (hp j kj).2).trans u⟩
  | mul i j =>
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨_,⟨⟨⟨⟨⟨ki,kj⟩,hLL⟩,hLU⟩,hUL⟩,hUU⟩⟩ := h
    have l := rect_lower (hp i ki) (hp j kj) (m := (b.lo:ℝ)*scale)
      (by exact_mod_cast hLL.1) (by exact_mod_cast hLU.1) (by exact_mod_cast hUL.1) (by exact_mod_cast hUU.1)
    have u := rect_upper (hp i ki) (hp j kj) (m := (b.hi:ℝ)*scale)
      (by exact_mod_cast hLL.2) (by exact_mod_cast hLU.2) (by exact_mod_cast hUL.2) (by exact_mod_cast hUU.2)
    constructor
    · apply le_of_mul_le_mul_right _ ds
      simpa only [value,mul_assoc,mul_left_comm,mul_comm] using l
    · apply le_of_mul_le_mul_right _ ds
      simpa only [value,mul_assoc,mul_left_comm,mul_comm] using u
  | inv i =>
    simp only [valid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨_,ki,hh⟩ := h
    obtain ⟨li,ui⟩ := hp i ki
    change (b.lo:ℝ) ≤ (prev i)⁻¹ * scale ∧ (prev i)⁻¹ * scale ≤ (b.hi:ℝ)
    rw [inv_mul_eq_div]
    rcases hh with hpos | hneg
    · obtain ⟨⟨⟨⟨pi,bl⟩,bu⟩,l⟩,u⟩ := hpos
      have xi : 0 < prev i := pos_of_mul_pos_left ((by exact_mod_cast pi : 0 < ((src i).lo:ℝ)).trans_le li) ds.le
      have low : (b.lo:ℝ)*((src i).hi:ℝ) ≤ (scale:ℝ)*scale := by exact_mod_cast l
      have upp : (scale:ℝ)*scale ≤ (b.hi:ℝ)*((src i).lo:ℝ) := by exact_mod_cast u
      constructor
      · apply (le_div_iff₀ xi).2
        apply le_of_mul_le_mul_right _ ds
        simpa only [mul_assoc] using
          (mul_le_mul_of_nonneg_left ui (by exact_mod_cast bl : 0 ≤ (b.lo:ℝ))).trans low
      · apply (div_le_iff₀ xi).2
        apply le_of_mul_le_mul_right _ ds
        simpa only [mul_assoc] using
          upp.trans (mul_le_mul_of_nonneg_left li (by exact_mod_cast bu : 0 ≤ (b.hi:ℝ)))
    · obtain ⟨⟨⟨⟨pi,bl⟩,bu⟩,l⟩,u⟩ := hneg
      have xi : prev i < 0 := neg_of_mul_neg_left (ui.trans_lt (by exact_mod_cast pi : ((src i).hi:ℝ) < 0)) ds.le
      have low : (scale:ℝ)*scale ≤ (b.lo:ℝ)*((src i).hi:ℝ) := by exact_mod_cast l
      have upp : (b.hi:ℝ)*((src i).lo:ℝ) ≤ (scale:ℝ)*scale := by exact_mod_cast u
      constructor
      · apply (le_div_iff_of_neg xi).2
        apply le_of_mul_le_mul_right _ ds
        simpa only [mul_assoc] using
          low.trans (mul_le_mul_of_nonpos_left ui (by exact_mod_cast bl : (b.lo:ℝ) ≤ 0))
      · apply (div_le_iff_of_neg xi).2
        apply le_of_mul_le_mul_right _ ds
        simpa only [mul_assoc] using
          (mul_le_mul_of_nonpos_left li (by exact_mod_cast bu : (b.hi:ℝ) ≤ 0)).trans upp

noncomputable def evaluateAt (ops : Nat → Op) (inputs : Nat → ℝ) (i : Nat) : ℝ :=
  value inputs (fun j => if _h : j < i then evaluateAt ops inputs j else 0) (ops i)
termination_by i

/-- Every gate of a valid circuit encloses its exact real value for every
choice of inputs in the stated intervals. -/
theorem circuit_sound (ops : Nat → Op) (bands : Nat → Band) (inputs : Array Band)
    (n : Nat) (hvalid : ∀ i < n, valid inputs bands i (ops i) (bands i) = true)
    (ins : Nat → ℝ) (hins : ∀ j < inputs.size, Holds inputs[j]! (ins j)) :
    ∀ i < n, Holds (bands i) (evaluateAt ops ins i) := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    rw [evaluateAt]
    apply valid_sound hins _ (hvalid i hi)
    intro j hj
    simpa only [dite_eq_left hj] using ih j hj (hj.trans hi)

#print axioms valid_sound
#print axioms circuit_sound

end KrylovAnalysis.Mixed
