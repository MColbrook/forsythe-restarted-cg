module

public import Krylov.MixedData
public import Krylov.MixedSound

@[expose] public section

/-! Application of exact interval arithmetic to the signed quartic circuit. -/

namespace KrylovAnalysis.Mixed

theorem eachRowValid (i : Nat) (hi : i < rowsCount) :
    checkRow wholeInputs centerInputs certRow i (certRow i) = true := by
  have bound : i < 2174 := hi
  let idx : Fin 68 := ⟨i/32,by omega⟩
  have hb := allSteps idx
  have sz := blockSizes idx
  have lt : i%32 < blocks[idx.val]!.size := by
    rw [sz]
    change i%32 < min 32 (2174-i/32*32)
    omega
  have hh := Array.all_eq_true'.mp hb (i%32) (Array.mem_range.mpr lt)
  have he : idx.val*32+i%32=i := by dsimp [idx]; omega
  change checkRow wholeInputs centerInputs certRow (idx.val*32+i%32) (certRow i) = true at hh
  simpa only [he] using hh

noncomputable def scalarValue (ins : Nat → ℝ) : Nat → ℝ :=
  evaluateAt (fun i => (certRow i).op) ins

theorem wholeEncloses (ins : Nat → ℝ) (h : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j))
    (i : Nat) (hi : i < rowsCount) : Holds (certRow i).whole (scalarValue ins i) :=
  circuit_sound _ _ _ rowsCount (fun j hj => (bothTrue (eachRowValid j hj)).1) ins h i hi

theorem centerEncloses (ins : Nat → ℝ) (h : ∀ j < centerInputs.size, Holds centerInputs[j]! (ins j))
    (i : Nat) (hi : i < rowsCount) : Holds (certRow i).center (scalarValue ins i) :=
  circuit_sound _ _ _ rowsCount (fun j hj => (bothTrue (eachRowValid j hj)).2) ins h i hi

private lemma resultRanges :
    ∀ r ∈ ranges, let (i,l,ld,h,hd) := r
      0 < ld ∧ 0 < hd ∧ l*scale < (certRow i).whole.lo * ld ∧ (certRow i).whole.hi * hd < h*scale := by
  have h := reportedBounds
  unfold checkResults at h
  have hr := (bothTrue (bothTrue (bothTrue
    (bothTrue h).1).1).1).1
  intro r hm
  obtain ⟨i,l,ld,h,hd⟩ := r
  simpa only [Bool.and_eq_true,decide_eq_true_eq, and_assoc] using Array.all_eq_true'.mp hr _ hm

/-- The stated strict ranges hold for exact real circuit evaluations at
every allowed choice of the two parameters and bracketed nodes. -/
theorem realRange (ins : Nat → ℝ) (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j))
    (i : Nat) (hn : i < rowsCount) (l h : Int) (ld hd : Nat) (mem : (i,l,ld,h,hd) ∈ ranges) :
    (l:ℝ)/ld < scalarValue ins i ∧ scalarValue ins i < (h:ℝ)/hd := by
  obtain ⟨dl,dh,hl,hu⟩ := resultRanges _ mem
  obtain ⟨hlo,hhi⟩ := wholeEncloses ins hi i hn
  have sd : 0 < (scale:ℝ) := by norm_num [scale]
  have dl' : 0 < (ld:ℝ) := by exact_mod_cast dl
  have dh' : 0 < (hd:ℝ) := by exact_mod_cast dh
  constructor
  · apply (div_lt_iff₀ dl').2
    apply lt_of_mul_lt_mul_right _ sd.le
    have q : (l:ℝ)*scale < ((certRow i).whole.lo:ℝ)*ld := by exact_mod_cast hl
    simpa only [mul_comm,mul_left_comm,mul_assoc] using q.trans_le (mul_le_mul_of_nonneg_right hlo dl'.le)
  · apply (lt_div_iff₀ dh').2
    apply lt_of_mul_lt_mul_right _ sd.le
    have q : ((certRow i).whole.hi:ℝ)*hd < (h:ℝ)*scale := by exact_mod_cast hu
    simpa only [mul_comm,mul_left_comm,mul_assoc] using (mul_le_mul_of_nonneg_right hhi dh'.le).trans_lt q

theorem realNegative (ins : Nat → ℝ) (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j))
    (i : Nat) (hn : i < rowsCount) (mem : i ∈ negativeNodes) : scalarValue ins i < 0 := by
  have h := reportedBounds
  unfold checkResults at h
  have hr := (bothTrue (bothTrue (bothTrue h).1).1).2
  have hneg : (certRow i).whole.hi < 0 := of_decide_eq_true (Array.all_eq_true'.mp hr i mem)
  have hu := (wholeEncloses ins hi i hn).2
  have hs : 0 < (scale:ℝ) := by norm_num [scale]
  exact neg_of_mul_neg_left (hu.trans_lt (by exact_mod_cast hneg)) hs.le

#print axioms realRange
#print axioms realNegative

end KrylovAnalysis.Mixed
