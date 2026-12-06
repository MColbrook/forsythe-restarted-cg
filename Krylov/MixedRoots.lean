module

public import Krylov.MixedSound
public import Krylov.MixedData

import all Init.Data.Array.Basic
import all Init.Data.List.Basic

@[expose] public section

/-! Existence of roots in the certified brackets throughout the parameter square. -/

namespace KrylovAnalysis.Mixed

noncomputable def phaseProduct (t q : ℝ) : ℝ :=
  (t+380/100)*(t+230/100)*(t+185/100)*(t+34/100)*
  (t-67/100)*(t-150/100)*(t-220/100)*(t-q)

private def leading (t : ℝ) : ℝ :=
  (100*t+380*(scale:ℝ))*(100*t+230*(scale:ℝ))*(100*t+185*(scale:ℝ))*
  (100*t+34*(scale:ℝ))*(100*t-67*(scale:ℝ))*(100*t-150*(scale:ℝ))*
  (100*t-220*(scale:ℝ))

private def numer (t q level : ℝ) : ℝ :=
  leading t * (t-q) - level * 100^7 * (scale:ℝ)^8

private lemma cast_numer (t q lv : Int) : ((levelNumerator t q lv : Int):ℝ) = numer t q lv := by
  simp [levelNumerator,numer,leading,List.prod_cons]
  ring

private lemma phase_eq (t q lv : ℝ) :
    numer (t*(scale:ℝ)) (q*(scale:ℝ)) lv =
    (phaseProduct t q-lv) * (100^7*(scale:ℝ)^8) := by
  unfold numer leading phaseProduct
  ring

private theorem affine_neg {s t a b q e : ℝ} (ha : a ≤ q) (hb : q ≤ b)
    (hl : s*(t-a)-e < 0) (hu : s*(t-b)-e < 0) : s*(t-q)-e < 0 := by
  rcases le_total 0 s with hs | hs
  · linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_left ha t) hs,hl]
  · linarith only [mul_le_mul_of_nonpos_left (sub_le_sub_left hb t) hs,hu]

private theorem affine_pos {s t a b q e : ℝ} (ha : a ≤ q) (hb : q ≤ b)
    (hl : 0 < s*(t-a)-e) (hu : 0 < s*(t-b)-e) : 0 < s*(t-q)-e := by
  rcases le_total 0 s with hs | hs
  · linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_left hb t) hs,hu]
  · linarith only [mul_le_mul_of_nonpos_left (sub_le_sub_left ha t) hs,hl]

private theorem interp_neg {t lv : Int} {q : ℝ} {b : Band} (hq : Holds b q)
    (hl : levelNumerator t b.lo lv < 0) (hu : levelNumerator t b.hi lv < 0) :
    numer t (q*(scale:ℝ)) lv < 0 := by
  have l : ((levelNumerator t b.lo lv:Int):ℝ) < 0 := by exact_mod_cast hl
  have u : ((levelNumerator t b.hi lv:Int):ℝ) < 0 := by exact_mod_cast hu
  rw [cast_numer] at l u
  exact affine_neg hq.1 hq.2 l u

private theorem interp_pos {t lv : Int} {q : ℝ} {b : Band} (hq : Holds b q)
    (hl : 0 < levelNumerator t b.lo lv) (hu : 0 < levelNumerator t b.hi lv) :
    0 < numer t (q*(scale:ℝ)) lv := by
  have l : 0 < ((levelNumerator t b.lo lv:Int):ℝ) := by exact_mod_cast hl
  have u : 0 < ((levelNumerator t b.hi lv:Int):ℝ) := by exact_mod_cast hu
  rw [cast_numer] at l u
  exact affine_pos hq.1 hq.2 l u

/-- Index `0,…,7` selects the ordered brackets for `P Q = 1`; index `8,…,15`
selects the ordered brackets for `P Q = -1`. The parameter is universal. -/
theorem root_in_bracket {inp : Array Band} (h : checkBrackets inp = true)
    (j : Fin 16) (q : ℝ) (hq : Holds inp[1]! q) :
    ∃ t : ℝ, Holds inp[j.val+2]! t ∧ phaseProduct t q = (if j.val < 8 then 1 else -1) := by
  have ds : 0 < (scale:ℝ) := by norm_num [scale]
  let b := inp[j.val+2]!
  let lv : Int := if j.val < 8 then 1 else -1
  let g := fun t : ℝ => numer t (q*(scale:ℝ)) lv
  have cont : Continuous g := by dsimp [g,numer,leading]; fun_prop
  have hs := (bothTrue h).2
  have cond := Array.all_eq_true'.mp hs j.val (Array.mem_range.mpr j.isLt)
  change ((decide (b.lo < b.hi) && _) && _) = true at cond
  obtain ⟨hl,hd⟩ := bothTrue cond
  have hlt : b.lo < b.hi := of_decide_eq_true (bothTrue hl).1
  have hle : (b.lo:ℝ) ≤ b.hi := by exact_mod_cast hlt.le
  have image : ∃ u ∈ Set.Icc (b.lo:ℝ) (b.hi:ℝ), g u = 0 := by
    simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hd
    rcases hd with ⟨l,r⟩ | ⟨l,r⟩
    · exact intermediate_value_Icc hle cont.continuousOn
        ⟨(interp_neg hq l.1 l.2).le,(interp_pos hq r.1 r.2).le⟩
    · exact intermediate_value_Icc' hle cont.continuousOn
        ⟨(interp_neg hq r.1 r.2).le,(interp_pos hq l.1 l.2).le⟩
  obtain ⟨u,hu,hgu⟩ := image
  refine ⟨u/(scale:ℝ),?_,?_⟩
  · simpa [Holds,b,div_mul_cancel₀ _ ds.ne'] using hu
  · have he := phase_eq (u/(scale:ℝ)) q lv
    rw [div_mul_cancel₀ _ ds.ne'] at he
    have hz : (phaseProduct (u/(scale:ℝ)) q-(lv:ℝ))*(100^7*(scale:ℝ)^8) = 0 :=
      he.symm.trans hgu
    have hn : 100^7*(scale:ℝ)^8 ≠ 0 := by positivity
    have hp := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hn)
    refine hp.trans ?_
    dsimp [lv]
    split <;> norm_num

theorem whole_roots (q : ℝ) (hq : Holds wholeInputs[1]! q) (j : Fin 16) :
    ∃ t : ℝ, Holds wholeInputs[j.val+2]! t ∧ phaseProduct t q = (if j.val < 8 then 1 else -1) :=
  root_in_bracket (bothTrue rootBrackets).1 j q hq

theorem center_roots (q : ℝ) (hq : Holds centerInputs[1]! q) (j : Fin 16) :
    ∃ t : ℝ, Holds centerInputs[j.val+2]! t ∧ phaseProduct t q = (if j.val < 8 then 1 else -1) :=
  root_in_bracket (bothTrue rootBrackets).2 j q hq

theorem root_interior {inp : Array Band} (h : checkBrackets inp = true)
    (j : Fin 16) (q u : ℝ) (hq : Holds inp[1]! q) (hu : Holds inp[j.val+2]! u)
    (hr : phaseProduct u q = (if j.val < 8 then 1 else -1)) :
    ((inp[j.val+2]!).lo:ℝ) < u*(scale:ℝ) ∧ u*(scale:ℝ) < (inp[j.val+2]!).hi := by
  let b := inp[j.val+2]!
  let lv : Int := if j.val < 8 then 1 else -1
  have hs := (bothTrue h).2
  have cond := Array.all_eq_true'.mp hs j.val (Array.mem_range.mpr j.isLt)
  change ((decide (b.lo < b.hi) && _) && _) = true at cond
  have hd := (bothTrue cond).2
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hd
  have hval : phaseProduct u q = (lv:ℝ) := by
    by_cases hj : j.val < 8 <;> simpa [lv,hj] using hr
  have hz : numer (u*(scale:ℝ)) (q*(scale:ℝ)) lv = 0 := by rw [phase_eq,hval,sub_self,zero_mul]
  rcases hd with ⟨l,r⟩ | ⟨l,r⟩
  · have el := interp_neg hq l.1 l.2
    have er := interp_pos hq r.1 r.2
    exact ⟨lt_of_le_of_ne hu.1 (fun z => el.ne ((congrArg (fun t => numer t (q*(scale:ℝ)) lv) z).trans hz)),
      lt_of_le_of_ne hu.2 (fun z => er.ne' ((congrArg (fun t => numer t (q*(scale:ℝ)) lv) z).symm.trans hz))⟩
  · have el := interp_pos hq l.1 l.2
    have er := interp_neg hq r.1 r.2
    exact ⟨lt_of_le_of_ne hu.1 (fun z => el.ne' ((congrArg (fun t => numer t (q*(scale:ℝ)) lv) z).trans hz)),
      lt_of_le_of_ne hu.2 (fun z => er.ne ((congrArg (fun t => numer t (q*(scale:ℝ)) lv) z).symm.trans hz))⟩

open Polynomial
open scoped BigOperators

def bracketIndex (positive : Bool) (i : Fin 8) : Fin 16 :=
  ⟨if positive then i.val else 8+i.val,by split <;> omega⟩

def boxAt (inp : Array Band) (positive : Bool) (i : Fin 8) : Band :=
  inp[(bracketIndex positive i).val+2]!

def Ordered (inp : Array Band) : Prop :=
  ∀ (positive : Bool) (i j : Fin 8), i < j → (boxAt inp positive i).hi < (boxAt inp positive j).lo

theorem wholeOrdered : Ordered wholeInputs := by unfold Ordered; decide +kernel
theorem centerOrdered : Ordered centerInputs := by unfold Ordered; decide +kernel

noncomputable def phaseRoots (q : ℝ) : Fin 8 → ℝ :=
  ![-380/100,-230/100,-185/100,-34/100,67/100,150/100,220/100,q]

noncomputable def levelPoly (q l : ℝ) : ℝ[X] :=
  (∏ j : Fin 8, (X - C (phaseRoots q j))) - C l

theorem levelPoly_natDegree (q l : ℝ) : (levelPoly q l).natDegree = 8 := by
  unfold levelPoly
  rw [natDegree_sub_C, natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C (phaseRoots q i))]
  simp

theorem levelPoly_eval (q l t : ℝ) : (levelPoly q l).eval t = phaseProduct t q - l := by
  simp [levelPoly,phaseRoots,phaseProduct,Fin.prod_univ_succ]
  ring

/-- Both degree-eight polynomials split into eight distinct real roots.
The multiset equality includes multiplicity, hence every bracket contains
exactly one root and all the roots are simple. -/
theorem simpleOrderedRoots {inp : Array Band} (cert : checkBrackets inp = true)
    (ordered : Ordered inp) (q : ℝ) (hq : Holds inp[1]! q) (positive : Bool) :
    ∃ roots : Fin 8 → ℝ, StrictMono roots ∧ (∀ i, Holds (boxAt inp positive i) (roots i)) ∧
      (levelPoly q (if positive then 1 else -1)).roots = (Finset.univ.image roots).val := by
  classical
  let l : ℝ := if positive then 1 else -1
  have rr (j : Fin 8) : ∃ t, Holds (boxAt inp positive j) t ∧ phaseProduct t q = l := by
    have h := root_in_bracket cert (bracketIndex positive j) q hq
    cases positive <;> simpa [bracketIndex,boxAt,l,j.isLt] using h
  choose roots hbox heval using rr
  have mono : StrictMono roots := by
    intro i j hij
    have gap : ((boxAt inp positive i).hi:ℝ) < (boxAt inp positive j).lo := by exact_mod_cast ordered positive i j hij
    have ds : 0 < (scale:ℝ) := by norm_num [scale]
    exact lt_of_mul_lt_mul_right ((hbox i).2.trans_lt (gap.trans_le (hbox j).1)) ds.le
  refine ⟨roots,mono,hbox,?_⟩
  have deg := levelPoly_natDegree q l
  apply roots_eq_of_natDegree_le_card_of_ne_zero
  · intro x hx
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hx
    rw [levelPoly_eval,heval,sub_self]
  · rw [Finset.card_image_of_injective _ mono.injective]
    simpa using deg.le
  · intro hz
    change levelPoly q l = 0 at hz
    simp [hz] at deg

theorem simpleWholeRoots (q : ℝ) (hq : Holds wholeInputs[1]! q) (positive : Bool) :
    ∃ roots : Fin 8 → ℝ, StrictMono roots ∧ (∀ i, Holds (boxAt wholeInputs positive i) (roots i)) ∧
      (levelPoly q (if positive then 1 else -1)).roots = (Finset.univ.image roots).val :=
  simpleOrderedRoots (bothTrue rootBrackets).1 wholeOrdered q hq positive

#print axioms whole_roots
#print axioms center_roots
#print axioms simpleWholeRoots

end KrylovAnalysis.Mixed
