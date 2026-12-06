module

public import Krylov.MixedParameterMap
public import Krylov.MixedContraction
public import Krylov.MixedZeroContract
import all Init.Data.Array.Basic

@[expose] public section

namespace KrylovAnalysis.Mixed
open Quartic
open MixedContract

noncomputable def newton (z : ℝ × ℝ) : ℝ × ℝ := (gcoord 0 z.1 z.2,gcoord 1 z.1 z.2)

private theorem componentEstimate (i j : Fin 2) (av qv : ℝ) (ha : aOK av) (hq : qOK qv) :
    |(rowDefect i.val j.val).eval (coords av qv)| ≤ (1:ℝ)/10^4 := by
  have est := rowDefect_bound _ (contained ha hq) i
  fin_cases j
  · exact (le_add_of_nonneg_right (abs_nonneg _)).trans est.le
  · exact (le_add_of_nonneg_left (abs_nonneg _)).trans est.le

private theorem centerDistance : dist (newton (aCenter,qCenter)) (aCenter,qCenter) ≤ (1:ℝ)/10^26 := by
  have p := centerDrift_bound _ center_contained 0
  have q := centerDrift_bound _ center_contained 1
  simp only [newton,Prod.dist_eq,Real.dist_eq,gcoord,Fin.val_zero,Fin.val_one,ite_true,one_ne_zero,ite_false]
  apply max_le
  · simpa only [sub_sub_cancel_left,abs_neg,Fin.val_zero] using p.le
  · simpa only [sub_sub_cancel_left,abs_neg,Fin.val_one] using q.le

private theorem fixed_iff (z : ℝ × ℝ) : newton z = z ↔
    force.eval (coords z.1 z.2) = 0 ∧ hopf.eval (coords z.1 z.2) = 0 := by
  have p (i : Nat) : (centerDrift i).eval (coords z.1 z.2) =
      (pre i 0).eval (coords z.1 z.2)*force.eval (coords z.1 z.2) +
      (pre i 1).eval (coords z.1 z.2)*hopf.eval (coords z.1 z.2) := by
    change ((0:ℤ):ℝ) / ((1:ℕ):ℝ) + _ + _ = _
    simp
    rfl
  rw [Prod.ext_iff]
  simp only [newton,gcoord,Fin.val_zero,Fin.val_one,ite_true,one_ne_zero,ite_false]
  rw [p 0,p 1]
  norm_num [pre,Expr.eval]
  constructor
  · rintro ⟨h,j⟩
    constructor <;> linarith
  · rintro ⟨h,j⟩
    simp [h,j]

/-- The pair of scalar equations has a unique common zero on the full
closed parameter square, for the ordered branches certified above. -/
theorem uniqueZero : ∃! z : ℝ × ℝ, (aOK z.1 ∧ qOK z.2) ∧
    force.eval (coords z.1 z.2) = 0 ∧ hopf.eval (coords z.1 z.2) = 0 := by
  have fixed := square_fixed_point newton aCenter qCenter radius ((1:ℝ)/10^4) (1/10^26)
    (by norm_num [radius]) (by norm_num) (by norm_num) (by norm_num [radius]) centerDistance
    (fun x y ha hq => ⟨⟨_,component_a 0 x y ha hq,componentEstimate 0 0 x y ha hq⟩,
                        ⟨_,component_a 1 x y ha hq,componentEstimate 1 0 x y ha hq⟩⟩)
    (fun x y ha hq => ⟨⟨_,component_q 0 x y ha hq,componentEstimate 0 1 x y ha hq⟩,
                        ⟨_,component_q 1 x y ha hq,componentEstimate 1 1 x y ha hq⟩⟩)
  simpa only [Prod.dist_eq,Real.dist_eq,max_le_iff,fixed_iff,aOK,qOK] using fixed

private lemma increasingRoots (q : ℝ) (hq : qOK q) (pos : Bool) :
    StrictMono (fun i => branch pos i q) := by
  intro i j hij
  have wide := inside_holds (qInterior hq)
  have gap : ((boxAt wholeInputs pos i).hi:ℝ)<(boxAt wholeInputs pos j).lo := by
    exact_mod_cast wholeOrdered pos i j hij
  have sec := (branch_spec q wide pos i).1.2.trans_lt (gap.trans_le (branch_spec q wide pos j).1.1)
  exact lt_of_mul_lt_mul_right sec (by norm_num [scale])

theorem commonZero : MixedContract.CommonZero := by
  obtain ⟨z,⟨⟨ha,hq⟩,f,h⟩,_⟩ := uniqueZero
  have wide := inside_holds (qInterior hq)
  let u := fun i => branch true i z.2
  let v := fun i => branch false i z.2
  have ins := contained ha hq
  have m := realRange _ ins 1086 (by decide) 107 27 100000 25000 (by decide +kernel)
  have p := realRange _ ins 1113 (by decide) (-31) (-123) 25 100 (by decide +kernel)
  have d := realRange _ ins 1965 (by decide) (-1381) (-138) 50 5 (by decide +kernel)
  rw [← matches_sound _ _ _ cminusMatch] at m
  rw [← matches_sound _ _ _ cplusMatch] at p
  rw [← matches_sound _ _ _ discMatch] at d
  refine ⟨z,ha,hq,u,v,increasingRoots _ hq true,increasingRoots _ hq false,?_,?_,f,h,m.1,?_,?_,?_,?_,?_⟩
  · intro i; exact (branch_spec _ wide true i).2
  · intro i; exact (branch_spec _ wide false i).2
  · convert m.2 using 1 <;> first | rfl | norm_num
  · convert p.1 using 1 <;> first | rfl | norm_num
  · convert p.2 using 1 <;> first | rfl | norm_num
  · convert d.1 using 1 <;> first | rfl | norm_num
  · convert d.2 using 1 <;> first | rfl | norm_num

#print axioms uniqueZero
#print axioms commonZero

end KrylovAnalysis.Mixed
