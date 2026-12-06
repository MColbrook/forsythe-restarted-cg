module

public import Krylov.MixedContract
public import Krylov.MixedMatch
public import Krylov.MixedRoots
public import Krylov.MixedMeasures

import all Init.Data.Array.Basic
import all Init.Data.List.Basic

@[expose] public section

namespace KrylovAnalysis
open Mixed
open Quartic

theorem signedMinimum : MixedContract.SignedMinimum := by
  intro ι _ _ t μ hinj ht hm hs
  dsimp only
  refine ⟨Signed.weight_pos hs,Signed.sum_weight hs,Signed.recover_mass hs ht hm,?_⟩
  intro P hP hd orth
  have h0 := Signed.orthogonal_ne_zero_at_zero hs ht hinj P hP hd orth
  refine ⟨h0,by simp [h0],?_⟩
  intro q hq h1
  exact (Signed.minimum_residual hs ht hinj P hP hd orth q hq h1).2

lemma parameters_real {av qv : ℝ}
    (ha : |av-MixedContract.aCenter| ≤ MixedContract.radius)
    (hq : |qv-MixedContract.qCenter| ≤ MixedContract.radius) :
    Holds wholeInputs[0]! av ∧ Holds wholeInputs[1]! qv := by
  rw [abs_le] at ha hq
  norm_num [MixedContract.aCenter,MixedContract.qCenter,MixedContract.radius] at ha hq
  norm_num [Holds,wholeInputs,scale]
  constructor <;> constructor <;> linarith

private lemma nodes_for (qv : ℝ) (h : Holds wholeInputs[1]! qv) (pos : Bool) :
    ∃ roots : Fin 8 → ℝ, StrictMono roots ∧ (∀ i, Holds (boxAt wholeInputs pos i) (roots i)) ∧
      ∀ i, Quartic.phaseProduct (roots i) qv = (if pos then 1 else -1) := by
  have rr (i : Fin 8) := whole_roots qv h (bracketIndex pos i)
  choose roots hb he using rr
  refine ⟨roots,?_,hb,?_⟩
  · intro i j hij
    have gap : ((boxAt wholeInputs pos i).hi:ℝ) < (boxAt wholeInputs pos j).lo := by
      exact_mod_cast wholeOrdered pos i j hij
    have ds : 0 < (scale:ℝ) := by norm_num [scale]
    exact lt_of_mul_lt_mul_right ((hb i).2.trans_lt (gap.trans_le (hb j).1)) ds.le
  · intro i
    cases pos <;> simpa [bracketIndex,i.isLt,Quartic.phaseProduct,Mixed.phaseProduct] using he i

lemma in_boxes {av qv : ℝ} {u v : Fin 8 → ℝ}
    (ha : Holds wholeInputs[0]! av) (hq : Holds wholeInputs[1]! qv)
    (hu : ∀ i, Holds (boxAt wholeInputs true i) (u i))
    (hv : ∀ i, Holds (boxAt wholeInputs false i) (v i)) :
    ∀ j < wholeInputs.size, Holds wholeInputs[j]! (source av qv u v j) := by
  intro j hj
  change j < 18 at hj
  by_cases j0 : j=0
  · subst j; simpa [source] using ha
  by_cases j1 : j=1
  · subst j; simpa [source] using hq
  by_cases j10 : j<10
  · let i : Fin 8 := ⟨j-2,by omega⟩
    have h2 : j-2+2=j := by omega
    simpa [source,j0,j1,j10,boxAt,bracketIndex,i,h2] using hu i
  · let i : Fin 8 := ⟨j-10,by omega⟩
    have h2 : 8+(j-10)+2=j := by omega
    simpa [source,j0,j1,j10,hj,boxAt,bracketIndex,i,h2] using hv i

theorem quarticValues (ins : Nat → ℝ) (hi : ∀ i < wholeInputs.size, Holds wholeInputs[i]! (ins i)) :
    107/100000 < (c 0).eval ins ∧ (c 0).eval ins < 108/100000 ∧
    -124/100 < (c 1).eval ins ∧ (c 1).eval ins < -123/100 ∧
    -1381/100 < tau.eval ins ∧ tau.eval ins < -1380/100 ∧
    -2762/100 < disc.eval ins ∧ disc.eval ins < -2760/100 ∧
    (∀ i : Fin 6, (signedCore i.val p).eval ins < 0 ∧ (signedCore i.val r).eval ins < 0) ∧
    (∀ i : Fin 2, (signedExternal i.val).eval ins < 0) := by
  have cm := realRange ins hi 1086 (by decide) 107 27 100000 25000 (by decide +kernel)
  have cp := realRange ins hi 1113 (by decide) (-31) (-123) 25 100 (by decide +kernel)
  have ta := realRange ins hi 1865 (by decide) (-1381) (-69) 100 5 (by decide +kernel)
  have di := realRange ins hi 1965 (by decide) (-1381) (-138) 50 5 (by decide +kernel)
  rw [← matches_sound ins _ _ cminusMatch] at cm
  rw [← matches_sound ins _ _ cplusMatch] at cp
  rw [← matches_sound ins _ _ tauMatch] at ta
  rw [← matches_sound ins _ _ discMatch] at di
  have validIndices : ∀ i : Fin 14, negativeNodes[i.val]! < rowsCount ∧ negativeNodes[i.val]! ∈ negativeNodes := by
    decide +kernel
  have signs (i : Fin 14) : (signedNodes i).eval ins < 0 := by
    rw [matches_sound ins _ _ (signsMatch i)]
    exact realNegative ins hi _ (validIndices i).1 (validIndices i).2
  refine ⟨cm.1,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · convert cm.2 using 1; norm_num
  · convert cp.1 using 1; norm_num
  · convert cp.2 using 1; norm_num
  · convert ta.1 using 1; norm_num
  · convert ta.2 using 1; norm_num
  · convert di.1 using 1; norm_num
  · convert di.2 using 1; norm_num
  · intro i
    fin_cases i <;> constructor <;> first
      | exact signs 0 | exact signs 1 | exact signs 2 | exact signs 3
      | exact signs 4 | exact signs 5 | exact signs 6 | exact signs 7
      | exact signs 8 | exact signs 9 | exact signs 10 | exact signs 11
  · intro i
    fin_cases i <;> first | exact signs 12 | exact signs 13

theorem quarticArithmetic : MixedContract.QuarticArithmetic := by
  intro av qv ha hq
  obtain ⟨ha',hq'⟩ := parameters_real ha hq
  obtain ⟨u,um,ub,ue⟩ := nodes_for qv hq' true
  obtain ⟨v,vm,vb,ve⟩ := nodes_for qv hq' false
  exact ⟨u,v,um,vm,ue,ve,quarticValues _ (in_boxes ha' hq' ub vb)⟩

#print axioms signedMinimum
#print axioms quarticArithmetic

end KrylovAnalysis
