module

public import Krylov.MixedZero
import all Init.Data.Array.Basic

@[expose] public section

namespace KrylovAnalysis.Mixed
open Quartic
open Complex

/-- The characteristic equation of the force Jacobian has spectral variable λ(λ−1). -/
noncomputable def forceMatrix (ins : Nat → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => (jac i.val j.val).eval ins

noncomputable def characteristic (ins : Nat → ℝ) (z : ℂ) : ℂ :=
  ((z*(z-1)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (forceMatrix ins).map Complex.ofReal).det

@[simp] private lemma val_add (ins : Nat → ℝ) (x y : Expr) : (x+y).eval ins=x.eval ins+y.eval ins := rfl
@[simp] private lemma val_sub (ins : Nat → ℝ) (x y : Expr) : (x-y).eval ins=x.eval ins-y.eval ins := rfl
@[simp] private lemma val_mul (ins : Nat → ℝ) (x y : Expr) : (x*y).eval ins=x.eval ins*y.eval ins := rfl
@[simp] private lemma val_div (ins : Nat → ℝ) (x y : Expr) : (x/y).eval ins=x.eval ins/y.eval ins := rfl
@[simp] private lemma val_input (ins : Nat → ℝ) (j : Nat) : (Expr.input j).eval ins = ins j := rfl
@[simp] private lemma e0 (ins : Nat → ℝ) : (0:Expr).eval ins = 0 := by change ((0:ℤ):ℝ)/((1:ℕ):ℝ)=0; norm_num
@[simp] private lemma e1 (ins : Nat → ℝ) : (1:Expr).eval ins = 1 := by change ((1:ℤ):ℝ)/((1:ℕ):ℝ)=1; norm_num
@[simp] private lemma e2 (ins : Nat → ℝ) : (2:Expr).eval ins = 2 := by change ((2:ℤ):ℝ)/((1:ℕ):ℝ)=2; norm_num
@[simp] private lemma e4 (ins : Nat → ℝ) : (4:Expr).eval ins = 4 := by change ((4:ℤ):ℝ)/((1:ℕ):ℝ)=4; norm_num

theorem eval_hopf (v : Nat → ℝ) : hopf.eval v = tau.eval v/2-disc.eval v/4 := by
  simp only [hopf,val_sub,val_div,e2,e4]

theorem eval_disc (v : Nat → ℝ) : disc.eval v = (tau.eval v)^2-4*k.eval v := by
  simp [disc,pow_two]

lemma det_nonzero (ins : Nat → ℝ) (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j)) :
    det.eval ins ≠ 0 := by
  have hm : checkFormula certRow det 1052 = true := by decide +kernel
  rw [matches_sound _ _ _ hm]
  have hs : (certRow 1052).whole.hi < 0 ∨ 0 < (certRow 1052).whole.lo := by decide +kernel
  intro hz
  have en := wholeEncloses _ hi 1052 (by decide)
  rw [Holds,hz,zero_mul] at en
  rcases hs with hn | hp
  · exact (lt_irrefl (0:ℝ)) (en.2.trans_lt (by exact_mod_cast hn))
  · exact (lt_irrefl (0:ℝ)) ((by exact_mod_cast hp : 0 < ((certRow 1052).whole.lo:ℝ)).trans_le en.1)

theorem cramerEquations (ins : Nat → ℝ) (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j))
    (i : Fin 2) : (m i.val 0).eval ins * (c 0).eval ins + (m i.val 1).eval ins * (c 1).eval ins =
      (h i.val).eval ins - a.eval ins := by
  have hn := det_nonzero ins hi
  fin_cases i <;> simp only [c,beq_self_eq_true,ite_true,
    show ((1:ℕ)==0) = false from rfl, Bool.false_eq_true,ite_false,val_div,val_mul,val_sub] <;>
    field_simp [hn] <;> simp [det] <;> ring

lemma nodeSeparation (ins : Nat → ℝ) (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j))
    (i : Fin 2) : (h i.val).eval ins - a.eval ins ≠ 0 := by
  have h0 := hi 0 (by decide)
  have h12 := hi 12 (by decide)
  have h15 := hi 15 (by decide)
  fin_cases i <;> change _ - ins 0 ≠ 0
  · change ins 12 - ins 0 ≠ 0
    intro hz
    have e := sub_eq_zero.mp hz
    rw [e] at h12
    have ht : wholeInputs[12]!.hi < wholeInputs[0]!.lo := by decide +kernel
    exact (not_lt_of_ge (h0.1.trans h12.2)) (by exact_mod_cast ht)
  · change ins 15 - ins 0 ≠ 0
    intro hz
    have e := sub_eq_zero.mp hz
    rw [e] at h15
    have ht : wholeInputs[15]!.hi < wholeInputs[0]!.lo := by decide +kernel
    exact (not_lt_of_ge (h0.1.trans h15.2)) (by exact_mod_cast ht)

theorem rowBalance (ins : Nat → ℝ) (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j))
    (hf : force.eval ins = 0) : let J := forceMatrix ins
    J 0 1 + J 0 2 = 0 ∧ J 1 1 + J 1 2 = 2 ∧ J 2 1 + J 2 2 = 2 := by
  have zero : (x 0).eval ins*(c 0).eval ins + (x 1).eval ins*(c 1).eval ins=0 := by simpa [force] using hf
  have rows (i : Fin 2) :
      2*((m i.val 0).eval ins-(x 0).eval ins)*(c 0).eval ins / ((h i.val).eval ins-a.eval ins) +
      2*((m i.val 1).eval ins-(x 1).eval ins)*(c 1).eval ins / ((h i.val).eval ins-a.eval ins) = 2 := by
    rw [← add_div,div_eq_iff (nodeSeparation ins hi i)]
    linarith only [cramerEquations ins hi i,zero]
  refine ⟨?_,?_,?_⟩
  · change ((2*x 0*c 0).eval ins) + ((2*x 1*c 1).eval ins) = 0
    simp only [val_mul,e2]
    linarith
  · simpa only [forceMatrix,Fin.val_one,Fin.val_two,Fin.val_zero,jac,val_div,val_sub,val_mul,e2] using rows 0
  · simpa only [forceMatrix,Fin.val_one,Fin.val_two,Fin.val_zero,jac,val_div,val_sub,val_mul,e2] using rows 1

theorem characteristic_factor (ins : Nat → ℝ) (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j))
    (hf : force.eval ins = 0) (z : ℂ) :
    let θ := z*(z-1)
    characteristic ins z = (θ-2)*(θ^2-(tau.eval ins:ℂ)*θ+(k.eval ins:ℂ)) := by
  obtain ⟨r0,r1,r2⟩ := rowBalance ins hi hf
  let J := forceMatrix ins
  have a : (J 0 2:ℂ) = -(J 0 1:ℂ) := by exact_mod_cast (show J 0 2 = -J 0 1 by linarith)
  have b : (J 1 2:ℂ) = 2-(J 1 1:ℂ) := by exact_mod_cast (show J 1 2 = 2-J 1 1 by linarith)
  have c : (J 2 2:ℂ) = 2-(J 2 1:ℂ) := by exact_mod_cast (show J 2 2 = 2-J 2 1 by linarith)
  have tr : tau.eval ins = J 0 0 + J 1 1 + J 2 2 - 2 := by simp [tau,J,forceMatrix]
  have ke : k.eval ins =
      (J 0 0*J 1 1-J 0 1*J 1 0)+(J 0 0*J 2 2-J 0 2*J 2 0)+(J 1 1*J 2 2-J 1 2*J 2 1)-2*tau.eval ins := by
    simp [k,minor,J,forceMatrix]
  change ((z*(z-1)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - J.map Complex.ofReal).det = _
  rw [Matrix.det_fin_three,ke,tr]
  norm_num only [Matrix.sub_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,Matrix.one_apply,
    zero_mul,mul_zero,sub_zero,zero_sub,mul_one,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_ofNat,ite_true,ite_false]
  simp only [show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide,
    show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide,
    show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide, ite_false,mul_zero,zero_sub]
  rw [a,b,c]
  ring

/-- At a crossing the six linear factors are explicit. The positive
frequency is half the square root of the negative discriminant. -/
theorem characteristic_at_crossing (ins : Nat → ℝ)
    (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j))
    (hf : force.eval ins = 0) (hh : hopf.eval ins = 0) (hd : disc.eval ins < 0) :
    ∃ ω : ℝ, 0 < ω ∧ ω = Real.sqrt (-disc.eval ins)/2 ∧ ∀ z : ℂ,
      characteristic ins z = (z+1)*(z-2)*(z-ω*I)*(z+ω*I)*(z-(1+ω*I))*(z-(1-ω*I)) := by
  let ω := Real.sqrt (-disc.eval ins)/2
  have positive : 0 < ω := div_pos (Real.sqrt_pos.mpr (neg_pos.mpr hd)) (by norm_num)
  have sq : ω^2 = -disc.eval ins/4 := by
    dsimp [ω]
    rw [div_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have cross : tau.eval ins/2-disc.eval ins/4=0 := by simpa only [hopf,val_sub,val_div,e2,e4] using hh
  have dval : disc.eval ins=(tau.eval ins)^2-4*k.eval ins := by simp [disc,pow_two]
  have traceval : tau.eval ins = -2*ω^2 := by linarith
  have kval : k.eval ins = ω^4+ω^2 := by
    rw [traceval] at dval
    nlinarith [sq]
  refine ⟨ω,positive,rfl,?_⟩
  intro z
  rw [characteristic_factor ins hi hf z,traceval,kval]
  push_cast
  ring_nf
  simp only [I_sq,I_pow_four]
  ring

#print axioms characteristic_at_crossing

/-- A complex eigenvector for a nonreal force eigenvalue has nonzero
displacement in the a coordinate. -/
theorem eigenvector_first_ne_zero (ins : Nat → ℝ)
    (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j))
    (hf : force.eval ins = 0) (θ : ℂ) (hn : θ.im ≠ 0)
    (v : Fin 3 → ℂ) (nonzero : v ≠ 0)
    (he : ((forceMatrix ins).map Complex.ofReal).mulVec v = θ • v) : v 0 ≠ 0 := by
  intro zero
  let J := forceMatrix ins
  obtain ⟨_,r1,r2⟩ := rowBalance ins hi hf
  have b : (J 1 2:ℂ) = 2-(J 1 1:ℂ) := by exact_mod_cast (show J 1 2 = 2-J 1 1 by linarith)
  have c : (J 2 2:ℂ) = 2-(J 2 1:ℂ) := by exact_mod_cast (show J 2 2 = 2-J 2 1 by linarith)
  have eqs (i : Fin 3) : (J i 1:ℂ)*v 1+(J i 2:ℂ)*v 2=θ*v i := by
    have e := congrFun he i
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_three,zero,J,Matrix.map_apply] using e
  have e1 := eqs 1
  have e2 := eqs 2
  rw [b] at e1
  rw [c] at e2
  have p : (θ-↑(J 1 1-J 2 1))*(v 1-v 2)=0 := by
    push_cast
    linear_combination e2-e1
  have θr (t : ℝ) : θ ≠ (t:ℂ) := by
    intro e
    exact hn (by rw [e]; rfl)
  have h12 := sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr (θr _)))
  rw [h12] at e1
  have two : (θ-↑(2:ℝ))*v 2=0 := by push_cast; linear_combination -e1
  have h2 := (mul_eq_zero.mp two).resolve_left (sub_ne_zero.mpr (θr _))
  apply nonzero
  funext i
  fin_cases i
  · exact zero
  · exact h12.trans h2
  · exact h2

#print axioms eigenvector_first_ne_zero

end KrylovAnalysis.Mixed
