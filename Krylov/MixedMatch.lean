module

public import Krylov.MixedCertificate
public import Krylov.MixedExpressions

import all Init.Data.Array.Basic
import all Init.Data.List.Basic

@[expose] public section

namespace KrylovAnalysis.Mixed

open KrylovAnalysis.Quartic

def checkFormula (row : Nat → Row) : Expr → Nat → Bool
  | .input a, i => match (row i).op with | .input b => a == b | _ => false
  | .const m d,i => match (row i).op with | .const n k => m == n && d == k | _ => false
  | .neg x,i => match (row i).op with | .neg j => j < i && checkFormula row x j | _ => false
  | .inv x,i => match (row i).op with | .inv j => j < i && checkFormula row x j | _ => false
  | .add x y,i => match (row i).op with
    | .add j k => j < i && k < i &&
        ((checkFormula row x j && checkFormula row y k) || (checkFormula row x k && checkFormula row y j))
    | _ => false
  | .mul x y,i => match (row i).op with
    | .mul j k => j < i && k < i &&
        ((checkFormula row x j && checkFormula row y k) || (checkFormula row x k && checkFormula row y j))
    | _ => false

theorem matches_sound (ins : Nat → ℝ) (e : Expr) (i : Nat) (hm : checkFormula certRow e i = true) :
    e.eval ins = scalarValue ins i := by
  induction e generalizing i with
  | input a =>
    cases hw : (certRow i).op <;> simp [checkFormula,hw] at hm
    subst a
    conv_rhs => rw [scalarValue,evaluateAt,hw]
    rfl
  | const n d =>
    cases hw : (certRow i).op <;> simp [checkFormula,hw] at hm
    obtain ⟨rfl,rfl⟩ := hm
    conv_rhs => rw [scalarValue,evaluateAt,hw]
    rfl
  | neg x ih =>
    cases hw : (certRow i).op <;> simp [checkFormula,hw] at hm
    obtain ⟨h,hh⟩ := hm
    rw [Expr.eval,ih _ hh]
    conv_rhs => rw [scalarValue,evaluateAt,hw]
    simp [value,h,scalarValue]
  | inv x ih =>
    cases hw : (certRow i).op <;> simp [checkFormula,hw] at hm
    obtain ⟨h,hh⟩ := hm
    rw [Expr.eval,ih _ hh]
    conv_rhs => rw [scalarValue,evaluateAt,hw]
    simp [value,h,scalarValue]
  | add x y ix iy =>
    cases hw : (certRow i).op <;> simp [checkFormula,hw] at hm
    obtain ⟨⟨hj,hk⟩,hh⟩ := hm
    rcases hh with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> rw [Expr.eval,ix _ hx,iy _ hy]
      <;> (conv_rhs => rw [scalarValue,evaluateAt,hw]) <;> simp [value,hj,hk,scalarValue,add_comm]
  | mul x y ix iy =>
    cases hw : (certRow i).op <;> simp [checkFormula,hw] at hm
    obtain ⟨⟨hj,hk⟩,hh⟩ := hm
    rcases hh with ⟨hx,hy⟩ | ⟨hx,hy⟩ <;> rw [Expr.eval,ix _ hx,iy _ hy]
      <;> (conv_rhs => rw [scalarValue,evaluateAt,hw]) <;> simp [value,hj,hk,scalarValue,mul_comm]

theorem cminusMatch : checkFormula certRow (c 0) 1086 = true := by decide +kernel
theorem cplusMatch : checkFormula certRow (c 1) 1113 = true := by decide +kernel
theorem tauMatch : checkFormula certRow tau 1865 = true := by decide +kernel
theorem discMatch : checkFormula certRow disc 1965 = true := by decide +kernel

def signedNodes : Fin 14 → Expr := fun i =>
  if i.val < 12 then signedCore (i.val/2) (if i.val%2 == 0 then p else r) else signedExternal (i.val-12)

theorem signsMatch : ∀ i : Fin 14, checkFormula certRow (signedNodes i) negativeNodes[i.val]! = true := by
  decide +kernel

end KrylovAnalysis.Mixed
