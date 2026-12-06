module

public import Krylov.MixedExpressions

@[expose] public section

namespace KrylovAnalysis.Quartic

/-- Tangent of an arithmetic expression given the tangents of its inputs. -/
def Expr.tangent (slopes : Nat → Expr) : Expr → Expr
  | .input i => slopes i
  | .const _ _ => 0
  | .neg x => -(x.tangent slopes)
  | .add x y => x.tangent slopes + y.tangent slopes
  | .mul x y => x.tangent slopes*y + x*y.tangent slopes
  | .inv x => -(x.tangent slopes) * .inv x * .inv x

def Expr.regular (ins : Nat → ℝ) : Expr → Prop
  | .input _ | .const _ _ => True
  | .neg x => x.regular ins
  | .add x y | .mul x y => x.regular ins ∧ y.regular ins
  | .inv x => x.regular ins ∧ x.eval ins ≠ 0

theorem Expr.hasDerivAt (e : Expr) (f : ℝ → Nat → ℝ) (s : ℝ) (slopes : Nat → Expr)
    (hin : ∀ i, HasDerivAt (fun t => f t i) ((slopes i).eval (f s)) s)
    (hr : e.regular (f s)) :
    HasDerivAt (fun t => e.eval (f t)) ((e.tangent slopes).eval (f s)) s := by
  induction e with
  | input i => exact hin i
  | const n d =>
    have ez : (Expr.eval (f s) (Expr.tangent slopes (.const n d))) = 0 := by
      change (((0 : Int) : ℝ)/((1 : Nat) : ℝ)) = 0
      norm_num
    rw [ez]
    exact hasDerivAt_const _ _
  | neg x ih => exact (ih hr).neg
  | add x y ix iy => exact (ix hr.1).add (iy hr.2)
  | mul x y ix iy => exact (ix hr.1).mul (iy hr.2)
  | inv x ix =>
    have h := (ix hr.1).inv hr.2
    convert h using 1
    · rfl
    · change -((x.tangent slopes).eval (f s)) * (x.eval (f s))⁻¹ * (x.eval (f s))⁻¹ = _
      ring

def fixedRoots : List Expr :=
  [.const (-19) 5,.const (-23) 10,.const (-37) 20,.const (-17) 50,.const 67 100,.const 3 2,.const 11 5]

def rootTangent (j : Nat) : Expr :=
  let u := Expr.input j
  let b := pl fixedRoots u
  let bp := (List.range 7).foldl (fun z i => z+pl (fixedRoots.take i ++ fixedRoots.drop (i+1)) u) 0
  b / (b+(u-q)*bp)

def aSlope (j : Nat) : Expr := if j=0 then 1 else 0
def qSlope (j : Nat) : Expr := if j=0 then 0 else if j=1 then 1 else if j<18 then rootTangent j else 0

def branchSlope : Expr := hopf.tangent qSlope - hopf.tangent aSlope * force.tangent qSlope / force.tangent aSlope

def pre (i j : Nat) : Expr :=
  if i=0 then (if j=0 then .const (-54680417) 10000000 else .const (-162753177) 50000000)
  else (if j=0 then .const (-35850033) 100000000 else .const (-23310253) 100000000)

def centerDrift (i : Nat) : Expr := (0+pre i 0*force)+pre i 1*hopf
def rowDefect (i j : Nat) : Expr :=
  let slope := if j=0 then aSlope else qSlope
  (if i=j then 1 else 0) - ((0+pre i 0*force.tangent slope)+pre i 1*hopf.tangent slope)

end KrylovAnalysis.Quartic
