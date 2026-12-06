module

public import Mathlib

@[expose] public section

/-! Formulae for the signed quartic. Inputs 0 and 1 are a and q. Inputs 2
through 9 are the ordered roots of P Q = 1; 10 through 17 are the ordered
roots of P Q = -1. The expression language has its usual real semantics. -/

namespace KrylovAnalysis.Quartic

inductive Expr
  | input (i : Nat)
  | const (n : Int) (d : Nat)
  | neg (x : Expr)
  | add (x y : Expr)
  | mul (x y : Expr)
  | inv (x : Expr)
  deriving Inhabited

instance (n : Nat) : OfNat Expr n := ⟨.const n 1⟩
instance : Neg Expr := ⟨.neg⟩
instance : Add Expr := ⟨.add⟩
instance : Mul Expr := ⟨.mul⟩
instance : Sub Expr := ⟨fun a b => a + -b⟩
instance : Div Expr := ⟨fun a b => a * .inv b⟩

noncomputable def Expr.eval (ins : Nat → ℝ) : Expr → ℝ
  | .input i => ins i
  | .const n d => n/(d:ℝ)
  | .neg x => - x.eval ins
  | .add x y => x.eval ins + y.eval ins
  | .mul x y => x.eval ins * y.eval ins
  | .inv x => (x.eval ins)⁻¹

def a : Expr := .input 0
def q : Expr := .input 1
def p : List Expr := [.const (-19) 5,.const (-17) 50,.const 3 2,.const 11 5]
def r : List Expr := [.const (-23) 10,.const (-37) 20,.const 67 100,q]
def core : List Expr := [2,4,5,6,7,9].map Expr.input
def external : List Expr := [12,15].map Expr.input
def h (i : Nat) : Expr := external[i]!

def pl (roots : List Expr) (t : Expr) : Expr :=
  roots.foldl (fun z r => z*(t-r)) 1

def ld (roots : List Expr) (t : Expr) : Expr :=
  roots.foldl (fun z r => z+1/(t-r)) 0

/-- The two cases are the off-diagonal and coincident-argument formulas for X. -/
def xcolumn (g t : Expr) (diagonal : Bool := false) : Expr :=
  let pg := pl p g
  let rg := pl r g
  let d := if diagonal then ld p g - ld r g else (pg/pl p t-rg/pl r t)/(g-t)
  4*pg*pl core t*d

def m (i j : Nat) : Expr := xcolumn (h j) (h i) (i == j)

def det : Expr := m 0 0 * m 1 1 - m 0 1 * m 1 0
def c (i : Nat) : Expr :=
  if i == 0 then ((h 0-a)*m 1 1-(h 1-a)*m 0 1)/det
  else ((h 1-a)*m 0 0-(h 0-a)*m 1 0)/det

def x (i : Nat) : Expr := xcolumn (h i) a
def xp (i : Nat) : Expr :=
  let g := h i
  let change := (-pl p g)/(pl p a)*ld p a + pl r g/(pl r a)*ld r a
  x i*(ld core a + 1/(g-a)) + 4*pl p g*pl core a*change/(g-a)

def force : Expr := (0+x 0*c 0)+x 1*c 1
def t : Expr := (0+xp 0*c 0)+xp 1*c 1

def jac : Nat → Nat → Expr
  | 0,0 => 2*t
  | 0,j+1 => 2*x j*c j
  | i+1,0 => 2*(1-t)/(h i-a)
  | i+1,j+1 => 2*(m i j-x j)*c j/(h i-a)

def tau : Expr := (((0+jac 0 0)+jac 1 1)+jac 2 2)-2
def minor (i j : Nat) : Expr := jac i i*jac j j-jac i j*jac j i
def k : Expr := (((0+minor 0 1)+minor 0 2)+minor 1 2)-2*tau
def disc : Expr := tau*tau-4*k
def hopf : Expr := tau/2-disc/4

/-- The factor P determines the Q-phase mass and the factor Q determines the P-phase mass. -/
def signedCore (i : Nat) (phase : List Expr) : Expr :=
  let u := core[i]!
  let den := pl (core.take i ++ core.drop (i+1)) u
  u * ((u-a)*pl phase u/den)

def signedExternal (i : Nat) : Expr := h i * c i

noncomputable def source (av qv : ℝ) (u v : Fin 8 → ℝ) (j : Nat) : ℝ :=
  if j=0 then av else if j=1 then qv else if _h : j<10 then u ⟨j-2,by omega⟩
  else if _l : j < 18 then v ⟨j-10,by omega⟩ else 0

noncomputable def phaseProduct (t q : ℝ) : ℝ :=
  (t+380/100)*(t+230/100)*(t+185/100)*(t+34/100)*
    (t-67/100)*(t-150/100)*(t-220/100)*(t-q)

end KrylovAnalysis.Quartic
