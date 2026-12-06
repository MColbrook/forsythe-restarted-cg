module
public import Krylov.MixedContract

@[expose] public section
noncomputable section
namespace KrylovAnalysis.SignedODEContract
open Quartic Filter Set
open scoped Topology

def product (ins : ℕ → ℝ) (roots : List Expr) (y : ℝ) : ℝ :=
  (roots.map (fun r => y-r.eval ins)).prod

def column (ins : ℕ → ℝ) (j : Fin 2) (y : ℝ) : ℝ :=
  let g := (h j.val).eval ins
  4*product ins p g*product ins core y*
    ((product ins p g/product ins p y-product ins r g/product ins r y)/(g-y))

def reduced (ins : ℕ → ℝ) (z : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  let mass := fun j : Fin 2 => (c j.val).eval ins*Real.exp (z j.succ)
  let a := ins 0+z 0
  let X := column ins 0 a*mass 0+column ins 1 a*mass 1
  if h0 : i=0 then 2*X else
    let j : Fin 2 := ⟨i.val-1,by omega⟩
    let Xh := (m j.val 0).eval ins*mass 0+(m j.val 1).eval ins*mass 1
    2*((Xh-X)/((h j.val).eval ins-a)-1)

/-- Positions occupy the first three entries, velocities the last three. -/
def field (ins : ℕ → ℝ) (K : (Fin 3 → ℝ) → Fin 3 → ℝ) (w : Fin 6 → ℝ) (i : Fin 6) : ℝ :=
  let pos := fun j : Fin 3 => w (Fin.castAdd 3 j)
  let vel := fun j : Fin 3 => w (Fin.natAdd 3 j)
  Sum.elim vel (fun j => vel j+reduced ins pos j+K pos j*(vel 0)^2) (finSumFinEquiv.symm i)

/-- The actual signed quartic admits arbitrarily small periodic solutions
near its certified equilibrium, for every analytic coefficient of the square
of the first velocity. The first position is nonconstant in physical time. -/
def QuarticPeriodic : Prop :=
  ∃ (a q : ℝ) (g : ℝ → ℝ) (u v : ℝ → Fin 8 → ℝ),
    |a-MixedContract.aCenter|≤MixedContract.radius ∧ |q-MixedContract.qCenter|≤MixedContract.radius ∧
    g q=a ∧ AnalyticAt ℝ g q ∧
    (∀ᶠ t in 𝓝 q,StrictMono (u t) ∧ StrictMono (v t) ∧
      (∀ i,phaseProduct (u t i) t=1) ∧ (∀ i,phaseProduct (v t i) t= -1) ∧ force.eval (source (g t) t (u t) (v t))=0) ∧
    (let ins := source a q (u q) (v q)
     (0<(c 0).eval ins ∧ (c 1).eval ins<0)) ∧
    ∀ K : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ, AnalyticAt ℝ K (0,0) →
      ∀ (U : Set ℝ) (V : Set (Fin 6 → ℝ)), U∈𝓝 0 → V∈𝓝 0 →
      ∃ δ∈U, ∃ T>0, ∃ y : ℝ → Fin 6 → ℝ, Function.Periodic y T ∧
        (∀ t, y t∈V ∧ HasDerivAt y
          (field (source (g (q+δ)) (q+δ) (u (q+δ)) (v (q+δ))) (fun z => K (δ,z)) (y t)) t) ∧
        y 0 0≠y (T/2) 0

end KrylovAnalysis.SignedODEContract
