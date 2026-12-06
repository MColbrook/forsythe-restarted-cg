module

public import Krylov.MixedElevatedPhases
public import Krylov.MixedCrossingPersistence
import all Init.Data.Array.Basic
import all Init.Data.List.Basic

@[expose] public section
namespace KrylovAnalysis.Mixed.Elevation
open Quartic Filter
open scoped Topology BigOperators

deriving instance DecidableEq for Expr

/-- In the coordinate t obtained by reflecting back, adjoining roots
Rp_j,Rr_j multiplies the normalized phase values by 1+εt/p_j and
1+εt/r_j. The normalized nodal polynomial receives (ζ_j+εt)/r_j. -/
inductive Factor | P | Q | D
deriving DecidableEq

def Factor.roots : Factor → List Expr | .P => p | .Q => r | .D => core
def centers {m} (p r z : Fin m → ℝ) : Factor → Fin m → ℝ
  | .P => p | .Q => r | .D => z
def norms {m} (p r : Fin m → ℝ) : Factor → Fin m → ℝ
  | .P => p | .Q => r | .D => r

/-- A polynomial value or a logarithmic derivative at a designated
evaluation point is lifted as a whole through degree elevation. -/
inductive Formula
  | base (e : Expr)
  | val (k : Factor) (t : Expr)
  | logD (k : Factor) (t : Expr)
  | neg (d : Formula)
  | add (d e : Formula)
  | mul (d e : Formula)
  | inv (d : Formula)

instance (n : Nat) : OfNat Formula n := ⟨.base (.const n 1)⟩
instance : Neg Formula := ⟨.neg⟩
instance : Add Formula := ⟨.add⟩
instance : Mul Formula := ⟨.mul⟩
instance : Sub Formula := ⟨fun d e => d + -e⟩
instance : Div Formula := ⟨fun d e => d * .inv e⟩

def Formula.original : Formula → Expr
  | .base e => e
  | .val k t => pl k.roots t
  | .logD k t => ld k.roots t
  | .neg d => -d.original
  | .add d e => d.original+e.original
  | .mul d e => d.original*e.original
  | .inv d => .inv d.original

noncomputable def Formula.value {m} (ins : Nat → ℝ) (ε : ℝ) (p r z : Fin m → ℝ) : Formula → ℝ
  | .base e => e.eval ins
  | .val k t => (pl k.roots t).eval ins * ∏ j,(centers p r z k j + ε*t.eval ins)/norms p r k j
  | .logD k t => (ld k.roots t).eval ins + ∑ j,ε/(centers p r z k j + ε*t.eval ins)
  | .neg d => -d.value ins ε p r z
  | .add d e => d.value ins ε p r z+e.value ins ε p r z
  | .mul d e => d.value ins ε p r z*e.value ins ε p r z
  | .inv d => (d.value ins ε p r z)⁻¹

theorem Formula.value_zero {m} (d : Formula) (ins : Nat → ℝ) (p r : Fin m → ℝ)
    (np : ∀ j,p j≠0) (nr : ∀ j,r j≠0) :
    d.value ins 0 p r r=d.original.eval ins := by
  induction d with
  | base e => rfl
  | val k t => cases k <;> simp [Formula.value,Formula.original,centers,norms,np,nr]
  | logD k t => simp [Formula.value,Formula.original]
  | neg d ih => simp [Formula.value,Formula.original,Expr.eval,ih]
  | add d e ih jh => simp [Formula.value,Formula.original,Expr.eval,ih,jh]
  | mul d e ih jh => simp [Formula.value,Formula.original,Expr.eval,ih,jh]
  | inv d ih => simp [Formula.value,Formula.original,Expr.eval,ih]

def Formula.points : Formula → List Expr
  | .base _ => []
  | .val _ t | .logD _ t => [t]
  | .neg d | .inv d => d.points
  | .add d e | .mul d e => d.points++e.points

theorem Formula.analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {m}
    (d : Formula) (ins : E → Nat → ℝ) (ε : E → ℝ) (p r : Fin m → ℝ) (z : E → Fin m → ℝ)
    (u : E) (hi : ∀ j,AnalyticAt ℝ (fun v => ins v j) u) (he : AnalyticAt ℝ ε u)
    (hz : ∀ j,AnalyticAt ℝ (fun v => z v j) u) (ev : ε u=0) (zv : z u=r)
    (np : ∀ j,p j≠0) (nr : ∀ j,r j≠0)
    (reg : d.original.regular (ins u)) (points : ∀ t∈d.points, t.regular (ins u)) :
    AnalyticAt ℝ (fun v => d.value (ins v) (ε v) p r (z v)) u := by
  have hc k j : AnalyticAt ℝ (fun v => centers p r (z v) k j) u := by
    cases k <;> first | exact hz j | exact analyticAt_const
  have dn k j (t : Expr) : centers p r (z u) k j+ε u*t.eval (ins u)≠0 := by
    rw [ev,zv,zero_mul,add_zero]
    cases k <;> first | exact np j | exact nr j
  induction d with
  | base e => exact expression_analytic e ins u hi reg
  | val k t =>
    have ta := expression_analytic t ins u hi (points _ (by simp [Formula.points]))
    exact (expression_analytic (pl k.roots t) ins u hi reg).mul
      (Finset.univ.analyticAt_fun_prod fun j _ => ((hc k j).add (he.mul ta)).div_const)
  | logD k t =>
    have ta := expression_analytic t ins u hi (points _ (by simp [Formula.points]))
    exact (expression_analytic (ld k.roots t) ins u hi reg).add
      (Finset.univ.analyticAt_fun_sum fun j _ => he.div ((hc k j).add (he.mul ta)) (dn k j t))
  | neg d ih => exact (ih reg points).neg
  | add d e ih jh =>
    exact (ih reg.1 fun t ht => points t (List.mem_append_left _ ht)).add
      (jh reg.2 fun t ht => points t (List.mem_append_right _ ht))
  | mul d e ih jh =>
    exact (ih reg.1 fun t ht => points t (List.mem_append_left _ ht)).mul
      (jh reg.2 fun t ht => points t (List.mem_append_right _ ht))
  | inv d ih =>
    have nv : d.value (ins u) (ε u) p r (z u)≠0 := by rw [ev,zv,d.value_zero _ _ _ np nr]; exact reg.2
    exact (ih reg.1 points).inv nv

open Formula

def column (g t : Expr) (diagonal : Bool := false) : Formula :=
  let pg := val .P g
  let qg := val .Q g
  let d := if diagonal then logD .P g-logD .Q g else (pg/val .P t-qg/val .Q t)/(.base g - .base t)
  4*pg*val .D t*d
def matrix (i j : Nat) := column (h j) (h i) (i == j)
def determinant := matrix 0 0*matrix 1 1-matrix 0 1*matrix 1 0
def amplitude (i : Nat) : Formula :=
  if i==0 then ((base (h 0)-base a)*matrix 1 1-(base (h 1)-base a)*matrix 0 1)/determinant
  else ((base (h 1)-base a)*matrix 0 0-(base (h 0)-base a)*matrix 1 0)/determinant
def X (i : Nat) := column (h i) a
def Xprime (i : Nat) : Formula :=
  let g := h i
  let delta := (-val .P g)/val .P a*logD .P a+val .Q g/val .Q a*logD .Q a
  X i*(logD .D a+1/(base g-base a))+4*val .P g*val .D a*delta/(base g-base a)
def equilibrium : Formula := (0+X 0*amplitude 0)+X 1*amplitude 1
def partialA : Formula := (0+Xprime 0*amplitude 0)+Xprime 1*amplitude 1
def jacobian : Nat → Nat → Formula
  | 0,0 => 2*partialA
  | 0,j+1 => 2*X j*amplitude j
  | i+1,0 => 2*(1-partialA)/(base (h i)-base a)
  | i+1,j+1 => 2*(matrix i j-X j)*amplitude j/(base (h i)-base a)
def tr : Formula := (((0+jacobian 0 0)+jacobian 1 1)+jacobian 2 2)-2
def principal (i j : Nat) := jacobian i i*jacobian j j-jacobian i j*jacobian j i
def determinant2 : Formula := (((0+principal 0 1)+principal 0 2)+principal 1 2)-2*tr
def discriminant : Formula := tr*tr-4*determinant2
def crossing : Formula := tr/2-discriminant/4
def externalSign (i : Fin 2) : Formula := base (h i.val)*amplitude i.val

theorem original_equilibrium : equilibrium.original=Quartic.force := rfl
theorem original_crossing : crossing.original=Quartic.hopf := rfl
theorem original_external (i : Fin 2) : (externalSign i).original=signedExternal i.val := by fin_cases i <;> rfl
theorem original_discriminant : discriminant.original=disc := rfl
theorem original_determinant : determinant.original=det := rfl

theorem points_of_subset {D : Formula} (hs : D.points ⊆ [a,h 0,h 1])
    (ins : Nat → ℝ) : ∀ t∈D.points,t.regular ins := by
  intro t ht
  have hr := hs ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl <;> trivial
theorem points_external (i : Fin 2) (ins : Nat → ℝ) :
    ∀ t∈(externalSign i).points,t.regular ins := by
  apply points_of_subset
  fin_cases i <;> decide +kernel
theorem points_discriminant (ins : Nat → ℝ) : ∀ t∈discriminant.points,t.regular ins :=
  points_of_subset (by decide +kernel) ins
theorem points_determinant (ins : Nat → ℝ) : ∀ t∈determinant.points,t.regular ins :=
  points_of_subset (by decide +kernel) ins
theorem points_equilibrium (ins : Nat → ℝ) : ∀ t∈equilibrium.points,t.regular ins := by
  exact points_of_subset (by decide +kernel) ins
theorem points_crossing (ins : Nat → ℝ) : ∀ t∈crossing.points,t.regular ins := by
  exact points_of_subset (by decide +kernel) ins

end KrylovAnalysis.Mixed.Elevation
