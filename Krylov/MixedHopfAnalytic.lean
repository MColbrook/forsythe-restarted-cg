module
public import Krylov.MixedSpectralBranch
public import Krylov.MixedForce
import all Init.Data.Array.Basic
import all Init.Data.List.Basic

/-! Joint analyticity in the polynomial parameter and the three reduced
displacements, including the two logarithmic mass coordinates. -/
@[expose] public section
noncomputable section
namespace KrylovAnalysis.Mixed
open Quartic Filter
open scoped Topology

theorem nearby_inputs {a q : ℝ} (ha : aOK a) (hq : qOK q) (g : ℝ → ℝ)
    (hg : ContinuousAt g q) (v : g q=a) :
    ∀ᶠ t in 𝓝 q, ∀ j < wholeInputs.size, Holds wholeInputs[j]! (coords (g t) t j) := by
  have ai : Inside wholeInputs[0]! a := by
    unfold aOK at ha
    rw [abs_le] at ha
    norm_num [MixedContract.aCenter,MixedContract.radius] at ha
    norm_num [Inside,wholeInputs,scale]
    constructor <;> linarith
  have localBand {b : Band} {v : ℝ} (h : Inside b v) : {x | Inside b x} ∈ 𝓝 v :=
    (isOpen_lt continuous_const (continuous_id.mul_const _)).inter
      (isOpen_lt (continuous_id.mul_const _) continuous_const) |>.mem_nhds h
  have atg := hg.tendsto.eventually (localBand (v ▸ ai))
  filter_upwards [atg,localBand (qInterior hq)] with t ht hq'
  exact KrylovAnalysis.in_boxes (inside_holds ht) (inside_holds hq')
    (fun i => (branch_spec t (inside_holds hq') true i).1)
    (fun i => (branch_spec t (inside_holds hq') false i).1)

theorem m_regular (ins : Nat → ℝ) (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j))
    (i j : Fin 2) : (m i.val j.val).regular ins := by
  have hc := match_regular ins hi _ _ (by decide) cminusMatch
  have hd : det.regular ins := hc.2.1
  fin_cases i <;> fin_cases j
  · exact hd.1.1
  · exact hd.2.1
  · exact hd.2.2
  · exact hd.1.2

theorem c_regular (ins : Nat → ℝ) (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j))
    (i : Fin 2) : (c i.val).regular ins := by
  fin_cases i
  · exact match_regular ins hi _ _ (by decide) cminusMatch
  · exact match_regular ins hi _ _ (by decide) cplusMatch

private theorem product_analytic {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : E} {ins : E → Nat → ℝ} (coeff : ∀ i, AnalyticAt ℝ (fun t => ins t i) d)
    (roots : List Expr) (reg : ∀ e∈roots,e.regular (ins d)) {y : E → ℝ} (hy : AnalyticAt ℝ y d) :
    AnalyticAt ℝ (fun t => productAt (ins t) roots (y t)) d := by
  induction roots with
  | nil => simpa [productAt] using (analyticAt_const : AnalyticAt ℝ (fun _ : E => (1:ℝ)) d)
  | cons e es ih =>
    have h₁ := expression_analytic e ins d coeff (reg _ (by simp))
    have h₂ := ih (fun e he => reg _ (List.mem_cons_of_mem _ he))
    simpa [productAt,Pi.mul_def,Pi.sub_def] using (hy.sub h₁).mul h₂

theorem analytic_force {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : E} {ins : E → Nat → ℝ} (coeff : ∀ i, AnalyticAt ℝ (fun t => ins t i) d)
    (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins d j))
    {z : E → Fin 3 → ℝ} (hz : ∀ j,AnalyticAt ℝ (fun t => z t j) d) (hv : z d=0) :
    AnalyticAt ℝ (fun t => physicalForce (ins t) (z t)) d := by
  let col := fun (j : Fin 2) (t : E) => forceColumn (ins t) j (ins t 0+z t 0)
  have ps : ∀ e∈p,e.regular (ins d) := by simp [p,Expr.regular]
  have rs : ∀ e∈r,e.regular (ins d) := by simp [r,q,Expr.regular]
  have ds : ∀ e∈core,e.regular (ins d) := by simp [core,Expr.regular]
  have nodes (j : Fin 2) : AnalyticAt ℝ (fun t => (h j.val).eval (ins t)) d := by
    fin_cases j
    · exact coeff 12
    · exact coeff 15
  have y := (coeff 0).add (hz 0)
  have avoid := force_root_avoid (ins d) hi
  have cAn (j : Fin 2) := expression_analytic (c j.val) ins d coeff (c_regular _ hi j)
  have expAn (j : Fin 3) := (hz j).rexp
  have cols (j : Fin 2) : AnalyticAt ℝ (col j) d := by
    have g := nodes j
    have pn := (product_derivative _ p avoid.1).1
    have rn := (product_derivative _ r avoid.2.1).1
    have gn := nodeSeparation _ hi j
    have yp : productAt (ins d) p (ins d 0+z d 0)≠0 := by simpa [hv] using pn
    have yr : productAt (ins d) r (ins d 0+z d 0)≠0 := by simpa [hv] using rn
    have yg : (h j.val).eval (ins d)-(ins d 0+z d 0)≠0 := by simpa [hv,a,Expr.eval] using gn
    exact ((analyticAt_const.mul (product_analytic coeff p ps g)).mul (product_analytic coeff core ds y)).mul
      ((((product_analytic coeff p ps g).div (product_analytic coeff p ps y) yp).sub
        ((product_analytic coeff r rs g).div (product_analytic coeff r rs y) yr)).div (g.sub y) yg)
  have xAn : AnalyticAt ℝ (fun t => physicalX (ins t) (z t)) d :=
    (((cols 0).mul (cAn 0)).mul (expAn 1)).add (((cols 1).mul (cAn 1)).mul (expAn 2))
  have ex (j : Fin 2) : AnalyticAt ℝ (fun t => externalX (ins t) j (z t)) d :=
    ((((expression_analytic _ ins d coeff (m_regular _ hi j 0)).mul (cAn 0)).mul
       (expAn 1))).add (((expression_analytic _ ins d coeff (m_regular _ hi j 1)).mul (cAn 1)).mul (expAn 2))
  have others (j : Fin 2) : AnalyticAt ℝ (fun t =>
      2*((externalX (ins t) j (z t)-physicalX (ins t) (z t))/((h j.val).eval (ins t)-(ins t 0+z t 0))-1)) d := by
    have hn : (h j.val).eval (ins d)-(ins d 0+z d 0)≠0 := by simpa [hv,a,Expr.eval] using nodeSeparation _ hi j
    exact analyticAt_const.mul ((((ex j).sub xAn).div ((nodes j).sub y) hn).sub analyticAt_const)
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i
  · exact analyticAt_const.mul xAn
  · exact others 0
  · exact others 1

end KrylovAnalysis.Mixed
