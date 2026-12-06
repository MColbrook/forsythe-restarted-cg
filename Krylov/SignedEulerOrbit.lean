module
public import Krylov.SignedEulerProjection
public import Krylov.SignedEulerQuadratic
public import Krylov.MixedHopfPhysicalLift
public import Krylov.MixedHopfColumns

/-! Lift of the reflected polynomial force to the actual signed
first-order field governing the weighted two-restart map. -/
@[expose] public section
noncomputable section
open Polynomial ProofProject Filter RestartedCG KrylovAnalysis
open scoped Topology BigOperators
namespace ForsytheKrylov.SignedEuler

private theorem reflected_force (d : ColumnData.Data) (z : Fin 3 → ℝ)
    (X : Fin 2 → ℝ → ℝ) (node : Fin 2 → ℝ)
    (pos : ∀ g,X g (-d.a+(-1)*z 0) = - d.col g (d.a+z 0))
    (ext : ∀ h g,X g (node h) = - d.m h g)
    (hor : ∀ h,node h = - d.node h) :
    let e (g : Fin 2) := d.c g*Real.exp (z g.succ)
    (-1)*ColumnData.force d z 0=2*(∑ g,e g*X g (-d.a+(-1)*z 0)) ∧
      ∀ h,ColumnData.force d z h.succ =
        2*((∑ g,e g*reducedDivDiff (X g) (-d.a+(-1)*z 0) (node h))-1) := by
  intro e
  constructor
  · simp only [Fin.sum_univ_two]
    rw [pos,pos]
    simp [ColumnData.force,ColumnData.xsum,e]
    <;> ring
  · intro h
    have dd (g) : reducedDivDiff (X g) (-d.a+(-1)*z 0) (node h)=
        (d.m h g-d.col g (d.a+z 0))/(d.node h-(d.a+z 0)) := by
      rw [reducedDivDiff,ext,pos,hor]
      have hden : -d.node h-(-d.a+(-1)*z 0) = -(d.node h-(d.a+z 0)) := by ring
      rw [hden,div_neg]; ring
    simp only [Fin.sum_univ_two,dd]
    simp [ColumnData.force,ColumnData.xsum,ColumnData.esum,e]
    <;> ring

theorem sourceOrbit {s : ℕ} (hs : 4 ≤ s) (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ)
    (c : ℝ → ℝ) (H : ℝ → ℝ[X]) (w : RawCoreChart s → Fin (s+2) → ℝ)
    (q : ℝ) (p₀ q₀ : ℝ[X]) (d : ColumnData.Data) (T : ℝ) (hT : 0 < T)
    (y : ℝ → Fin 6 → ℝ) (per : Function.Periodic y T) (visible : y 0 0≠y (T/2) 0) :
    let Δ q := Lagrange.nodal Finset.univ (ξ q)
    let F := bareRawRestart s hs ξ η c H w
    let P (v : ℝ × ℝ) := canonicalMonicPolynomial s (ξ v.1) (w (v,0))
    let Q (v : ℝ × ℝ) := canonicalMonicPolynomial s (ξ v.1)
      (generalMonicSquaredWeightMap s (ξ v.1) (w (v,0)))
    let g := sourceWeightedRestartField s hs Δ η c P Q F
    let z := fun t => Mixed.posPart (y t)
    let a := fun t => -d.a+(-1)*z t 0
    let K (u : Fin 3 → ℝ) := correction hs Δ η c F (-1) (q,-d.a+(-1)*u 0)
    let X (j) := sourceX (Δ q) p₀ q₀ (c q) (η q j)
    (∀ t,HasDerivAt y (Mixed.secondOrder (ColumnData.force d) K (y t)) t) →
    (∀ t (j : Fin 2), X j (a t) = -d.col j (d.a+z t 0)) →
    (∀ i j, X j (η q i) = -d.m i j) → (∀ h,η q h = -d.node h) →
    Function.Injective (ξ q) → 0 < c q → (∀ i h, ξ q i≠η q h) →
    (∀ i, p₀.eval (ξ q i)*q₀.eval (ξ q i)=c q) →
    (∀ h, p₀.eval (η q h)*q₀.eval (η q h) = -c q) →
    (∀ t, let A := a t
      let mass := w ((q,A),0)
      let next := generalMonicSquaredWeightMap s (ξ q) mass
      (∀ B e, AnalyticAt ℝ g (q,A,B,e)) ∧
      (∀ i, ξ q i≠A) ∧ (∀ h, η q h≠A) ∧ p₀.eval A≠0 ∧ q₀.eval A≠0 ∧
      P (q,A)=p₀ ∧ Q (q,A)=q₀ ∧ (∑ i,mass i)=1 ∧
      (finiteMomentGram s (ξ q) mass).det≠0 ∧ (finiteMomentGram s (ξ q) next).det≠0 ∧
      bareCoreFactorCoordinates s (by omega) (ξ q) mass=bareCoreFactorState s A 0 (c q) (H q)) →
    ∃ γ : ℝ → GenericWeightedState s, Function.Periodic γ T ∧ (γ 0).1 ≠ (γ (T/2)).1 ∧
      ∀ t, (γ t).1=a t ∧ (∀ j,(γ t).2.2 j=d.c j*Real.exp (z t j.succ)) ∧
      HasDerivAt γ (genericWeightedLeading s g (q,γ t)) t := by
  intro Δ F P Q g z a K X ode pos ext hor hξ hc xη core neutral here
  let κ := kappa Δ c q
  let L := ell Δ η c q
  let A := slope η P Q q
  let V := column η P Q F q
  let p := pure hs F q
  let β := beta hs F q
  let D := fun i => tangent hs (Δ q) (c q) (η q i)
  have kn (t) : κ (a t)≠0 := by
    have nΔ : (Δ q).eval (a t)≠0 := by
      rw [show (Δ q).eval (a t)=∏ i, (a t-ξ q i) by simp [Δ,Lagrange.nodal,eval_prod]]
      exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr ((here t).2.1 i).symm
    exact div_ne_zero (mul_ne_zero (by norm_num) nΔ) hc.ne'
  have regular (t) := coefficientAnalytic hs Δ η c P Q F (q,a t) (here t).1
  have qa (t) : AnalyticAt ℝ (fun u : ℝ => (q,u)) (a t) := analyticAt_const.prod analyticAt_id
  have kd (t) : DifferentiableAt ℝ κ (a t) := ((regular t).1.comp_of_eq (qa t) rfl).differentiableAt
  have ld (i t) : DifferentiableAt ℝ (L i) (a t) := (((regular t).2.1 i).comp_of_eq (qa t) rfl).differentiableAt
  have vp (t) : ContinuousAt p (a t) := ((regular t).2.2.1.comp_of_eq (qa t) rfl).continuousAt
  have vpc (i t) : ContinuousAt (V i) (a t) := (((regular t).2.2.2.1 i).comp_of_eq (qa t) rfl).continuousAt
  have pr (t) : (∀ j,κ (a t)*A j (a t)=2*X j (a t)) ∧
      ∀ h j,D h (V j (a t))+L h (a t)*A j (a t)=2*reducedDivDiff (X j) (a t) (η q h) := by
    obtain ⟨_,n₁,n₂,n₃,n₄,pp,qq,sm,gr,gr₁,co⟩ := here t
    have pa : (P (q,a t)).eval (a t)≠0 := by rwa [pp]
    have qb : (Q (q,a t)).eval (a t)≠0 := by rwa [qq]
    have nod i : (P (q,a t)).eval (ξ q i)*(Q (q,a t)).eval (ξ q i)=c q := by rw [pp,qq,core]
    have ext' i : (P (q,a t)).eval (η q i)*(Q (q,a t)).eval (η q i) = -c q := by rw [pp,qq,neutral]
    have val := projected s hs ξ η c H w q (a t) hξ hc sm gr gr₁ n₁ xη n₂ pa qb nod ext' co
    change (∀ j,κ (a t)*A j (a t)=2*sourceX (Δ q) (P (q,a t)) (Q (q,a t)) (c q) (η q j) (a t)) ∧
      ∀ h j,D h (V j (a t))+L h (a t)*A j (a t)=2*reducedDivDiff (sourceX (Δ q) (P (q,a t))
        (Q (q,a t)) (c q) (η q j)) (a t) (η q h) at val
    rwa [pp,qq] at val
  have frc (t) := reflected_force d (z t) X (η q) (pos t) ext hor
  have ke (t) := correction_eq hs Δ η c F q (a t) (-1) (by norm_num) (kn t)
  obtain ⟨B,bp,ap,up,ep,vis,st⟩ := SignedLift.from_orbit T (-d.a) (-1) hT (by norm_num)
    (ColumnData.force d) K y per ode visible d.c κ β A L p V D X (η q) kn
    (fun h t => (here t).2.2.1 h) kd ld vp vpc (fun t => (frc t).1)
    (fun h t => (frc t).2 h) (fun t => (ke t).1) (fun h t => (ke t).2 h)
    (fun j t => (pr t).1 j) (fun h j t => (pr t).2 h j)
  let u := fun t => deriv a t/κ (a t)
  let E := fun j : Fin 2 => fun t => d.c j*Real.exp (z t j.succ)
  let γ := fun t => (a t,pack (u t) (B t),fun j => E j t)
  refine ⟨γ,?_,vis,?_⟩
  · intro t
    change (a (t+T),pack (u (t+T)) (B (t+T)),fun j => E j (t+T))=_
    rw [show a (t+T)=a t from ap t, show u (t+T)=u t from up t,bp t]
    exact congrArg (fun y : Fin 2 → ℝ => (a t,pack (u t) (B t),y)) (funext fun j => ep j t)
  · intro t
    obtain ⟨ad,bd,ud,ed⟩ := st t
    refine ⟨rfl,fun _ => rfl,?_⟩
    exact packedDerivative hs Δ η c P Q F q t a u B E ad ud (by simpa only [add_assoc] using bd) ed

end ForsytheKrylov.SignedEuler