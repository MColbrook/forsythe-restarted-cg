module
public import Krylov.MixedHopfLift
public import Krylov.MixedHopfField

@[expose] public section
noncomputable section
namespace KrylovAnalysis.SignedLift
open Mixed RestartedCG Filter
open scoped Topology BigOperators

/-- Recovery of a full periodic solution from a six-dimensional reduced
trajectory. The orientation σ accounts for reflection of the node axis.
The base position and both signed masses remain explicit in the result. -/
theorem from_orbit {n : ℕ} (T a₀ σ : ℝ) (hT : 0<T) (sgn : σ^2=1)
    (f K : (Fin 3 → ℝ) → Fin 3 → ℝ) (y : ℝ → Fin 6 → ℝ)
    (per : Function.Periodic y T) (ode : ∀ t,HasDerivAt y (secondOrder f K (y t)) t)
    (hne : y 0 0≠y (T/2) 0) (c : Fin 2 → ℝ) (κ β : ℝ → ℝ)
    (A ell : Fin 2 → ℝ → ℝ) (v : ℝ → Fin n → ℝ) (V : Fin 2 → ℝ → Fin n → ℝ)
    (D : Fin 2 → (Fin n → ℝ) →L[ℝ] ℝ) (X : Fin 2 → ℝ → ℝ) (nodes : Fin 2 → ℝ) :
    let z := fun t => Mixed.posPart (y t)
    let a := fun t => a₀+σ*z t 0
    let rho := fun g : Fin 2 => fun t => z t g.succ
    let e := fun g t => c g*Real.exp (rho g t)
    let u := fun t => deriv a t/κ (a t)
    (∀ t, κ (a t)≠0) → (∀ h t, nodes h≠a t) →
    (∀ t, DifferentiableAt ℝ κ (a t)) → (∀ h t, DifferentiableAt ℝ (ell h) (a t)) →
    (∀ t, ContinuousAt v (a t)) → (∀ g t,ContinuousAt (V g) (a t)) →
    (∀ t, σ*f (z t) 0=2*(∑ g, e g t*X g (a t))) →
    (∀ h t, f (z t) h.succ=2*((∑ g,e g t*reducedDivDiff (X g) (a t) (nodes h))-1)) →
    (∀ t, κ (a t)^2*(σ*K (z t) 0)=κ (a t)*(deriv κ (a t)+β (a t))) →
    (∀ h t,κ (a t)^2*K (z t) h.succ=κ (a t)*deriv (ell h) (a t)+ell h (a t)*β (a t)+D h (v (a t))) →
    (∀ g t,κ (a t)*A g (a t)=2*X g (a t)) →
    (∀ h g t,D h (V g (a t))+ell h (a t)*A g (a t)=2*reducedDivDiff (X g) (a t) (nodes h)) →
    ∃ B : ℝ → Fin n → ℝ, Function.Periodic B T ∧ Function.Periodic a T ∧ Function.Periodic u T ∧
      (∀ g,Function.Periodic (e g) T) ∧ a 0≠a (T/2) ∧ ∀ t,
      HasDerivAt a (κ (a t)*u t) t ∧
      HasDerivAt B (B t+(u t^2 • v (a t)+∑ g, e g t • V g (a t))) t ∧
      HasDerivAt u (u t+β (a t)*u t^2+∑ g,A g (a t)*e g t) t ∧
      ∀ h,HasDerivAt (e h) (e h t*(2+ell h (a t)*u t+D h (B t))) t := by
  intro z a rho e u kn hn kd ld vc Vc f₀ f₁ k₀ k₁ xa dd
  let w := fun t => velPart (y t)
  have zp (i : Fin 3) (t) : HasDerivAt (fun t => z t i) (w t i) t := by
    have c := (hasDerivAt_pi.mp (ode t)) (left i)
    simpa only [z,w,Mixed.posPart,velPart,secondOrder,combine_left] using c
  have wp (i : Fin 3) (t) : HasDerivAt (fun t => w t i) (w t i+f (z t) i+K (z t) i*(w t 0)^2) t := by
    have c := (hasDerivAt_pi.mp (ode t)) (right i)
    simpa only [z,w,Mixed.posPart,velPart,secondOrder,combine_right] using c
  have ap (t) : HasDerivAt a (σ*w t 0) t := ((zp 0 t).const_mul σ).const_add a₀
  have idA : deriv a=fun t => σ*w t 0 := funext (fun t => (ap t).deriv)
  have idR (h : Fin 2) : deriv (rho h)=fun t => w t h.succ := funext (fun t => (zp h.succ t).deriv)
  have aper : Function.Periodic a T := by intro t; simp [a,z,per t]
  have rp (h) : Function.Periodic (rho h) T := by intro t; simp [rho,z,per t]
  have sq (t) : (σ*w t 0)^2=(w t 0)^2 := by rw [mul_pow,sgn,one_mul]
  have ha (t) : HasDerivAt (deriv a) (deriv a t+2*(∑ g,e g t*X g (a t))+(σ*K (z t) 0)*(deriv a t)^2) t := by
    rw [idA,sq]
    apply ((wp 0 t).const_mul σ).congr_deriv
    linear_combination f₀ t
  have hr (h t) : HasDerivAt (deriv (rho h)) (deriv (rho h) t+2*((∑ g,e g t*reducedDivDiff (X g) (a t) (nodes h))-1)
      +K (z t) h.succ*(deriv a t)^2) t := by
    rw [idA,idR,sq,←f₁ h t]
    exact wp _ _
  have econt (g : Fin 2) (t) : ContinuousAt (e g) t :=
    ((zp g.succ t).continuousAt.rexp).const_mul _
  have ucont (t) : ContinuousAt u t := ((ha t).continuousAt).div
    ((kd t).continuousAt.comp (ap t).continuousAt) (kn t)
  let L := fun t => u t^2 • v (a t)+∑ g : Fin 2,e g t • V g (a t)
  have lc : Continuous L := continuous_iff_continuousAt.mpr fun t =>
    (((ucont t).pow 2).smul ((vc t).comp (ap t).continuousAt)).add
      (by simpa [Fin.sum_univ_two,Pi.smul_def,Pi.add_def,Function.comp_def] using ((econt 0 t).smul ((Vc 0 t).comp (ap t).continuousAt)).add ((econt 1 t).smul ((Vc 1 t).comp (ap t).continuousAt)))
  have lp : Function.Periodic L T := by
    have up : Function.Periodic u T := by
      intro t; dsimp only [u]; rw [idA,aper t]; simp only [w,per t]
    intro t; dsimp only [L]; rw [up t,aper t]
    congr 1
    exact Finset.sum_congr rfl (fun g _ => by dsimp only [e]; rw [rp g t])
  obtain ⟨B,⟨bp,bp'⟩,_⟩ := ForsytheCG.periodicLinearSolution _ L T hT lc lp
  let err := fun h t => deriv (rho h) t-2-ell h (a t)*u t-D h (B t)
  have point (t) := pointwise n t a B rho e κ β A ell v V D X nodes (deriv κ (a t))
    (fun h => deriv (ell h) (a t)) (σ*K (z t) 0) (fun h => K (z t) h.succ)
    (kn t) (fun h => hn h t) (kd t).hasDerivAt (fun h => (ld h t).hasDerivAt)
    (ap t).differentiableAt.hasDerivAt (k₀ t) (fun h => k₁ h t) (fun g => xa g t) (fun h g => dd h g t)
    (ha t) (fun h => hr h t) (by simpa only [L,add_assoc] using bp' t)
  have up : Function.Periodic u T := by
    intro t; dsimp only [u]; rw [idA,aper t]; simp only [w,per t]
  have vanish (h) : err h=0 := by
    have periodic : Function.Periodic (err h) T := by
      intro t; dsimp only [err]; rw [idR,aper t,up t,bp t]; simp only [w,per t]
    exact ForsytheCG.periodicLinearUniqueness ℝ (fun _ => 0) (err h) 0 T hT periodic (fun _ => rfl)
      (fun t => by simpa only [add_zero] using (point t).2 h)
      (fun t => by change HasDerivAt (fun _ : ℝ => (0:ℝ)) (0+0) t; simpa using hasDerivAt_const t (0:ℝ))
  refine ⟨B,bp,aper,up,fun g t => by dsimp [e]; rw [rp g t],?_,?_⟩
  · intro eq
    have h := (add_left_cancel eq : σ*z 0 0=σ*z (T/2) 0)
    exact hne (mul_left_cancel₀ (show σ≠0 from fun hz => by simp [hz] at sgn) h)
  · intro t
    refine ⟨(ap t).differentiableAt.hasDerivAt.congr_deriv (by dsimp only [u];field_simp [kn t]),
      bp' t,(point t).1,?_⟩
    intro h
    have eq : deriv (rho h) t-2-ell h (a t)*u t-D h (B t)=0 := congrFun (vanish h) t
    have ed := ((zp h.succ t).differentiableAt.hasDerivAt.exp).const_mul (c h)
    apply ed.congr_deriv
    change c h*(Real.exp (rho h t)*deriv (rho h) t)=_
    rw [show deriv (rho h) t=2+ell h (a t)*u t+D h (B t) by linarith only [eq]]
    dsimp [e]; ring
end KrylovAnalysis.SignedLift
