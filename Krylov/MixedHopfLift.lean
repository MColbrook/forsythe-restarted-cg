module
public import RestartedCG.ReducedODERecovery
public import RestartedCG.PeriodicLinear
public import RestartedCG.PeriodicTail

/-! Reconstruction of the eliminated velocities and core coordinates for
signed exponential masses. The pointwise quotient calculation is adapted
from RestartedCG.ReducedODERecovery by Colbrook, Stepaniants and Townsend. -/
@[expose] public section
noncomputable section
namespace KrylovAnalysis.SignedLift
open RestartedCG Filter
open scoped BigOperators Topology

theorem pointwise :
  ∀ (n : ℕ) (t : ℝ) (a : ℝ → ℝ) (B : ℝ → (Fin n → ℝ))
    (rho e : Fin 2 → ℝ → ℝ) (κ β : ℝ → ℝ)
    (A ell : Fin 2 → ℝ → ℝ) (v : ℝ → Fin n → ℝ)
    (V : Fin 2 → ℝ → Fin n → ℝ) (D : Fin 2 → (Fin n → ℝ) →L[ℝ] ℝ)
    (X : Fin 2 → ℝ → ℝ) (nodes : Fin 2 → ℝ)
    (κprime : ℝ) (ellPrime : Fin 2 → ℝ) (k₀ : ℝ) (k : Fin 2 → ℝ),
    let u : ℝ → ℝ := fun s ↦ deriv a s / κ (a s)
    let error : Fin 2 → ℝ → ℝ := fun h s ↦
      deriv (rho h) s - 2 - ell h (a s) * u s - D h (B s)
    κ (a t) ≠ 0 → (∀ h, nodes h ≠ a t) →
    HasDerivAt κ κprime (a t) →
    (∀ h, HasDerivAt (ell h) (ellPrime h) (a t)) →
    HasDerivAt a (deriv a t) t →
    κ (a t) ^ 2 * k₀ = κ (a t) * (κprime + β (a t)) →
    (∀ h, κ (a t) ^ 2 * k h =
      κ (a t) * ellPrime h + ell h (a t) * β (a t) + D h (v (a t))) →
    (∀ g, κ (a t) * A g (a t) = 2 * X g (a t)) →
    (∀ h g, D h (V g (a t)) + ell h (a t) * A g (a t) =
      2 * reducedDivDiff (X g) (a t) (nodes h)) →
    HasDerivAt (deriv a)
      (deriv a t + 2 * (∑ g : Fin 2, e g t * X g (a t)) +
        k₀ * (deriv a t) ^ 2) t →
    (∀ h, HasDerivAt (deriv (rho h))
      (deriv (rho h) t + 2 * ((∑ g : Fin 2,
        e g t * reducedDivDiff (X g) (a t) (nodes h)) - 1) +
        k h * (deriv a t) ^ 2) t) →
    HasDerivAt B (B t + (u t ^ 2) • v (a t) +
      ∑ g : Fin 2, e g t • V g (a t)) t →
    HasDerivAt u (u t + β (a t) * u t ^ 2 +
      ∑ g : Fin 2, A g (a t) * e g t) t ∧
    (∀ h, HasDerivAt (error h) (error h t) t) := by
  intro n t a B rho e κ β A ell v V D X nodes κprime ellPrime k₀ k
  dsimp only
  intro hκne _hNodes hκ hEll ha hk₀ hk hX hDD hA hR hB
  let u : ℝ → ℝ := fun s ↦ deriv a s / κ (a s)
  have hk₀' : κ (a t) * k₀ = κprime + β (a t) := by
    apply mul_left_cancel₀ hκne
    calc
      κ (a t) * (κ (a t) * k₀) = κ (a t) ^ 2 * k₀ := by ring
      _ = κ (a t) * (κprime + β (a t)) := hk₀
  have hκu : κ (a t) * u t = deriv a t := by
    dsimp only [u]
    field_simp [hκne]
  have hforceA : κ (a t) * (∑ g : Fin 2, A g (a t) * e g t) =
      2 * (∑ g : Fin 2, e g t * X g (a t)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro g _
    rw [← mul_assoc, hX]
    ring
  have hu : HasDerivAt u (u t + β (a t) * u t ^ 2 +
      ∑ g : Fin 2, A g (a t) * e g t) t := by
    apply (hA.div (hκ.comp t ha) hκne).congr_deriv
    simp only [Function.comp_apply]
    rw [← hforceA, ← hκu]
    field_simp [hκne]
    nlinarith only [congrArg (fun z : ℝ ↦ u t ^ 2 * z) hk₀']
  refine ⟨hu, ?_⟩
  intro h
  have hObs := (D h).hasFDerivAt.comp_hasDerivAt t hB
  apply ((((hR h).sub_const 2).sub ((hEll h).comp t ha |>.mul hu)).sub hObs).congr_deriv
  simp only [Function.comp_apply]
  have hforce :
      2 * (∑ g : Fin 2, e g t * reducedDivDiff (X g) (a t) (nodes h)) =
        (∑ g : Fin 2, e g t * D h (V g (a t))) +
        ell h (a t) * (∑ g : Fin 2, A g (a t) * e g t) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro g _
    rw [show 2 * (e g t * reducedDivDiff (X g) (a t) (nodes h)) =
      e g t * (2 * reducedDivDiff (X g) (a t) (nodes h)) by ring, ← hDD]
    ring
  rw [mul_sub, hforce]
  change _ = deriv (rho h) t - 2 - ell h (a t) * u t - D h (B t)
  have hB' : (D h) (B t + (deriv a t / κ (a t)) ^ 2 • v (a t) +
       ∑ g : Fin 2, e g t • V g (a t)) =
      D h (B t) + u t ^ 2 * D h (v (a t)) +
       ∑ g : Fin 2, e g t * D h (V g (a t)) := by
    simp [u, map_add, map_smul]
  rw [hB', ← hκu]
  nlinarith only [congrArg (fun z : ℝ ↦ u t ^ 2 * z) (hk h)]

private theorem periodic_derivative {f : ℝ → ℝ} {T : ℝ} (h : Function.Periodic f T)
    (hd : ∀ t, DifferentiableAt ℝ f t) : Function.Periodic (deriv f) T := by
  intro t
  have hstep := ((hd (t+T)).hasDerivAt).comp t ((hasDerivAt_id' t).add_const T)
  have he : (f ∘ (fun x : ℝ => x+T))=f := funext h
  simpa [he] using hstep.deriv.symm

/-- Every periodic reduced solution lifts to the full field. The two
constants multiplying the exponentials may have either sign. -/
theorem lift {n : ℕ} (T : ℝ) (hT : 0<T) (a : ℝ → ℝ) (rho : Fin 2 → ℝ → ℝ)
    (c : Fin 2 → ℝ) (κ β : ℝ → ℝ) (A ell : Fin 2 → ℝ → ℝ)
    (v : ℝ → Fin n → ℝ) (V : Fin 2 → ℝ → Fin n → ℝ)
    (D : Fin 2 → (Fin n → ℝ) →L[ℝ] ℝ) (X : Fin 2 → ℝ → ℝ)
    (nodes : Fin 2 → ℝ) (k₀ : ℝ → ℝ) (k : Fin 2 → ℝ → ℝ)
    (aper : Function.Periodic a T) (rper : ∀ h, Function.Periodic (rho h) T)
    (ad : ∀ t, DifferentiableAt ℝ a t) (rd : ∀ h t, DifferentiableAt ℝ (rho h) t)
    (kn : ∀ t, κ (a t)≠0) (hn : ∀ h t,nodes h≠a t)
    (kd : ∀ t, DifferentiableAt ℝ κ (a t)) (ld : ∀ h t, DifferentiableAt ℝ (ell h) (a t))
    (k0eq : ∀ t,κ (a t)^2*k₀ (a t)=κ (a t)*(deriv κ (a t)+β (a t)))
    (keq : ∀ h t,κ (a t)^2*k h (a t)=κ (a t)*deriv (ell h) (a t)+ell h (a t)*β (a t)+D h (v (a t)))
    (xa : ∀ g t,κ (a t)*A g (a t)=2*X g (a t))
    (dd : ∀ h g t,D h (V g (a t))+ell h (a t)*A g (a t)=2*reducedDivDiff (X g) (a t) (nodes h)) :
    let u := fun t => deriv a t/κ (a t)
    let e := fun g t => c g*Real.exp (rho g t)
    let L := fun t => u t^2 • v (a t) + ∑ g : Fin 2, e g t • V g (a t)
    Continuous L →
    (∀ t, HasDerivAt (deriv a) (deriv a t+2*(∑ g, e g t*X g (a t))+k₀ (a t)*(deriv a t)^2) t) →
    (∀ h t,HasDerivAt (deriv (rho h)) (deriv (rho h) t+2*((∑ g, e g t*reducedDivDiff (X g) (a t) (nodes h))-1)
      + k h (a t)*(deriv a t)^2) t) →
    ∃ B : ℝ → Fin n → ℝ, Function.Periodic B T ∧ Function.Periodic u T ∧
      (∀ g, Function.Periodic (e g) T) ∧ ∀ t,
      HasDerivAt a (κ (a t)*u t) t ∧ HasDerivAt B (B t+L t) t ∧
      HasDerivAt u (u t+β (a t)*u t^2+∑ g, A g (a t)*e g t) t ∧
      ∀ h, HasDerivAt (e h) (e h t*(2+ell h (a t)*u t+D h (B t))) t := by
  intro u e L hcont ha hr
  have ud := periodic_derivative aper ad
  have up : Function.Periodic u T := by intro t; dsimp [u]; rw [ud t,aper t]
  have ep (h) : Function.Periodic (e h) T := by intro t; dsimp [e]; rw [rper h t]
  have lp : Function.Periodic L T := by
    intro t; dsimp only [L]; rw [up t,aper t]
    congr 1
    exact Finset.sum_congr rfl (fun g _ => by rw [ep g t])
  obtain ⟨B,⟨per,B'⟩,_⟩ := ForsytheCG.periodicLinearSolution _ L T hT hcont lp
  let err := fun h t => deriv (rho h) t-2-ell h (a t)*u t-D h (B t)
  have calc' (t) := pointwise n t a B rho e κ β A ell v V D X nodes (deriv κ (a t))
    (fun h => deriv (ell h) (a t)) (k₀ (a t)) (fun h => k h (a t)) (kn t) (fun h => hn h t)
    (kd t).hasDerivAt (fun h => (ld h t).hasDerivAt) (ad t).hasDerivAt (k0eq t) (fun h => keq h t)
    (fun g => xa g t) (fun h g => dd h g t) (ha t) (fun h => hr h t) (by simpa only [L,add_assoc] using B' t)
  have vanish (h) : err h=0 := by
    have periodic : Function.Periodic (err h) T := by
      intro t; dsimp only [err]; rw [periodic_derivative (rper h) (rd h) t,aper t,up t,per t]
    apply ForsytheCG.periodicLinearUniqueness ℝ (fun _ => 0) (err h) 0 T hT periodic
      (fun _ => rfl)
    · intro t; simpa only [add_zero] using (calc' t).2 h
    · intro t
      change HasDerivAt (fun _ : ℝ => (0:ℝ)) (0+0) t
      simpa using (hasDerivAt_const t (0:ℝ))
  refine ⟨B,per,up,ep,?_⟩
  intro t
  refine ⟨(ad t).hasDerivAt.congr_deriv (by dsimp [u]; field_simp [kn t]),B' t,(calc' t).1,?_⟩
  intro h
  have zero : deriv (rho h) t-2-ell h (a t)*u t-D h (B t)=0 := congrFun (vanish h) t
  have he := ((rd h t).hasDerivAt.exp).const_mul (c h)
  apply he.congr_deriv
  dsimp [e]
  rw [show deriv (rho h) t = 2+ell h (a t)*u t+D h (B t) by linarith only [zero]]
  ring
end KrylovAnalysis.SignedLift
