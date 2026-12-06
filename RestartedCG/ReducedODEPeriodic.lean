module

public import RestartedCG.PeriodicLinear
public import RestartedCG.ReducedODERecovery
public import RestartedCG.ReducedODEPeriodicStatement

@[expose] public section


namespace RestartedCG

open scoped BigOperators

private theorem periodic_deriv {f : ℝ → ℝ} {T : ℝ} (hper : Function.Periodic f T)
    (hf : Differentiable ℝ f) : Function.Periodic (deriv f) T := by
  intro t
  have hshift : f ∘ (fun s : ℝ ↦ s + T) = f := funext hper
  have h := (hf (t + T)).hasDerivAt.comp t ((hasDerivAt_id t).add_const T)
  change HasDerivAt (f ∘ (fun s : ℝ ↦ s + T)) (deriv f (t + T) * 1) t at h
  rw [hshift] at h
  simpa using h.deriv.symm

theorem reducedODEPeriodic : reducedODEPeriodicStatement := by
  intro n T a rho κ β A ell v V D X nodes κprime ellPrime k₀ k
  dsimp only
  intro hT haPer hrPer hv hV hκne hNodes hκ hEll ha hr hk₀ hk hX hDD hA hR
  let u : ℝ → ℝ := fun t ↦ deriv a t / κ (a t)
  let e : Fin 2 → ℝ → ℝ := fun h t ↦ Real.exp (rho h t)
  let L : ℝ → Fin n → ℝ := fun t ↦ u t ^ 2 • v (a t) + ∑ g : Fin 2, e g t • V g (a t)
  have haDer := periodic_deriv haPer ha
  have hrDer (h : Fin 2) := periodic_deriv (hrPer h) (hr h)
  have huPer : Function.Periodic u T := by
    intro t
    simp only [u, haDer t, haPer t]
  have hePer (h : Fin 2) : Function.Periodic (e h) T := by
    intro t
    simp only [e, hrPer h t]
  refine ⟨huPer, hePer, (fun h t ↦ Real.exp_pos (rho h t)), ?_⟩
  have hLPer : Function.Periodic L T := by
    intro t
    simp only [L, huPer t, haPer t]
    congr 1
    apply Finset.sum_congr rfl
    intro g _
    rw [hePer g t]
  have huCont : Continuous u := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact ((hA t).div ((hκ t).comp t (ha t).hasDerivAt) (hκne t)).continuousAt
  have hLCont : Continuous L := by
    exact ((huCont.pow 2).smul (hv.comp ha.continuous)).add
      (continuous_finsetSum _ fun g _ ↦
        (Real.continuous_exp.comp (hr g).continuous).smul ((hV g).comp ha.continuous))
  obtain ⟨B, ⟨hBPer, hB⟩, hBUnique⟩ :=
    ForsytheCG.periodicLinearSolution (Fin n → ℝ) L T hT hLCont hLPer
  let error : Fin 2 → ℝ → ℝ := fun h t ↦ deriv (rho h) t - 2 - ell h (a t) * u t - D h (B t)
  have hlocal (t : ℝ) := reducedODERecovery n t a B rho κ β A ell v V D X nodes
    (κprime (a t)) (fun h ↦ ellPrime h (a t)) (k₀ (a t)) (fun h ↦ k h (a t))
    (hκne t) (hNodes t) (hκ t) (hEll t) (ha t).hasDerivAt (hk₀ t) (hk t) (hX t) (hDD t)
    (hA t) (hR t) (by simpa only [L, u, e, add_assoc] using hB t)
  have herrorZero (h : Fin 2) : error h = 0 := by
    have herrorPer : Function.Periodic (error h) T := by
      intro t
      simp only [error, hrDer h t, haPer t, huPer t, hBPer t]
    exact ForsytheCG.periodicLinearUniqueness ℝ 0 (error h) 0 T hT herrorPer
      (fun _ ↦ rfl) (fun t ↦ by simpa using (hlocal t).2 h)
      (fun t ↦ by simpa using hasDerivAt_const t (0 : ℝ))
  refine ⟨B, ⟨hBPer, ?_⟩, ?_⟩
  · intro t
    have haVel : κ (a t) * u t = deriv a t := by
      dsimp only [u]
      field_simp [hκne t]
    refine ⟨(ha t).hasDerivAt.congr_deriv haVel.symm, (hlocal t).1, hB t, ?_⟩
    intro h
    have hvel : deriv (rho h) t = 2 + ell h (a t) * u t + D h (B t) := by
      have hh := congrFun (herrorZero h) t
      change deriv (rho h) t - 2 - ell h (a t) * u t - D h (B t) = 0 at hh
      linarith
    have hd := (Real.hasDerivAt_exp (rho h t)).comp t (hr h t).hasDerivAt
    simpa only [e, Function.comp_def, hvel] using hd
  · intro C hC
    exact hBUnique C ⟨hC.1, fun t ↦ (hC.2 t).2.2.1⟩

end RestartedCG

#print axioms RestartedCG.reducedODEPeriodic
