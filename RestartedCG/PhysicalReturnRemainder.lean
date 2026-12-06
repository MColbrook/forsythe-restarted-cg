module

public import RestartedCG.PhysicalReturnRemainderStatement
public import RestartedCG.RealizedReturnRescaling
public import ProofProject.AnalyticHadamardJetDivisionExtensions
public import ProofProject.SpectralCriticalOrientation

@[expose] public section


namespace RestartedCG

open ProofProject Filter
open scoped Topology

/-- Divide the exponential increment by its first two Taylor terms. -/
private theorem exists_analytic_expSecondOrder :
    ∃ Q : ℝ → ℝ, AnalyticAt ℝ Q 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℝ), Real.exp t = 1 + t + t ^ 2 * Q t := by
  let F : ℝ × ℝ → ℝ := fun x ↦ Real.exp x.2 - 1 - x.2
  have hF (x : ℝ × ℝ) : AnalyticAt ℝ F x :=
    ((analyticAt_rexp.comp (f := Prod.snd) analyticAt_snd).sub analyticAt_const).sub analyticAt_snd
  obtain ⟨Q, hQ, hEq⟩ := exists_analyticAt_sq_factor_last_at (hF (0, 0))
    (Eventually.of_forall (fun p : ℝ ↦ by simp [F]))
    (Eventually.of_forall (fun p : ℝ ↦ by
      have he := AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice (hF (p, 0))
      change (fderiv ℝ F (p, 0)) (0, 1) = deriv (fun t : ℝ ↦ F (p, t)) 0 at he
      rw [he]
      have hd := (((Real.hasDerivAt_exp 0).sub_const 1).sub (hasDerivAt_id 0)).deriv
      change deriv (fun t : ℝ ↦ Real.exp t - 1 - t) 0 = Real.exp 0 - 1 at hd
      simpa only [F, Real.exp_zero, sub_self] using hd))
  have harg : AnalyticAt ℝ (fun t : ℝ ↦ ((0 : ℝ), t)) 0 := analyticAt_const.prod analyticAt_id
  have hQa : AnalyticAt ℝ (fun t ↦ Q (0, t)) 0 := hQ.comp (f := fun t : ℝ ↦ ((0 : ℝ), t)) harg
  refine ⟨fun t ↦ Q (0, t), hQa, ?_⟩
  filter_upwards [harg.continuousAt.tendsto.eventually hEq] with t ht
  change Real.exp t - 1 - t = t ^ 2 * Q (0, t) at ht
  linarith only [ht]

private theorem analyticStateCoordinate {ι P : Type*} [Fintype ι] [NormedAddCommGroup P]
    [NormedSpace ℝ P] {f : P → ι → ℝ} {x : P} (hf : AnalyticAt ℝ f x) (i : ι) :
    AnalyticAt ℝ (fun p ↦ f p i) x :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).analyticAt (f x)).comp hf

theorem physicalReturnRemainder : physicalReturnRemainderStatement := by
  intro s configuration
  dsimp only
  let source := configuration.regular.source
  let base := ((source.parameter, source.germ.equilibrium source.restart_ge_two source.parameter), (0 : ℝ))
  let Point := (ℝ × (Fin (s + 3) → ℝ)) × ℝ
  obtain ⟨R, _r, _C, _hr, _hC, hR, _hRbound, hLog⟩ := realizedLogReturnRescaling s configuration
  obtain ⟨Q, hQ, hQeq⟩ := exists_analytic_expSecondOrder
  let G : Point → Fin (s + 3) → ℝ := fun x ↦ spectralLeadingJoint source x.1
  let e : Point → Fin 2 → ℝ := fun x g ↦ source.germ.amplitude x.1.1 g *
    Real.exp (scalarHopfStatePhi x.1.2 g)
  let v : Point → Fin 2 → ℝ := fun x g ↦ scalarHopfStatePhi (G x) g + x.2 * scalarHopfStatePhi (R x) g
  let inc : Point → Fin 2 → ℝ := fun x g ↦ x.2 * v x g
  let S : Point → Fin (s + 3) → ℝ := fun x ↦ scalarHopfStateJoin source.restart_ge_two
    (scalarHopfStateA (R x)) (scalarHopfStateU (R x)) (scalarHopfStateB (R x))
    (fun g ↦ e x g * (scalarHopfStatePhi (R x) g + (v x g) ^ 2 * Q (inc x g)))
  have hG : AnalyticAt ℝ G base := by
    have h : AnalyticAt ℝ (spectralLeadingJoint source) base.1 := by
      simpa only [base, spectralLeadingJoint, source.hopf_parameter, source.hopf_equilibrium_eq,
        source.hopf_field_eq] using source.hopfFamily.field_analyticAt
    exact h.comp (f := Prod.fst) analyticAt_fst
  have hphiG (g : Fin 2) : AnalyticAt ℝ (fun x ↦ scalarHopfStatePhi (G x) g) base :=
    analyticStateCoordinate hG ⟨s + 1 + g, by omega⟩
  have hphiR (g : Fin 2) : AnalyticAt ℝ (fun x ↦ scalarHopfStatePhi (R x) g) base :=
    analyticStateCoordinate hR ⟨s + 1 + g, by omega⟩
  have hv (g : Fin 2) : AnalyticAt ℝ (fun x ↦ v x g) base :=
    (hphiG g).add (analyticAt_snd.mul (hphiR g))
  have hinc (g : Fin 2) : AnalyticAt ℝ (fun x ↦ inc x g) base := analyticAt_snd.mul (hv g)
  have he (g : Fin 2) : AnalyticAt ℝ (fun x ↦ e x g) base := by
    have hpar : AnalyticAt ℝ (fun x : Point ↦ x.1.1) base :=
      analyticAt_fst.comp (f := Prod.fst) analyticAt_fst
    have hA : AnalyticAt ℝ (fun q : ℝ ↦ source.germ.amplitude q g) source.parameter :=
      source.amplitude_analyticAt g
    have hamplitude : AnalyticAt ℝ (fun x : Point ↦ source.germ.amplitude x.1.1 g) base :=
      hA.comp_of_eq hpar rfl
    have hZ : AnalyticAt ℝ (fun x : Point ↦ x.1.2) base :=
      analyticAt_snd.comp (f := Prod.fst) analyticAt_fst
    have hphi := analyticStateCoordinate hZ ⟨s + 1 + g, by omega⟩
    exact hamplitude.mul hphi.rexp'
  have hS : AnalyticAt ℝ S base := by
    have hA := analyticStateCoordinate hR (0 : Fin (s + 3))
    have hU := analyticStateCoordinate hR (1 : Fin (s + 3))
    have hB : AnalyticAt ℝ (fun x ↦ scalarHopfStateB (R x)) base := by
      apply AnalyticAt.pi
      intro j
      exact analyticStateCoordinate hR ⟨j + 2, by omega⟩
    have hE : AnalyticAt ℝ (fun x g ↦ e x g * (scalarHopfStatePhi (R x) g +
        (v x g) ^ 2 * Q (inc x g))) base := by
      apply AnalyticAt.pi
      intro g
      have hQi : AnalyticAt ℝ (fun x ↦ Q (inc x g)) base :=
        hQ.comp_of_eq (hinc g) (by simp [inc, base])
      exact (he g).mul ((hphiR g).add (((hv g).pow 2).mul hQi))
    exact (scalarHopfStateJoinCLM source.restart_ge_two).analyticAt _ |>.comp
      (f := fun x ↦ ((scalarHopfStateA (R x), scalarHopfStateU (R x)),
        (scalarHopfStateB (R x), fun g ↦ e x g *
          (scalarHopfStatePhi (R x) g + (v x g) ^ 2 * Q (inc x g)))))
      ((hA.prod hU).prod (hB.prod hE))
  obtain ⟨r, C, hr, hC, hball, _hLipschitz⟩ := AnalyticAt.exists_uniform_value_fderiv_closedBall hS
  refine ⟨S, r, C, hr, hC, hS, hball, ?_⟩
  have hincNear : ∀ᶠ x in 𝓝 base, ∀ g,
      Real.exp (inc x g) = 1 + inc x g + inc x g ^ 2 * Q (inc x g) := by
    apply eventually_all.mpr
    intro g
    have h' : Tendsto (fun x ↦ inc x g) (𝓝 base) (𝓝 0) := by
      simpa [inc, base] using (hinc g).continuousAt.tendsto
    exact h'.eventually hQeq
  filter_upwards [hLog, hincNear] with x hx hs
  intro n hn ht
  have hlog := hx n hn ht
  have hscale : ((n : ℝ) ^ 2)⁻¹ = x.2 ^ 2 := by rw [ht, inv_pow]
  rw [hscale, ← ht] at hlog
  rw [hlog]
  apply scalarHopfState_ext source.restart_ge_two
  · change _ = scalarHopfStateA (twoRestartLogExternalToPhysical source x.1.1 x.1.2) +
      x.2 * scalarHopfStateA (physicalEulerVelocity source x.1.1 x.1.2) + x.2 ^ 2 * scalarHopfStateA (S x)
    simp only [twoRestartLogExternalToPhysical, physicalEulerVelocity, S,
      scalarHopfStateA_stateJoin]
    rfl
  · change _ = scalarHopfStateU (twoRestartLogExternalToPhysical source x.1.1 x.1.2) +
      x.2 * scalarHopfStateU (physicalEulerVelocity source x.1.1 x.1.2) + x.2 ^ 2 * scalarHopfStateU (S x)
    simp only [twoRestartLogExternalToPhysical, physicalEulerVelocity, S,
      scalarHopfStateU_stateJoin]
    rfl
  · funext j
    change _ = scalarHopfStateB (twoRestartLogExternalToPhysical source x.1.1 x.1.2) j +
      x.2 * scalarHopfStateB (physicalEulerVelocity source x.1.1 x.1.2) j + x.2 ^ 2 * scalarHopfStateB (S x) j
    simp only [twoRestartLogExternalToPhysical, physicalEulerVelocity, S,
      scalarHopfStateB_stateJoin]
    rfl
  · funext g
    have hφ : scalarHopfStatePhi (x.1.2 + x.2 • G x + x.2 ^ 2 • R x) g =
        scalarHopfStatePhi x.1.2 g + inc x g := by
      simp [scalarHopfStatePhi, inc, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    change scalarHopfStatePhi
        (twoRestartLogExternalToPhysical source x.1.1 (x.1.2 + x.2 • G x + x.2 ^ 2 • R x)) g = _
    have hl : scalarHopfStatePhi
        (twoRestartLogExternalToPhysical source x.1.1 (x.1.2 + x.2 • G x + x.2 ^ 2 • R x)) g =
          e x g * Real.exp (inc x g) := by
      simp only [twoRestartLogExternalToPhysical, scalarHopfStatePhi_stateJoin, hφ, Real.exp_add, e, mul_assoc]
    rw [hl, hs g]
    change _ = scalarHopfStatePhi (twoRestartLogExternalToPhysical source x.1.1 x.1.2) g +
      x.2 * scalarHopfStatePhi (physicalEulerVelocity source x.1.1 x.1.2) g + x.2 ^ 2 * scalarHopfStatePhi (S x) g
    simp only [twoRestartLogExternalToPhysical, physicalEulerVelocity, scalarHopfStatePhi_stateJoin,
      S, inc, v, e, G]
    ring

end RestartedCG

#print axioms RestartedCG.physicalReturnRemainder
