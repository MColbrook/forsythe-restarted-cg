module
public import Krylov.SignedRecoveryWitness
public import Krylov.ShadowResult

/-! The exact signed restart orbit is obtained from the prescribed-phase
shadowing theorem of the supplement. -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace ForsytheKrylov.SignedRecovery
open RestartedCG ProofProject KrylovAnalysis

theorem spectral_of_periodic {s : ℕ} (hs : 4 ≤ s)
    (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ) (c : ℝ → ℝ) (H : ℝ → Polynomial ℝ)
    (w : RawCoreChart s → Fin (s+2) → ℝ) (q : ℝ) (hc : 0<c q)
    (inj : Function.Injective (Sum.elim (ξ q) (η q))) (hn : ∀ i, Sum.elim (ξ q) (η q) i≠0)
    (neg : ∃ i, Sum.elim (ξ q) (η q) i<0) (pos : ∃ i, 0<Sum.elim (ξ q) (η q) i)
    {period : ℝ} (hT : 0<period) {γ : ℝ → GenericWeightedState s}
    (hper : Function.Periodic γ period) (vis : ∃ t u, (γ t).1≠(γ u).1)
    (sheets : ∀ t, Sheet hs ξ η c H w q (γ t))
    (U : Set (GenericWeightedState s)) (G : GenericWeightedState s → GenericWeightedState s)
    (hU : IsOpen U) (hG : ContDiffOn ℝ 3 G U) (ode : ∀ t, γ t ∈ U ∧ HasDerivAt γ (G (γ t)) t)
    (est : ∃ C : ℝ, 0 ≤ C ∧ ∃ n₀ : ℕ, 1 ≤ n₀ ∧ ∀ n ≥ n₀,
      let F := step hs ξ η c H w q n
      ContDiffOn ℝ 1 F U ∧ ∀ x ∈ U,
        ‖F x - (x + (n : ℝ)⁻¹ • G x)‖ ≤ C/(n : ℝ)^2 ∧
        ‖fderiv ℝ F x - (1 + (n : ℝ)⁻¹ • fderiv ℝ G x)‖ ≤ C/(n : ℝ)^2) :
    Nonempty (MixedRealization.SpectralData s) := by
  obtain ⟨C,hC,n₀,hn₀,bt⟩ := est
  obtain ⟨N,hN,tail⟩ := fullShadowing _ U G γ period 1 (step hs ξ η c H w q)
    hU hG hT hper ode zero_lt_one (by
      refine ⟨C,hC,n₀,hn₀,?_⟩
      norm_num only [show (1 : ℝ)+1=2 by norm_num,Real.rpow_two]
      exact bt)
  obtain ⟨δ,L,hδ,hL,phase⟩ := tail N le_rfl
  obtain ⟨z,orbit,_⟩ := phase 0
  have ht : Tendsto (fun k : ℕ ↦ N+k) atTop atTop := by
    simpa only [Nat.add_comm N] using tendsto_add_atTop_nat N
  apply spectral_of_raw hs hN ξ η c H w q hc inj hn neg pos (φ:=0) hT
    (continuous_iff_continuousAt.mpr fun t ↦ (ode t).2.continuousAt) hper vis sheets
    (z:=z) (.of_forall fun k ↦ (orbit k).2.1)
  apply squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) (by
    simpa using (((tendsto_rpow_neg_atTop hδ).comp
      (tendsto_natCast_atTop_atTop.comp ht)).const_mul L))
  rw [dist_comm,dist_eq_norm]
  simpa only [logClock,Nat.cast_add] using (orbit k).2.2

end ForsytheKrylov.SignedRecovery
