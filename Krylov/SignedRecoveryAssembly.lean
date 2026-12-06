module
public import Krylov.SignedRecoveryPeriodic
public import Krylov.SignedRecoverySlice
public import Krylov.SignedRecoveryTube

/-! A periodic solution in the cylinder of the signed weighted expansion
gives a physical mixed-sign GMRES counterexample. -/
@[expose] public section
noncomputable section
open Filter Set
open scoped Topology
namespace ForsytheKrylov.SignedRecovery
open RestartedCG ProofProject

theorem from_cylinder {s : ℕ} (hs : 4 ≤ s)
    (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ) (c : ℝ → ℝ)
    (H : ℝ → Polynomial ℝ) (w : RawCoreChart s → Fin (s+2) → ℝ)
    (g : ℝ × GenericWeightedState s → GenericWeightedState s)
    (q : ℝ) (hc : 0<c q) (inj : Function.Injective (Sum.elim (ξ q) (η q)))
    (hn : ∀ i, Sum.elim (ξ q) (η q) i≠0)
    (neg : ∃ i, Sum.elim (ξ q) (η q) i<0) (pos : ∃ i, 0<Sum.elim (ξ q) (η q) i)
    {period : ℝ} (hT : 0<period) {γ : ℝ → GenericWeightedState s}
    (hper : Function.Periodic γ period) (vis : ∃ t u, (γ t).1≠(γ u).1)
    (sheets : ∀ t, Sheet hs ξ η c H w q (γ t))
    (ode : ∀ t, HasDerivAt γ (genericWeightedLeading s g (q,γ t)) t)
    (D : Set (ℝ × ℝ)) (hD : IsOpen D) (tube : ∀ t, (q,(γ t).1) ∈ D)
    (ag : ∀ y : ℝ × GenericWeightedState s, (y.1,y.2.1) ∈ D → AnalyticAt ℝ g y)
    (expansion : ∀ K : Set (ℝ × GenericWeightedState s), IsCompact K →
      (∀ y ∈ K, (y.1,y.2.1) ∈ D) →
      ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ 1 ≤ N ∧ ∀ n ≥ N, ∀ y ∈ K,
        let raw := bareRawRestart s hs ξ η c H w ∘ rawWeightedInput s
        let e := genericWeightedDefect s raw g n
        AnalyticAt ℝ e y ∧ ‖e y‖ ≤ C/(n : ℝ)^2 ∧ ‖fderiv ℝ e y‖ ≤ C/(n : ℝ)^2) :
    Nonempty (MixedRealization.SpectralData s) := by
  let raw := bareRawRestart s hs ξ η c H w ∘ rawWeightedInput s
  let V := (fun z : GenericWeightedState s ↦ (q,z.1)) ⁻¹' D
  have hV : IsOpen V := hD.preimage (continuous_const.prodMk continuous_fst)
  have ct : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦ (ode t).continuousAt
  obtain ⟨U,hU,mem,reg,bd⟩ := slice_bounds raw g q hV (fun x hx ↦ ag (q,x) hx)
    (fun K hk hin ↦ expansion K hk (fun y hy ↦ by
      obtain ⟨hq,hv⟩ := hin y hy
      change (q,y.2.1) ∈ D at hv
      simpa only [hq] using hv))
    (hper.compact_of_continuous hT.ne' ct) (fun _ ⟨t,e⟩ ↦ e ▸ tube t)
  exact spectral_of_periodic hs ξ η c H w q hc inj hn neg pos hT hper vis sheets U _
    hU reg (fun t ↦ ⟨mem (mem_range_self t),ode t⟩) bd

end ForsytheKrylov.SignedRecovery
