module
public import Krylov.SignedRecoveryAssembly
/-! Choice of a mixed-sign witness after the critical neighborhoods for
the sign, factor coordinates and Euler estimate have all been fixed. -/
@[expose] public section
noncomputable section
open Filter Set Polynomial
open scoped Topology
namespace ForsytheKrylov.SignedRecovery
open RestartedCG ProofProject

theorem open_nodes {ι : Type} [Fintype ι] {E : Type} [TopologicalSpace E]
    (x : E → ι → ℝ) (b : E) (cx : ∀ i, ContinuousAt (fun u ↦ x u i) b)
    (hi : Function.Injective (x b)) (hc : ∀ i, x b i≠0)
    (hn : ∃ i, x b i<0) (hp : ∃ i,0<x b i) :
    ∀ᶠ u in 𝓝 b, Function.Injective (x u) ∧ (∀ i,x u i≠0) ∧
      (∃ i,x u i<0) ∧ ∃ i,0<x u i := by
  obtain ⟨m,hm⟩ := hn
  obtain ⟨p,hp⟩ := hp
  have neq (i j : ι) : ∀ᶠ u in 𝓝 b, i≠j → x u i≠x u j := by
    by_cases h : i=j
    · exact .of_forall fun _ hh ↦ (hh h).elim
    exact ((cx i).sub (cx j)).eventually_ne (sub_ne_zero.mpr (hi.ne h)) |>.mono
      fun _ h _ ↦ sub_ne_zero.mp h
  have dis := eventually_all.mpr fun i ↦ eventually_all.mpr (neq i)
  filter_upwards [dis,eventually_all.mpr (fun i ↦ (cx i).eventually_ne (hc i)),
    (cx m).eventually_lt continuousAt_const hm,continuousAt_const.eventually_lt (cx p) hp] with u h h₀ n p₀
  exact ⟨fun {i j} hu ↦ by_contra fun h' ↦ h i j h' hu,h₀,⟨m,n⟩,⟨p,p₀⟩⟩

theorem from_local_family {s : ℕ} (hs : 4 ≤ s)
    (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ) (c : ℝ → ℝ) (H : ℝ → ℝ[X])
    (w : RawCoreChart s → Fin (s+2) → ℝ) (g : ℝ × GenericWeightedState s → GenericWeightedState s)
    (q₀ a₀ : ℝ) (e₀ : Fin 2 → ℝ)
    (cx : ∀ i, ContinuousAt (fun r ↦ ξ r i) q₀) (ce : ∀ i, ContinuousAt (fun r ↦ η r i) q₀)
    (cc : ContinuousAt c q₀) (hc : 0<c q₀)
    (hi : Function.Injective (Sum.elim (ξ q₀) (η q₀))) (hn : ∀ i,Sum.elim (ξ q₀) (η q₀) i≠0)
    (hneg : ∃ i,Sum.elim (ξ q₀) (η q₀) i<0) (hpos : ∃ i,0<Sum.elim (ξ q₀) (η q₀) i)
    (sheets : ∀ᶠ y : ℝ × ℝ × (Fin 2 → ℝ) in 𝓝 (q₀,a₀,e₀), ∀ B : Fin s → ℝ,
       Sheet hs ξ η c H w y.1 (y.2.1,B,y.2.2))
    (D : Set (ℝ × ℝ)) (hD : IsOpen D) (d₀ : (q₀,a₀) ∈ D)
    (ag : ∀ y : ℝ × GenericWeightedState s, (y.1,y.2.1) ∈ D → AnalyticAt ℝ g y)
    (expansion : ∀ K : Set (ℝ × GenericWeightedState s), IsCompact K →
      (∀ y ∈ K, (y.1,y.2.1) ∈ D) →
      ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ 1 ≤ N ∧ ∀ n ≥ N, ∀ y ∈ K,
        let raw := bareRawRestart s hs ξ η c H w ∘ rawWeightedInput s
        let e := genericWeightedDefect s raw g n
        AnalyticAt ℝ e y ∧ ‖e y‖ ≤ C/(n : ℝ)^2 ∧ ‖fderiv ℝ e y‖ ≤ C/(n : ℝ)^2)
    (orbit : ∀ W ∈ 𝓝 (q₀,a₀,e₀), ∃ (q T : ℝ) (γ : ℝ → GenericWeightedState s),
      0<T ∧ Function.Periodic γ T ∧ (∀ t, (q,(γ t).1,(γ t).2.2) ∈ W ∧
      HasDerivAt γ (genericWeightedLeading s g (q,γ t)) t) ∧ (γ 0).1≠(γ (T/2)).1) :
    Nonempty (MixedRealization.SpectralData s) := by
  let x := fun r ↦ Sum.elim (ξ r) (η r)
  have cont i : ContinuousAt (fun r ↦ x r i) q₀ := by
    cases i with | inl i => exact cx i | inr i => exact ce i
  let b := (q₀,a₀,e₀)
  have fst : ContinuousAt (fun y : ℝ × ℝ × (Fin 2 → ℝ) ↦ y.1) b := continuousAt_fst
  have qa : ContinuousAt (fun y : ℝ × ℝ × (Fin 2 → ℝ) ↦ (y.1,y.2.1)) b :=
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt
  have all := sheets.and ((qa.tendsto.eventually (hD.mem_nhds d₀)).and
    (fst.tendsto.eventually ((continuousAt_const.eventually_lt cc hc).and (open_nodes x q₀ cont hi hn hneg hpos))))
  obtain ⟨q,T,γ,hT,per,rng,dist⟩ := orbit _ all
  have h := (rng 0).1.2.2
  exact from_cylinder hs ξ η c H w g q h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hT per
    ⟨0,T/2,dist⟩ (fun t ↦ (rng t).1.1 _) (fun t ↦ (rng t).2) D hD (fun t ↦ (rng t).1.2.1) ag expansion

end ForsytheKrylov.SignedRecovery
