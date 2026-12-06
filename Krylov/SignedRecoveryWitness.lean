module
public import Krylov.SignedRecoveryProfiles
/-! Recovery of physical GMRES weights from a shadowing orbit of the signed rescaled return. -/
@[expose] public section
noncomputable section
open Filter Polynomial
open scoped Topology BigOperators
namespace ForsytheKrylov.SignedRecovery
open RestartedCG ProofProject KrylovAnalysis

/-- The physical chart hypotheses at each phase of a periodic solution.
They apply to its zero-scale signed measure; the two external entries
in the strict sign test are the rescaled masses. -/
def Sheet {s : ℕ} (hs : 4 ≤ s) (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ)
    (c : ℝ → ℝ) (H : ℝ → ℝ[X]) (w : RawCoreChart s → Fin (s+2) → ℝ)
    (q : ℝ) (z : GenericWeightedState s) : Prop :=
  let b : RawCoreChart s := ((q,z.1),0)
  let w₀ := w b
  let D := canonicalMonicPolynomial s (ξ q) w₀
  let w₁ := generalMonicSquaredWeightMap s (ξ q) w₀
  let D₁ := canonicalMonicPolynomial s (ξ q) w₁
  AnalyticAt ℝ w b ∧
    (∀ᶠ r in 𝓝 b, (∑ i,w r i)=1 ∧
      bareCoreFactorCoordinates s (by omega) (ξ r.1.1) (w r)=
      bareCoreFactorState s r.1.2 (r.2 ⟨0,by omega⟩) (bareRawFactorC s hs c r) (bareRawFactorH s hs H r)) ∧
    (finiteMomentGram s (ξ q) w₀).det≠0 ∧ (finiteMomentGram s (ξ q) w₁).det≠0 ∧
    (∀ i,D.eval (ξ q i)*D₁.eval (ξ q i)=c q) ∧
    (∀ i,D.eval (η q i)*D₁.eval (η q i)=-(c q)) ∧
    Signed.SameSign (Sum.elim (ξ q) (η q)) (Sum.elim w₀ z.2.2)

private theorem scaled_zero {s : ℕ} (q : ℝ) (w : RawCoreChart s → Fin (s+2) → ℝ)
    (v : GenericWeightedState s) :
    scaledMass w q 0 v=bareFullWeights s (w ((q,v.1),0)) 0 := by simp [scaledMass]

/-- Reconstruction of a real diagonal GMRES example from a periodic shadow of the rescaled return
in signed exterior mass coordinates. -/
theorem spectral_of_raw {s N : ℕ} (hs : 4 ≤ s) (hN : 1≤N)
    (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ) (c : ℝ → ℝ) (H : ℝ → ℝ[X])
    (w : RawCoreChart s → Fin (s+2) → ℝ) (q : ℝ) (hc : 0<c q)
    (inj : Function.Injective (Sum.elim (ξ q) (η q))) (hn : ∀ i, Sum.elim (ξ q) (η q) i≠0)
    (neg : ∃ i, Sum.elim (ξ q) (η q) i<0) (pos : ∃ i, 0<Sum.elim (ξ q) (η q) i)
    {period φ : ℝ} (hT : 0<period) {γ : ℝ → GenericWeightedState s}
    (hγ : Continuous γ) (hper : Function.Periodic γ period) (vis : ∃ t u, (γ t).1≠(γ u).1)
    (sheets : ∀ t, Sheet hs ξ η c H w q (γ t))
    {z : ℕ → GenericWeightedState s}
    (hz : ∀ᶠ k in atTop, z (k+1)=step hs ξ η c H w q (N+k) (z k))
    (hshadow : Tendsto (fun k ↦ dist (γ (logClock N k+φ)) (z k)) atTop (𝓝 0)) :
    Nonempty (MixedRealization.SpectralData s) := by
  let sc (k : ℕ) := ((N+k : ℕ):ℝ)⁻¹
  have lim : Tendsto sc atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      (show Tendsto (fun k : ℕ ↦ N+k) atTop atTop by simpa [Nat.add_comm N] using tendsto_add_atTop_nat N))
  have scnz (k) : sc k≠0 := inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  let ψ (v : ℝ × GenericWeightedState s) := scaledMass w q v.1 v.2
  let x := Sum.elim (ξ q) (η q)
  let T := generalMonicSquaredWeightMap s x
  let dec := bareCoreFactorCoordinates s (show 2 ≤ s by omega) (ξ q)
  let lift (r : ℝ × (Fin s → ℝ)) := w ((q,r.1),r.2-bareRawBaseline s c H q)
  have aψ t : ContinuousAt ψ (0,γ t) := continuous_scaledMass q w _ (sheets t).1.continuousAt
  have visible : ∃ t u, ψ (0,γ t)≠ψ (0,γ u) := by
    obtain ⟨t,u,htu⟩ := vis
    refine ⟨t,u,fun hh ↦ htu ?_⟩
    have cw : w ((q,(γ t).1),0)=w ((q,(γ u).1),0) := by
      funext i
      simpa [ψ,scaledMass,bareFullWeights] using congrFun hh (Sum.inl i)
    have rd (v : ℝ) : (dec (w ((q,(γ v).1),0))).1=(γ v).1 :=
      congrArg Prod.fst ((sheets v).2.1.self_of_nhds.2)
    exact (rd t).symm.trans ((congrArg (fun y ↦ (dec y).1) cw).trans (rd u))
  have properties : ∀ᶠ k in atTop,
      regular s x (ψ (sc k,z k)) ∧ regular s x (T (ψ (sc k,z k))) ∧
      let m := T (T (ψ (sc k,z k)))
      bareFullWeights s (lift (dec (bareNormalizedCore s m))) (fun i ↦ m (.inr i))=m := by
    apply eventual_on_profile hT hγ hper hshadow lim (.of_forall scnz)
      (P:=fun v ↦ regular s x (ψ v) ∧ regular s x (T (ψ v)) ∧
        let m := T (T (ψ v))
        bareFullWeights s (lift (dec (bareNormalizedCore s m))) (fun i ↦ m (.inr i))=m)
    intro t
    let a := (γ t).1
    let core := w ((q,a),0)
    obtain ⟨wa,chart,g₀,g₁,cp,ep,sg⟩ := sheets t
    have mass : (∑ i,core i)=1 := chart.self_of_nhds.1
    have en := (bareCoreTwoCycle s (ξ q) core (c q) (by omega) hc.ne' mass g₀ g₁ cp).1
    have da := bareCoreFactorChartAnalytic (Fin (s+2) → ℝ) s (by omega) (fun _ ↦ ξ q) id core
      (fun _ ↦ analyticAt_const) (fun i ↦ (ContinuousLinearMap.proj i : (Fin (s+2) → ℝ) →L[ℝ] ℝ).analyticAt _) g₀ g₁
      (show canonicalMonicEnergy s (ξ q) core≠0 by rw [en]; exact hc.ne')
    have bk := raw_inverse hs ξ c H q a w wa da.differentiableAt chart
    have ret := physical_return (show 2 ≤ s by omega) (ξ q) core (η q) lift (c q) hc mass g₀ g₁ ⟨cp,ep⟩ bk
    have base : ψ (0,γ t)=bareFullWeights s core 0 := scaled_zero _ _ _
    have ev := (base ▸ (aψ t).tendsto).eventually ret
    have signs := sign_scaledMass (ξ q) (η q) q w (γ t) wa.continuousAt sg
    filter_upwards [ev,signs] with v hv hsign hzero
    exact ⟨(hv.1 (hsign hzero)).1,(hv.1 (hsign hzero)).2,hv.2⟩
  apply spectral_of_shadow (by omega : 0<s) (by simp) inj hn neg pos
    hN hT hγ hper hshadow lim ψ aψ visible
  filter_upwards [properties,hz] with k h up
  refine ⟨h.1,h.2.1,?_⟩
  change scaledMass w q ((N+(k+1) : ℕ):ℝ)⁻¹ (z (k+1))=T (T (ψ (sc k,z k)))
  rw [up,←Nat.add_assoc,unscale]
  exact h.2.2

end ForsytheKrylov.SignedRecovery
