module
public import Krylov.SignedRecoveryOrbit
public import Krylov.MixedElevatedSigns

/-! Nonconstant periodic displacement and the subsequential limits of the
physical signed masses and of the GMRES weights. -/
@[expose] public section
noncomputable section
open Filter Polynomial Set
open scoped BigOperators Topology
namespace ForsytheKrylov.SignedRecovery
open KrylovAnalysis ProofProject
variable {ι : Type*} [Fintype ι]

omit [Fintype ι] in
private theorem closed_weak_sign (x : ι → ℝ) : IsClosed {v | Signed.WeakSign x v} := by
  change IsClosed ({v : ι → ℝ | ∀ i, 0≤v i/x i} ∪ {v : ι → ℝ | ∀ i, v i/x i≤0})
  simp only [ofPred_forall]
  exact (isClosed_iInter fun i ↦ isClosed_le continuous_const ((continuous_apply i).div_const _)).union
    (isClosed_iInter fun i ↦ isClosed_le ((continuous_apply i).div_const _) continuous_const)

private theorem limit_mass {s : ℕ} {x : ι → ℝ} {m : ℕ → ι → ℝ}
    (hr : ∀ᶠ k in atTop, regular s x (m k) ∧ regular s x (generalMonicSquaredWeightMap s x (m k)) ∧
      m (k+1)=generalMonicSquaredWeightMap s x (generalMonicSquaredWeightMap s x (m k)))
    {v : ι → ℝ} {j : ℕ → ℕ} (hj : StrictMono j)
    (hv : Tendsto (fun k ↦ m (j k)) atTop (𝓝 v)) : (∑ i, v i)=1 ∧ Signed.WeakSign x v := by
  have unit : ∀ᶠ k in atTop, (∑ i, m (k+1) i)=1 := by
    filter_upwards [hr] with k hk
    rw [hk.2.2]
    simp only [generalMonicSquaredWeightMap,←Finset.sum_div]
    exact div_self hk.2.1.2.2
  obtain ⟨N,hN⟩ := eventually_atTop.mp unit
  have un : ∀ᶠ k in atTop, (∑ i, m k i)=1 := by
    refine eventually_atTop.mpr ⟨N+1,fun k hk ↦ ?_⟩
    simpa only [show k-1+1=k by omega] using hN (k-1) (by omega)
  have hconst : Tendsto (fun k ↦ ∑ i, m (j k) i) atTop (𝓝 1) :=
    tendsto_const_nhds.congr' ((hj.tendsto_atTop.eventually un).mono fun _ h ↦ h.symm)
  refine ⟨tendsto_nhds_unique (tendsto_finsetSum _ fun i _ ↦ tendsto_pi_nhds.mp hv i) hconst,
    (closed_weak_sign x).mem_of_tendsto hv ?_⟩
  filter_upwards [hj.tendsto_atTop.eventually hr] with k hk
  exact hk.1.1.elim (fun h ↦ Or.inl fun i ↦ (h i).le) (fun h ↦ Or.inr fun i ↦ (h i).le)

variable {E : Type*} [MetricSpace E]

omit [Fintype ι] in
/-- Each phase of the continuous periodic orbit occurs in the original
signed measures under a recovery map continuous at zero scale. -/
theorem signed_phase {N : ℕ} {period φ : ℝ} (hN : 1≤N) (hT : 0<period)
    {γ : ℝ → E} (hγ : Continuous γ) (hper : Function.Periodic γ period)
    {z : ℕ → E} (hshadow : Tendsto (fun k ↦ dist (γ (logClock N k+φ)) (z k)) atTop (𝓝 0))
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop (𝓝 0))
    (ψ : ℝ × E → ι → ℝ) (t : ℝ) (hψ : ContinuousAt ψ (0,γ t)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      Tendsto (fun k ↦ ψ (scale (j k),z (j k))) atTop (𝓝 (ψ (0,γ t))) := by
  obtain ⟨j,hj,hγj⟩ := logProfile (φ:=φ) hN hT hγ hper t
  have hlim := hγj.congr_dist (hshadow.comp hj.tendsto_atTop)
  exact ⟨j,hj,hψ.tendsto.comp ((hscale.comp hj.tendsto_atTop).prodMk_nhds hlim)⟩

/-- An exact two-restart orbit approaching a visible periodic boundary phase
determines the positive spectral data of a true mixed GMRES orbit. -/
theorem spectral_of_shadow [Nonempty ι] {s N : ℕ} (hs : 0<s)
    (card : Fintype.card ι=s+4)
    {x : ι → ℝ} (hx : Function.Injective x) (hz : ∀ i, x i≠0)
    (hneg : ∃ i, x i<0) (hpos : ∃ i, 0<x i)
    {period φ : ℝ} (hN : 1≤N) (hT : 0<period)
    {γ : ℝ → E} (hγ : Continuous γ) (hper : Function.Periodic γ period)
    {z : ℕ → E} (hshadow : Tendsto (fun k ↦ dist (γ (logClock N k+φ)) (z k)) atTop (𝓝 0))
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop (𝓝 0))
    (ψ : ℝ × E → ι → ℝ) (hψ : ∀ t, ContinuousAt ψ (0,γ t))
    (hvis : ∃ t u, ψ (0,γ t)≠ψ (0,γ u))
    (hr : let m := fun k ↦ ψ (scale k,z k)
          let T := generalMonicSquaredWeightMap s x
          ∀ᶠ k in atTop, regular s x (m k) ∧ regular s x (T (m k)) ∧ m (k+1)=T (T (m k))) :
    Nonempty (MixedRealization.SpectralData s) := by
  let m := fun k ↦ ψ (scale k,z k)
  dsimp only at hr
  obtain ⟨t,u,htu⟩ := hvis
  obtain ⟨j,hj,hmj⟩ := signed_phase hN hT hγ hper hshadow hscale ψ t (hψ t)
  obtain ⟨l,hl,hml⟩ := signed_phase hN hT hγ hper hshadow hscale ψ u (hψ u)
  obtain ⟨ut,st⟩ := limit_mass hr hj hmj
  obtain ⟨uu,su⟩ := limit_mass hr hl hml
  obtain ⟨hne,ht,hu⟩ := Signed.differentLimits (m:=m) (k:=j) (l:=l) hz ut uu st su htu hmj hml
  apply spectral_data hs card hx hz hneg hpos m hr
  rintro ⟨v,hv⟩
  exact hne ((tendsto_nhds_unique ht (hv.comp hj.tendsto_atTop)).trans
    (tendsto_nhds_unique hu (hv.comp hl.tendsto_atTop)).symm)

/-- Every core coordinate detects the recovery displacement as long as
the two phase polynomials have nonzero product at the node. -/
theorem phase_injective {s : ℕ} (ξ : Fin (s+1+1) → ℝ) (hξ : Function.Injective ξ)
    (Q : ℝ[X]) (i : Fin (s+1+1)) (hne : Q.eval (ξ i)≠0) :
    Function.Injective (fun a ↦ Signed.phaseMass ξ a Q i) := by
  intro a b hab
  unfold Signed.phaseMass at hab
  have hd : (Lagrange.nodal Finset.univ ξ).derivative.eval (ξ i)≠0 := by
    rw [Mixed.nodalDerivative_eval]
    exact Mixed.nodalDerivative_ne_zero hξ i
  exact sub_right_inj.mp (mul_right_cancel₀ hne ((div_left_inj' hd).mp hab))

end ForsytheKrylov.SignedRecovery
