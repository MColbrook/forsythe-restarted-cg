module
public import Krylov.SignedRecoveryRaw
public import Krylov.SignedRecoveryShadow
public import Krylov.SignedRecoveryCoordinates

/-! A shadow eventually meets every local condition that holds near the
entire periodic orbit. This permits open chart and sign conditions to be
verified at zero scale. -/
@[expose] public section
noncomputable section
open Filter Set Polynomial
open scoped Topology BigOperators
namespace ForsytheKrylov.SignedRecovery
open RestartedCG ProofProject KrylovAnalysis

theorem eventual_on_profile {E : Type*} [MetricSpace E] {N : ℕ} {period φ : ℝ}
    (hT : 0<period) {γ : ℝ → E} (hγ : Continuous γ) (hper : Function.Periodic γ period)
    {z : ℕ → E} (hshadow : Tendsto (fun k ↦ dist (γ (logClock N k+φ)) (z k)) atTop (𝓝 0))
    {sc : ℕ → ℝ} (hc : Tendsto sc atTop (𝓝 0)) (hn : ∀ᶠ k in atTop, sc k ≠ 0)
    {P : ℝ × E → Prop}
    (h : ∀ t : ℝ, ∀ᶠ v in 𝓝 (0,γ t), v.1≠0 → P v) :
    ∀ᶠ k in atTop, P (sc k,z k) := by
  by_contra nh
  obtain ⟨j,hj,hjbad⟩ := extraction_of_frequently_atTop (not_eventually.mp nh)
  obtain ⟨v,⟨t,rfl⟩,i,hi,prof⟩ := (hper.compact_of_continuous hT.ne' hγ).tendsto_subseq
    (fun k ↦ mem_range_self (logClock N (j k)+φ))
  have mon := hj.comp hi
  have lim : Tendsto (fun k ↦ z (j (i k))) atTop (𝓝 (γ t)) := prof.congr_dist (hshadow.comp mon.tendsto_atTop)
  have good := ((hc.comp mon.tendsto_atTop).prodMk_nhds lim).eventually (h t)
  obtain ⟨k,hk⟩ := (good.and (mon.tendsto_atTop.eventually hn)).exists
  exact hjbad (i k) (hk.1 hk.2)

theorem continuous_scaledMass {s : ℕ} (q : ℝ) (w : RawCoreChart s → Fin (s+2) → ℝ)
    (z : GenericWeightedState s) (hw : ContinuousAt w ((q,z.1),0)) :
    ContinuousAt (fun p : ℝ × GenericWeightedState s ↦ scaledMass w q p.1 p.2) (0,z) := by
  let inc (p : ℝ × GenericWeightedState s) : RawCoreChart s := ((q,p.2.1),p.1 • p.2.2.1)
  let ext (p : ℝ × GenericWeightedState s) := p.1^2 • p.2.2.2
  have ci : Continuous inc := by dsimp [inc]; fun_prop
  have ei : Continuous ext := by dsimp [ext]; fun_prop
  have hcore : ContinuousAt (w ∘ inc) (0,z) := hw.comp_of_eq ci.continuousAt (by simp [inc])
  apply continuousAt_pi.mpr
  intro i; cases i with
  | inl j =>
    change ContinuousAt (fun p ↦ (1-∑ i,ext p i)*w (inc p) j) (0,z)
    exact (continuousAt_const.sub (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp ei).continuousAt).mul
      ((continuous_apply j).continuousAt.comp hcore)
  | inr i => exact ((continuous_apply i).comp ei).continuousAt

set_option maxHeartbeats 1000000 in
theorem sign_scaledMass {s : ℕ} (ξ : Fin (s+2) → ℝ) (η : Fin 2 → ℝ)
    (q : ℝ) (w : RawCoreChart s → Fin (s+2) → ℝ) (z : GenericWeightedState s)
    (hw : ContinuousAt w ((q,z.1),0))
    (hsign : Signed.SameSign (Sum.elim ξ η) (Sum.elim (w ((q,z.1),0)) z.2.2)) :
    ∀ᶠ p : ℝ × GenericWeightedState s in 𝓝 (0,z), p.1≠0 →
      Signed.SameSign (Sum.elim ξ η) (scaledMass w q p.1 p.2) := by
  let inc (p : ℝ × GenericWeightedState s) : RawCoreChart s := ((q,p.2.1),p.1 • p.2.2.1)
  let raw (p : ℝ × GenericWeightedState s) := Sum.elim (w (inc p)) p.2.2.2
  have ci : Continuous inc := by dsimp [inc]; fun_prop
  have cW : ContinuousAt (w ∘ inc) (0,z) := hw.comp_of_eq ci.continuousAt (by simp [inc])
  have cr : ContinuousAt raw (0,z) := by
    refine continuousAt_pi.mpr (fun i ↦ ?_)
    cases i with
    | inl i => exact (continuous_apply i).continuousAt.comp cW
    | inr i => change ContinuousAt (fun p : ℝ × GenericWeightedState s ↦ p.2.2.2 i) _; fun_prop
  have ep (i : Fin 2) : Continuous (fun p : ℝ × GenericWeightedState s ↦ p.2.2.2 i) :=
    (continuous_apply i).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have cn : Continuous (fun p : ℝ × GenericWeightedState s ↦ 1-∑ i : Fin 2,p.1^2*p.2.2.2 i) :=
    continuous_const.sub (continuous_finsetSum _ fun i _ ↦ (continuous_fst.pow 2).mul (ep i))
  have pos : ∀ᶠ p : ℝ × GenericWeightedState s in 𝓝 (0,z), 0 < 1-∑ i : Fin 2,p.1^2*p.2.2.2 i :=
    (continuousAt_const (x:=(0,z)) (y:=(0:ℝ))).eventually_lt (cn.continuousAt (x:=(0,z)))
    (show (0:ℝ)<1-∑ i : Fin 2,(0 : ℝ)^2*z.2.2 i by simp)
  have hzero : raw (0,z)=Sum.elim (w ((q,z.1),0)) z.2.2 := by simp [raw,inc]
  have sgn := open_sign (ξ:=Sum.elim ξ η) cr (hzero.symm ▸ hsign)
  filter_upwards [pos,sgn] with p hmass ratios h
  let mult : BareFullNodes s → ℝ := Sum.elim (fun _ ↦ 1-∑ i : Fin 2,p.1^2*p.2.2.2 i) (fun _ ↦ p.1^2)
  have hm (i) : 0 < mult i := by
    cases i with
    | inl _ => exact hmass
    | inr _ => exact sq_pos_of_ne_zero h
  have heq (i) : scaledMass w q p.1 p.2 i/Sum.elim ξ η i=mult i*(raw p i/Sum.elim ξ η i) := by
    cases i with
    | inl i =>
      change ((1-∑ j : Fin 2,p.1^2*p.2.2.2 j)*w (inc p) i)/ξ i=
        (1-∑ j : Fin 2,p.1^2*p.2.2.2 j)*(w (inc p) i/ξ i)
      ring
    | inr i => change (p.1^2*p.2.2.2 i)/η i=p.1^2*(p.2.2.2 i/η i); ring
  exact ratios.elim (fun h ↦ Or.inl fun i ↦ (heq i).symm ▸ mul_pos (hm i) (h i))
    (fun h ↦ Or.inr fun i ↦ (heq i).symm ▸ mul_neg_of_pos_of_neg (hm i) (h i))

end ForsytheKrylov.SignedRecovery
