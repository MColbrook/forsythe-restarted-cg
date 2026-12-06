module
public import Krylov.SignedRecoveryReturn
public import Krylov.SignedRecoveryLocal
public import RestartedCG.BareRawChartFromFamily

/-! The rescaled signed return consists of two monic restarts. The factor coordinates are measured
from their values on the unperturbed sheet. -/
@[expose] public section
noncomputable section
open Polynomial Filter
open scoped Topology BigOperators
namespace ForsytheKrylov.SignedRecovery
open RestartedCG ProofProject KrylovAnalysis

theorem raw_inverse {s : ℕ} (hs : 4 ≤ s) (ξ : ℝ → Fin (s+2) → ℝ)
    (c : ℝ → ℝ) (H : ℝ → ℝ[X]) (q a : ℝ) (w : RawCoreChart s → Fin (s+2) → ℝ)
    (wa : AnalyticAt ℝ w ((q,a),0))
    (hd : DifferentiableAt ℝ (bareCoreFactorCoordinates s (by omega) (ξ q)) (w ((q,a),0)))
    (hr : ∀ᶠ x in 𝓝 ((q,a),0), (∑ i,w x i)=1 ∧
      bareCoreFactorCoordinates s (by omega) (ξ x.1.1) (w x) =
        bareCoreFactorState s x.1.2 (x.2 ⟨0,by omega⟩) (bareRawFactorC s hs c x) (bareRawFactorH s hs H x)) :
    let D := bareCoreFactorCoordinates s (by omega) (ξ q)
    ∀ᶠ m in 𝓝 (w ((q,a),0)), (∑ i,m i)=1 →
      w ((q,(D m).1),(D m).2-bareRawBaseline s c H q)=m := by
  let β := bareRawBaseline s c H q
  let D := bareCoreFactorCoordinates s (show 2 ≤ s by omega) (ξ q)
  let base : ℝ × (Fin s → ℝ) := (a,β)
  let inc (u : ℝ × (Fin s → ℝ)) : RawCoreChart s := ((q,u.1),u.2-β)
  have b : inc base=((q,a),0) := by simp [base,inc]
  have ai : AnalyticAt ℝ inc base := (analyticAt_const.prod analyticAt_fst).prod (analyticAt_snd.sub analyticAt_const)
  have ha := wa.comp_of_eq ai b
  have atb : (w ∘ inc) base=w ((q,a),0) := congrArg w b
  have hi := (show Tendsto inc (𝓝 base) (𝓝 ((q,a),0)) from b ▸ ai.continuousAt).eventually hr
  have hread : ∀ᶠ u in 𝓝 base, D ((w ∘ inc) u)=u := by
    filter_upwards [hi] with u hu
    refine hu.2.trans (Prod.ext (by rfl) ?_)
    rw [bareRawAffineFactorState s hs c H]
    change β+(u.2-β)=u.2
    abel
  have undo := core_other_inverse ha (atb.symm ▸ hd) (hi.mono fun _ h ↦ h.1) hread
  simpa only [atb,Function.comp_apply,inc,β,D] using undo

def scaledMass {s : ℕ} (w : RawCoreChart s → Fin (s+2) → ℝ) (q : ℝ) (t : ℝ) (z : GenericWeightedState s) :=
  bareFullWeights s (w ((q,z.1),t • z.2.1)) (t^2 • z.2.2)

def rawDecoder {s : ℕ} (hs : 4 ≤ s) (ξ : ℝ → Fin (s+2) → ℝ)
    (c : ℝ → ℝ) (H : ℝ → ℝ[X]) (y : ℝ × (Fin (s+2) → ℝ)) :
    ℝ × (Fin s → ℝ) :=
  let D := bareCoreFactorCoordinates s (by omega) (ξ y.1) y.2
  (D.1,D.2-bareRawBaseline s c H y.1)

theorem raw_joint_inverse {s : ℕ} (hs : 4 ≤ s) (ξ : ℝ → Fin (s+2) → ℝ)
    (c : ℝ → ℝ) (H : ℝ → ℝ[X]) (q a : ℝ) (w : RawCoreChart s → Fin (s+2) → ℝ)
    (wa : AnalyticAt ℝ w ((q,a),0))
    (hd : DifferentiableAt ℝ (rawDecoder hs ξ c H) (q,w ((q,a),0)))
    (hr : ∀ᶠ x in 𝓝 ((q,a),0), (∑ i,w x i)=1 ∧
      bareCoreFactorCoordinates s (by omega) (ξ x.1.1) (w x) =
        bareCoreFactorState s x.1.2 (x.2 ⟨0,by omega⟩) (bareRawFactorC s hs c x) (bareRawFactorH s hs H x)) :
    ∀ᶠ y in 𝓝 (q,w ((q,a),0)), (∑ i,y.2 i)=1 →
      w ((y.1,(rawDecoder hs ξ c H y).1),(rawDecoder hs ξ c H y).2)=y.2 := by
  let inc (z : ℝ × (ℝ × (Fin s → ℝ))) : RawCoreChart s := ((z.1,z.2.1),z.2.2)
  let base : ℝ × (ℝ × (Fin s → ℝ)) := (q,a,0)
  have ha : AnalyticAt ℝ inc base := (analyticAt_fst.prod (analyticAt_fst.comp analyticAt_snd)).prod
    (analyticAt_snd.comp analyticAt_snd)
  have hw := wa.comp_of_eq ha rfl
  have h := ha.continuousAt.tendsto.eventually hr
  apply core_other_inverse_param hw hd (h.mono fun _ hz ↦ hz.1)
  filter_upwards [h] with z h
  change ((bareCoreFactorCoordinates s _ (ξ z.1) (w (inc z))).1,
    (bareCoreFactorCoordinates s _ (ξ z.1) (w (inc z))).2-bareRawBaseline s c H z.1)=z.2
  rw [show bareCoreFactorCoordinates s _ (ξ z.1) (w (inc z))=_ from h.2]
  refine Prod.ext ?_ ?_
  · rfl
  rw [bareRawAffineFactorState s hs c H]
  change bareRawBaseline s c H z.1+z.2.2-bareRawBaseline s c H z.1=z.2.2
  abel

def step {s : ℕ} (hs : 4 ≤ s) (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ)
    (c : ℝ → ℝ) (H : ℝ → ℝ[X]) (w : RawCoreChart s → Fin (s+2) → ℝ) (q : ℝ) (n : ℕ)
    (y : GenericWeightedState s) :=
  genericWeightedReturn s ((bareRawRestart s hs ξ η c H w) ∘ rawWeightedInput s)
    n ((q,y),(n : ℝ)⁻¹)

/-- Unscaling the actual weighted return at the new index cancels its two
normalisation factors exactly, one power on the factor vector and two on
the external masses. -/
theorem unscale {s : ℕ} (hs : 4 ≤ s) (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ)
    (c : ℝ → ℝ) (H : ℝ → ℝ[X]) (w : RawCoreChart s → Fin (s+2) → ℝ) (q : ℝ) (n : ℕ)
    (z : GenericWeightedState s) :
    let x := Sum.elim (ξ q) (η q)
    let T := generalMonicSquaredWeightMap s x
    let src := scaledMass w q (n : ℝ)⁻¹ z
    let tgt := T (T src)
    let D := bareCoreFactorCoordinates s (by omega) (ξ q) (bareNormalizedCore s tgt)
    scaledMass w q ((n+1 : ℕ) : ℝ)⁻¹ (step hs ξ η c H w q n z)=
      bareFullWeights s (w ((q,D.1),D.2-bareRawBaseline s c H q)) (fun i ↦ tgt (.inr i)) := by
  let R := bareRawRestart s hs ξ η c H w (rawWeightedInput s ((q,z),(n : ℝ)⁻¹))
  change bareFullWeights s
    (w ((q,R.1),((n+1 : ℕ):ℝ)⁻¹ • (((n : ℝ)+1) • R.2.1)))
    ((((n+1 : ℕ):ℝ)⁻¹)^2 • (((n : ℝ)+1)^2 • R.2.2))=_
  have h : (n:ℝ)+1≠0 := by positivity
  rw [Nat.cast_add,Nat.cast_one,smul_smul,inv_mul_cancel₀ h,one_smul,smul_smul,
    ←mul_pow,inv_mul_cancel₀ h,one_pow,one_smul]
  rfl

end ForsytheKrylov.SignedRecovery
