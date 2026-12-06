module
public import Krylov.SignedRecoveryOrbit
public import RestartedCG.BareFullReturnAnalyticAtCore

/-! Reconstruction of the full signed mass vector, including the two
external nodes, after an actual pair of monic restarts. -/
@[expose] public section
noncomputable section
open Polynomial Filter
open scoped BigOperators Topology
namespace ForsytheKrylov.SignedRecovery
open RestartedCG ProofProject KrylovAnalysis

theorem combine {s : ℕ} (m : BareFullNodes s → ℝ) (hm : ∑ i,m i=1)
    (hc : (∑ i : Fin (s+2),m (.inl i))≠0) :
    bareFullWeights s (bareNormalizedCore s m) (fun i ↦ m (.inr i))=m := by
  have mass : (1-∑ i : Fin 2,m (.inr i))=∑ i : Fin (s+2),m (.inl i) := by
    rw [Fintype.sum_sum_type] at hm; linarith
  funext i; cases i with
  | inl i => change (1-∑ j : Fin 2,m (.inr j))*(m (.inl i)/∑ j : Fin (s+2),m (.inl j))=m (.inl i)
             rw [mass]; field_simp
  | inr i => rfl

/-- Near the signed boundary two-cycle, the exact return can be reconstructed
from its output core coordinates and external masses. A common strict mass
sign relative to the node is preserved at the intermediate restart. -/
theorem physical_return {s : ℕ} (hs : 2 ≤ s) (ξ w : Fin (s+2) → ℝ) (η : Fin 2 → ℝ)
    (W : (ℝ × (Fin s → ℝ)) → Fin (s+2) → ℝ) (c : ℝ) (hc : 0<c)
    (hm : ∑ i,w i=1)
    (hg : (finiteMomentGram s ξ w).det≠0)
    (hg' : (finiteMomentGram s ξ (generalMonicSquaredWeightMap s ξ w)).det≠0)
    (hp : let P := canonicalMonicPolynomial s ξ w
          let Q := canonicalMonicPolynomial s ξ (generalMonicSquaredWeightMap s ξ w)
          (∀ i, P.eval (ξ i)*Q.eval (ξ i)=c) ∧ (∀ i, P.eval (η i)*Q.eval (η i)=-c))
    (hback : ∀ᶠ v in 𝓝 w, (∑ i,v i)=1 → W (bareCoreFactorCoordinates s hs ξ v)=v) :
    let x := Sum.elim ξ η
    let T := generalMonicSquaredWeightMap s x
    let base := bareFullWeights s w 0
    ∀ᶠ m in 𝓝 base,
      (Signed.SameSign x m → regular s x m ∧ regular s x (T m)) ∧
      bareFullWeights s (W (bareCoreFactorCoordinates s hs ξ (bareNormalizedCore s (T (T m)))))
        (fun i ↦ T (T m) (.inr i))=T (T m) := by
  let x := Sum.elim ξ η
  let T := generalMonicSquaredWeightMap s x
  let base := bareFullWeights s w 0
  let w' := generalMonicSquaredWeightMap s ξ w
  let base' := bareFullWeights s w' 0
  let H := canonicalMonicEnergy s x
  have hp₁ := hp.1
  have hp₂ := hp.2
  obtain ⟨e₀,e₁,cycle⟩ := bareCoreTwoCycle s ξ w c (by omega) hc.ne' hm hg hg' hp₁
  obtain ⟨d₀,p₀,f₀,t₀⟩ := bareZeroExtension s ξ w η
  obtain ⟨d₁,_,f₁,t₁⟩ := bareZeroExtension s ξ w' η
  have a0 : (finiteMomentGram s x base).det≠0 := d₀.symm ▸ hg
  have a1 : (finiteMomentGram s x base').det≠0 := d₁.symm ▸ hg'
  have e0 : H base=c := f₀.trans e₀
  have e1 : H base'=c := f₁.trans e₁
  have first : T base=base' := t₀
  have second : T base'=base := t₁.trans (congrArg (fun u ↦ bareFullWeights s u 0) cycle)
  have ct0 := (analyticAt_generalMonicSquaredWeightMap s x a0 (show H base≠0 by rw [e0]; exact hc.ne')).continuousAt
  have ct1 := (analyticAt_generalMonicSquaredWeightMap s x a1 (show H base'≠0 by rw [e1]; exact hc.ne')).continuousAt
  have tw : Tendsto T (𝓝 base) (𝓝 base') := first ▸ ct0
  have tt : Tendsto T (𝓝 base') (𝓝 base) := second ▸ ct1
  have ret : Tendsto (T ∘ T) (𝓝 base) (𝓝 base) := tt.comp tw
  have reg₀ : ∀ᶠ m in 𝓝 base, (finiteMomentGram s x m).det≠0 ∧ 0<H m :=
    ((analyticAt_finiteMomentGram_det s x base).continuousAt.eventually_ne a0).and
      (continuousAt_const.eventually_lt (analyticAt_canonicalMonicEnergy s x a0).continuousAt (e0.symm ▸ hc))
  have reg₁ : ∀ᶠ m in 𝓝 base', (finiteMomentGram s x m).det≠0 ∧ 0<H m :=
    ((analyticAt_finiteMomentGram_det s x base').continuousAt.eventually_ne a1).and
      (continuousAt_const.eventually_lt (analyticAt_canonicalMonicEnergy s x a1).continuousAt (e1.symm ▸ hc))
  have hpoly (i : BareFullNodes s) : (canonicalMonicPolynomial s x base).eval (x i)≠0 := by
    rw [p₀]
    cases i with
    | inl i => exact left_ne_zero_of_mul ((hp₁ i) ▸ hc.ne')
    | inr i => exact left_ne_zero_of_mul ((hp₂ i) ▸ neg_ne_zero.mpr hc.ne')
  have evals : ∀ᶠ m in 𝓝 base, ∀ i, (canonicalMonicPolynomial s x m).eval (x i)≠0 :=
    eventually_all.mpr fun i ↦
      (analyticAt_canonicalMonicPolynomial_eval s x a0 (x i)).continuousAt.eventually_ne (hpoly i)
  let coreSum (v : BareFullNodes s → ℝ) := ∑ i : Fin (s+2),v (.inl i)
  have sm : coreSum base=1 := by simpa [coreSum,base,bareFullWeights] using hm
  have csum : Continuous coreSum := continuous_finsetSum _ (fun i _ ↦ continuous_apply _)
  have bnorm : bareNormalizedCore s base=w := by
    funext i
    change base (.inl i)/coreSum base=w i
    rw [sm,div_one]; simp [base,bareFullWeights]
  have sm0 : coreSum base≠0 := by rw [sm]; exact one_ne_zero
  have ccore : ContinuousAt (bareNormalizedCore s) base :=
    continuousAt_pi.mpr fun i ↦ (continuous_apply _).continuousAt.div csum.continuousAt sm0
  have back := (bnorm ▸ ccore.tendsto).eventually hback
  have norm' := csum.continuousAt.eventually_ne sm0
  filter_upwards [reg₀,tw.eventually reg₁,evals,ret.eventually back,ret.eventually norm'] with m r₀ r₁ he inv mass
  change coreSum (T (T m))≠0 at mass
  have unit : ∑ i,T (T m) i=1 := by
    dsimp only [T,generalMonicSquaredWeightMap]
    rw [←Finset.sum_div]
    exact div_self r₁.2.ne'
  constructor
  · intro sign
    have upd (i) : T m i/x i=(m i/x i)*((canonicalMonicPolynomial s x m).eval (x i)^2/H m) := by
      dsimp [T,H,generalMonicSquaredWeightMap]; ring
    have pos (i) := div_pos (sq_pos_of_ne_zero (he i)) r₀.2
    refine ⟨⟨sign,r₀.1,r₀.2.ne'⟩,?_,r₁.1,r₁.2.ne'⟩
    exact sign.elim (fun h ↦ Or.inl fun i ↦ (upd i).symm ▸ mul_pos (h i) (pos i))
      (fun h ↦ Or.inr fun i ↦ (upd i).symm ▸ mul_neg_of_neg_of_pos (h i) (pos i))
  · have vu : ∑ i,bareNormalizedCore s (T (T m)) i=1 := by
      simp only [bareNormalizedCore,←Finset.sum_div]; exact div_self mass
    change (∑ i,bareNormalizedCore s (T (T m)) i)=1 →
      W (bareCoreFactorCoordinates s hs ξ (bareNormalizedCore s (T (T m))))=bareNormalizedCore s (T (T m)) at inv
    rw [inv vu]
    exact combine _ unit mass

end ForsytheKrylov.SignedRecovery
