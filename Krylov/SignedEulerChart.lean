module
public import Krylov.SignedEulerCompact
public import Krylov.SignedRecoveryCore
public import Krylov.SignedRecoveryIdentity

/-! Signed mass-one core coordinates in the finite real coefficient spaces
used for the actual two-restart map. The core sheet is affine in its root. -/
@[expose] public section
noncomputable section
open Polynomial ProofProject Filter RestartedCG KrylovAnalysis
open scoped Topology BigOperators
namespace ForsytheKrylov.SignedEuler

private theorem variation_eq {m : ℕ} (hm : 0 < m) (v : Fin m → ℝ) :
    coreFactorVariation m v = twoRestartLowerVariationPolynomial v := by
  let f := twoRestartLowerVariationPolynomial v
  let F : degreeLT ℝ m := ⟨f,mem_degreeLT.mpr (degree_le_natDegree.trans_lt
    (by exact_mod_cast twoRestartLowerVariationPolynomial_natDegree_lt hm v))⟩
  have eq : degreeLTEquiv ℝ m F=v := funext fun j =>
    twoRestartLowerVariationPolynomial_coeff_fin v j
  rw [←eq,coreFactorVariation,LinearEquiv.symm_apply_apply]
  exact congrArg (fun v => twoRestartLowerVariationPolynomial v) eq.symm

/-- Coordinates of the two restarts at fixed nodes. On the corresponding neighbourhood of the
weights, both Gram determinants and both orthogonal factors are identified. -/
theorem raw_chart {s : ℕ} (hs : 4 ≤ s) (ξ : Fin (s+2) → ℝ)
    (P Q H : ℝ[X]) (a₀ c : ℝ) (hξ : Function.Injective ξ) (hx0 : ∀ i,ξ i≠0)
    (hP : IsMonicOfDegree P s) (hQ : IsMonicOfDegree Q s) (hH : IsMonicOfDegree H (s-2))
    (hco : IsCoprime P Q) (hc : 0 < c) (hM : P*Q=C c+Lagrange.nodal Finset.univ ξ*H)
    (hSign : Signed.SameSign ξ (Signed.phaseMass ξ a₀ Q)) :
    let p₀ : RawCoreChart s := ((0,a₀),0)
    let iU : Fin s := ⟨0,by omega⟩
    ∃ w : RawCoreChart s → Fin (s+2) → ℝ, AnalyticAt ℝ w p₀ ∧
      (∀ q a : ℝ,w ((q,a),0)=Signed.phaseMass ξ a Q) ∧
      ∀ᶠ x in 𝓝 p₀,
        let D := canonicalMonicPolynomial s ξ (w x)
        let w₁ := generalMonicSquaredWeightMap s ξ (w x)
        let Dplus := canonicalMonicPolynomial s ξ w₁
        let cX := bareRawFactorC s hs (fun _ => c) x
        let HX := bareRawFactorH s hs (fun _ => H) x
        (∑ i,w x i)=1 ∧ (finiteMomentGram s ξ (w x)).det≠0 ∧ (finiteMomentGram s ξ w₁).det≠0 ∧
        D*Dplus=bareCoreFactorProduct s ξ x.1.2 (x.2 iU) cX HX ∧
        bareCoreFactorCoordinates s (by omega) ξ (w x)=bareCoreFactorState s x.1.2 (x.2 iU) cX HX ∧
        (x.2=0 → D=P ∧ Dplus=Q) := by
  dsimp only
  let p₀ : RawCoreChart s := ((0,a₀),0)
  let z₀ : GenericCoreCoordinates s := (a₀,0,c,0)
  let Z (x : RawCoreChart s) : GenericCoreCoordinates s :=
    (x.1.2,x.2 ⟨0,by omega⟩,c+x.2 ⟨1,by omega⟩,fun j => x.2 ⟨j.val+2,by omega⟩)
  have ZA : AnalyticAt ℝ Z p₀ := by
    have hb (i : Fin s) : AnalyticAt ℝ (fun x : RawCoreChart s => x.2 i) p₀ :=
      (analyticAt_pi_iff.mp analyticAt_snd) i
    exact (analyticAt_snd.comp analyticAt_fst).prod ((hb _).prod
      ((analyticAt_const.add (hb _)).prod (analyticAt_pi_iff.mpr fun j => hb _)))
  have zsheet (q a : ℝ) : Z ((q,a),0)=(a,0,c,0) := by simp [Z]; rfl
  have Z0 : Z p₀=z₀ := zsheet _ _
  obtain ⟨split,w,hsp,_,hwa,hsheet,hnear⟩ := SignedRecovery.core_chart ξ P Q H a₀ c hs hξ hP hQ hH hco hc hM
  let W := w ∘ Z
  have WA : AnalyticAt ℝ W p₀ := hwa.comp_of_eq ZA Z0
  have Wsheet (q a : ℝ) : W ((q,a),0)=Signed.phaseMass ξ a Q := by
    change w (Z _)=_; rw [zsheet]; exact (hsheet a).2
  have Wsign : ∀ᶠ x in 𝓝 p₀, Signed.SameSign ξ (W x) := by
    have hratio (i : Fin (s+2)) : ContinuousAt (fun x => W x i/ξ i) p₀ :=
      ((continuous_apply i).continuousAt.comp WA.continuousAt).div_const _
    have h0 : Signed.SameSign ξ (W p₀) := (Wsheet 0 a₀).symm ▸ hSign
    rcases h0 with h0|h0
    · exact (Filter.eventually_all.mpr fun i => (hratio i).eventually (lt_mem_nhds (h0 i))).mono fun _ h => Or.inl h
    · exact (Filter.eventually_all.mpr fun i => (hratio i).eventually (gt_mem_nhds (h0 i))).mono fun _ h => Or.inr h
  refine ⟨W,WA,Wsheet,?_⟩
  have hpull := ZA.continuousAt.tendsto
  rw [Z0] at hpull
  filter_upwards [hpull.eventually hnear,Wsign] with x hx sg
  let z := Z x
  let D := P+coreFactorVariation s (split z).1
  let Dplus := Q+coreFactorVariation s (split z).2
  let cx := bareRawFactorC s hs (fun _ => c) x
  let Hx := bareRawFactorH s hs (fun _ => H) x
  obtain ⟨hfac,hd,hdp,hcx,hne,hv,hw,_⟩ := hx
  have prod : D*Dplus=bareCoreFactorProduct s ξ x.1.2 (x.2 ⟨0,by omega⟩) cx Hx := by
    have hvary := variation_eq (by omega : 0 < s-2) z.2.2.2
    change D*Dplus=genericCoreProduct s (Lagrange.nodal Finset.univ ξ) H z at hfac
    simpa only [genericCoreProduct,hvary,bareCoreFactorProduct,z,Z,cx,Hx,bareRawFactorC,bareRawFactorH] using hfac
  have wrep : W x=bareCoreReconstructedWeights s ξ x.1.2 D := funext hw
  have inv := SignedRecovery.core_inverse hs ξ D Dplus Hx x.1.2 (x.2 ⟨0,by omega⟩) cx
    hξ hx0 hd hdp hcx hne hv (wrep ▸ sg) prod
  dsimp only at inv
  rw [←wrep] at inv
  obtain ⟨h1,h2,h3,dp,qp,hcoord⟩ := inv
  refine ⟨h1,h2,h3,(congrArg₂ (·*·) dp qp).trans prod,hcoord,?_⟩
  intro hzero
  have hz : z=(x.1.2,0,c,0) := by simp [z,Z,hzero]; rfl
  have hzsp : split z=0 := hz ▸ (hsheet x.1.2).1
  simpa [D,Dplus,hzsp,coreFactorVariation] using And.intro dp qp

end ForsytheKrylov.SignedEuler