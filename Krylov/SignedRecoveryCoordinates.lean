module
public import Krylov.SignedRecoveryCore
public import Krylov.SignedRecoveryIdentity
public import Krylov.SignedRecoveryLocal
public import RestartedCG.BareFullFactorReturnAnalytic

/-! The inverse chart of the actual signed core restarts, parametrised by
the recovery root, the scalar U and the free coefficients of C and H. -/
@[expose] public section
noncomputable section
open Polynomial Filter
open scoped Topology BigOperators
namespace ForsytheKrylov.SignedRecovery
open KrylovAnalysis RestartedCG ProofProject

abbrev Raw (s : ℕ) := ℝ × (Fin s → ℝ)

def unpack {s : ℕ} (hs : 2 ≤ s) (H : ℝ[X]) (z : Raw s) : GenericCoreCoordinates s :=
  (z.1,z.2 ⟨0,by omega⟩,z.2 ⟨1,by omega⟩,fun j ↦ z.2 ⟨j.val+2,by omega⟩-H.coeff j)

private theorem unpack_sheet {s : ℕ} (hs : 2 ≤ s) (H : ℝ[X]) (a c : ℝ) :
    unpack hs H (bareCoreFactorState s a 0 c H)=(a,0,c,0) := by
  simp [unpack,bareCoreFactorState]
  rfl

private theorem unpack_analytic {s : ℕ} (hs : 2 ≤ s) (H : ℝ[X]) (z : Raw s) :
    AnalyticAt ℝ (unpack hs H) z := by
  have proj (i : Fin s) : AnalyticAt ℝ (fun x : Raw s ↦ x.2 i) z :=
    ((ContinuousLinearMap.proj i : (Fin s → ℝ) →L[ℝ] ℝ).analyticAt _).comp analyticAt_snd
  exact analyticAt_fst.prod ((proj _).prod ((proj _).prod (AnalyticAt.pi fun i ↦
    (proj _).sub analyticAt_const)))

private theorem repack {s : ℕ} (hs : 2 ≤ s) (H : ℝ[X]) (z : Raw s) :
    let y := unpack hs H z
    bareCoreFactorState s y.1 y.2.1 y.2.2.1 (H+coreFactorVariation (s-2) y.2.2.2)=z := by
  dsimp only
  refine Prod.ext ?_ ?_
  · rfl
  funext j
  rcases j with ⟨j,hj⟩
  by_cases hz : j=0
  · subst j; simp [bareCoreFactorState,unpack]
  by_cases ho : j=1
  · subst j; simp [bareCoreFactorState,unpack]
  let i : Fin (s-2) := ⟨j-2,by omega⟩
  have coeff (v : Fin (s-2) → ℝ) :
      (coreFactorVariation (s-2) v).coeff i=v i :=
    congrFun ((degreeLTEquiv ℝ (s-2)).apply_symm_apply v) i
  simp only [bareCoreFactorState,hz,ho,ite_false,coeff_add]
  rw [show j-2=i.val from rfl,coeff]
  have hh : (⟨i.val+2,by have := i.isLt; omega⟩ : Fin s)=⟨j,hj⟩ := Fin.ext (by dsimp [i]; omega)
  simp [unpack,hh]

theorem open_sign {ι : Type*} [Fintype ι] {E : Type*} [TopologicalSpace E]
    {W : E → ι → ℝ} {ξ : ι → ℝ} {v : E} (hw : ContinuousAt W v) (h : Signed.SameSign ξ (W v)) :
    ∀ᶠ u in 𝓝 v, Signed.SameSign ξ (W u) := by
  have c (i) : ContinuousAt (fun z ↦ W z i/ξ i) v :=
    ((continuous_apply i).continuousAt.comp hw).div_const _
  rcases h with h | h
  · exact (eventually_all.mpr (fun i ↦ continuousAt_const.eventually_lt (c i) (h i))).mono
      fun _ p ↦ Or.inl p
  · exact (eventually_all.mpr (fun i ↦ (c i).eventually_lt continuousAt_const (h i))).mono
      fun _ p ↦ Or.inr p

/-- Both inverse identities for the same signed core chart. Full spectral
weights in the second identity may be arbitrary nearby unit-mass measures. -/
theorem signed_chart {s : ℕ} (hs : 4 ≤ s) (ξ : Fin (s+2) → ℝ) (P Q H : ℝ[X]) (a₀ C₀ : ℝ)
    (hξ : Function.Injective ξ) (hx0 : ∀ i,ξ i≠0) (hP : IsMonicOfDegree P s)
    (hQ : IsMonicOfDegree Q s) (hH : IsMonicOfDegree H (s-2)) (hcop : IsCoprime P Q)
    (hc : 0<C₀) (hprod : P*Q=C C₀+Lagrange.nodal Finset.univ ξ*H)
    (hSign : Signed.SameSign ξ (Signed.phaseMass ξ a₀ Q)) :
    let base := bareCoreFactorState s a₀ 0 C₀ H
    let decode := bareCoreFactorCoordinates s (by omega) ξ
    ∃ W : Raw s → Fin (s+2) → ℝ, AnalyticAt ℝ W base ∧
      (∀ a : ℝ, W (bareCoreFactorState s a 0 C₀ H)=Signed.phaseMass ξ a Q) ∧
      (∀ᶠ z in 𝓝 base, (∑ i,W z i)=1 ∧ Signed.SameSign ξ (W z) ∧
        (finiteMomentGram s ξ (W z)).det≠0 ∧
        (finiteMomentGram s ξ (generalMonicSquaredWeightMap s ξ (W z))).det≠0 ∧ decode (W z)=z ∧
        canonicalMonicPolynomial s ξ (W z)*canonicalMonicPolynomial s ξ (generalMonicSquaredWeightMap s ξ (W z))=
          genericCoreProduct s (Lagrange.nodal Finset.univ ξ) H (unpack (by omega) H z)) ∧
      (∀ᶠ m in 𝓝 (W base), (∑ i,m i)=1 → W (decode m)=m) := by
  let base := bareCoreFactorState s a₀ 0 C₀ H
  let raw := unpack (show 2 ≤ s by omega) H
  let z₀ : GenericCoreCoordinates s := (a₀,0,C₀,0)
  obtain ⟨split,w,_,_,hw,axis,props⟩ := core_chart ξ P Q H a₀ C₀ hs hξ hP hQ hH hcop hc hprod
  let W := w ∘ raw
  have hraw : raw base=z₀ := unpack_sheet _ _ _ _
  have har : AnalyticAt ℝ raw base := unpack_analytic _ _ _
  change AnalyticAt ℝ w z₀ at hw
  have hW : AnalyticAt ℝ W base := (hraw.symm ▸ hw).comp har
  have sheet (a : ℝ) : W (bareCoreFactorState s a 0 C₀ H)=Signed.phaseMass ξ a Q := by
    change w (unpack _ H _)=_
    rw [unpack_sheet]; exact (axis a).2
  have sg := open_sign hW.continuousAt ((sheet _).symm ▸ hSign)
  have cp := ((hraw ▸ har.continuousAt.tendsto).eventually props).and sg
  let decode := bareCoreFactorCoordinates s (show 2 ≤ s by omega) ξ
  have hdata : ∀ᶠ z in 𝓝 base, (∑ i,W z i)=1 ∧ Signed.SameSign ξ (W z) ∧
      (finiteMomentGram s ξ (W z)).det≠0 ∧
      (finiteMomentGram s ξ (generalMonicSquaredWeightMap s ξ (W z))).det≠0 ∧ decode (W z)=z ∧
      canonicalMonicPolynomial s ξ (W z)*canonicalMonicPolynomial s ξ (generalMonicSquaredWeightMap s ξ (W z))=
        genericCoreProduct s (Lagrange.nodal Finset.univ ξ) H (raw z) := by
    filter_upwards [cp] with z h
    obtain ⟨⟨prod,D,D',cpos,dne,spos,wval,un⟩,sign⟩ := h
    let y := raw z
    let A := P+coreFactorVariation s (split y).1
    let B := Q+coreFactorVariation s (split y).2
    let H' := H+coreFactorVariation (s-2) y.2.2.2
    have eq : W z=bareCoreReconstructedWeights s ξ y.1 A := funext wval
    obtain ⟨_,d₁,d₂,p₁,p₂,dec⟩ := core_inverse hs ξ A B H' y.1 y.2.1 y.2.2.1 hξ hx0
      D D' cpos dne spos (eq ▸ sign) prod
    rw [←eq] at d₁ d₂ p₁ p₂ dec
    exact ⟨un,sign,d₁,d₂,dec.trans (repack _ _ z),(congrArg₂ (·*·) p₁ p₂).trans prod⟩
  obtain ⟨_,_,d₁,d₂,_,_⟩ := hdata.self_of_nhds
  have energy : canonicalMonicEnergy s ξ (W base)≠0 := by
    intro h
    have z : generalMonicSquaredWeightMap s ξ (W base)=0 := by ext; simp [generalMonicSquaredWeightMap,h]
    have : Nonempty (Fin s) := ⟨⟨0,by omega⟩⟩
    have g : finiteMomentGram s ξ (0 : Fin (s+2) → ℝ)=0 := by ext; simp [finiteMomentGram]
    simp [z,g] at d₂
  have dec := bareCoreFactorChartAnalytic (Fin (s+2) → ℝ) s (by omega) (fun _ ↦ ξ) id (W base)
    (fun _ ↦ analyticAt_const) (fun i ↦ (ContinuousLinearMap.proj i : (Fin (s+2) → ℝ) →L[ℝ] ℝ).analyticAt _)
    d₁ d₂ energy
  refine ⟨W,hW,sheet,hdata,core_other_inverse hW dec.differentiableAt
    (hdata.mono fun _ h ↦ h.1) (hdata.mono fun _ h ↦ h.2.2.2.2.1)⟩

end ForsytheKrylov.SignedRecovery
