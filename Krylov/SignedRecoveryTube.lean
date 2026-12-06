module
public import Krylov.SignedRecoveryWitness

/-! The sheet used for a small periodic orbit may be chosen uniformly
around the critical parameter and state before the Hopf parameter moves. -/
@[expose] public section
noncomputable section
open Filter Polynomial Set
open scoped Topology BigOperators
namespace ForsytheKrylov.SignedRecovery
open RestartedCG ProofProject KrylovAnalysis

theorem sheet_near {s : ℕ} (hs : 4 ≤ s) (ξ : ℝ → Fin (s+2) → ℝ) (η : ℝ → Fin 2 → ℝ)
    (c : ℝ → ℝ) (H : ℝ → ℝ[X]) (w : RawCoreChart s → Fin (s+2) → ℝ)
    (q : ℝ) (v : GenericWeightedState s)
    (cx : ∀ i,ContinuousAt (fun r ↦ ξ r i) q) (ce : ∀ i,ContinuousAt (fun r ↦ η r i) q)
    (wa : AnalyticAt ℝ w ((q,v.1),0))
    (hn : ∀ i,Sum.elim (ξ q) (η q) i≠0)
    (hsign : Signed.SameSign (Sum.elim (ξ q) (η q)) (Sum.elim (w ((q,v.1),0)) v.2.2))
    (he : ∀ᶠ r in 𝓝 q, ∀ i, (C (c r)+Lagrange.nodal Finset.univ (ξ r)*H r).eval (η r i)=-(c r))
    (laws : ∀ᶠ y in 𝓝 ((q,v.1),0),
      let x := ξ y.1.1
      let D := canonicalMonicPolynomial s x (w y)
      let u := generalMonicSquaredWeightMap s x (w y)
      let Q := canonicalMonicPolynomial s x u
      let cx := bareRawFactorC s hs c y
      let h := bareRawFactorH s hs H y
      (∑ i,w y i)=1 ∧ Signed.SameSign x (w y) ∧
      (finiteMomentGram s x (w y)).det≠0 ∧ (finiteMomentGram s x u).det≠0 ∧
      D*Q=bareCoreFactorProduct s x y.1.2 (y.2 ⟨0,by omega⟩) cx h ∧
      bareCoreFactorCoordinates s (by omega) x (w y)=bareCoreFactorState s y.1.2 (y.2 ⟨0,by omega⟩) cx h) :
    ∀ᶠ y : ℝ × ℝ × (Fin 2 → ℝ) in 𝓝 (q,v.1,v.2.2), ∀ B : Fin s → ℝ,
      Sheet hs ξ η c H w y.1 (y.2.1,B,y.2.2) := by
  let x₀ := (q,v.1,v.2.2)
  let b (y : ℝ × ℝ × (Fin 2 → ℝ)) : RawCoreChart s := ((y.1,y.2.1),0)
  have cb : Continuous b := by dsimp [b]; fun_prop
  have lift := (show Tendsto b (𝓝 x₀) (𝓝 ((q,v.1),0)) from cb.continuousAt)
  let mass (y : ℝ × ℝ × (Fin 2 → ℝ)) := Sum.elim (w (b y)) y.2.2
  let nodes (y : ℝ × ℝ × (Fin 2 → ℝ)) := Sum.elim (ξ y.1) (η y.1)
  have core : ContinuousAt (w ∘ b) x₀ := wa.continuousAt.comp_of_eq cb.continuousAt rfl
  have fst : ContinuousAt (fun y : ℝ × ℝ × (Fin 2 → ℝ) ↦ y.1) x₀ := continuousAt_fst
  have cm (i : BareFullNodes s) : ContinuousAt (fun y ↦ mass y i) x₀ := by
    cases i with
    | inl i => exact (continuous_apply i).continuousAt.comp core
    | inr i => change ContinuousAt (fun y : ℝ × ℝ × (Fin 2 → ℝ) ↦ y.2.2 i) _; fun_prop
  have cn (i : BareFullNodes s) : ContinuousAt (fun y ↦ nodes y i) x₀ := by
    cases i with
    | inl i => exact (cx i).comp_of_eq fst rfl
    | inr i => exact (ce i).comp_of_eq fst rfl
  have rat i := (cm i).div (cn i) (hn i)
  have sgn : ∀ᶠ y in 𝓝 x₀, Signed.SameSign (nodes y) (mass y) := by
    rcases hsign with h | h
    · exact (eventually_all.mpr (fun i ↦ continuousAt_const.eventually_lt (rat i) (h i))).mono fun _ p ↦ Or.inl p
    · exact (eventually_all.mpr (fun i ↦ (rat i).eventually_lt continuousAt_const (h i))).mono fun _ p ↦ Or.inr p
  have near := lift.eventually (eventually_eventually_nhds.mpr laws)
  filter_upwards [near,lift.eventually wa.eventually_analyticAt,sgn,continuousAt_fst.tendsto.eventually he] with y loc ha sg hη
  intro B
  let u := w (b y)
  let x := ξ y.1
  let D := canonicalMonicPolynomial s x u
  let Q := canonicalMonicPolynomial s x (generalMonicSquaredWeightMap s x u)
  obtain ⟨_,_,g,g',prod,_⟩ := loc.self_of_nhds
  have poly : D*Q=C (c y.1)+Lagrange.nodal Finset.univ (ξ y.1)*H y.1 := by
    simpa [bareCoreFactorProduct,bareRawFactorC,bareRawFactorH,b,twoRestartLowerVariationPolynomial,
      D,Q,u,x] using prod
  refine ⟨ha,loc.mono (fun _ h ↦ ⟨h.1,h.2.2.2.2.2⟩),g,g',?_,?_,sg⟩
  · intro i
    have hh := congrArg (fun R : ℝ[X] ↦ R.eval (ξ y.1 i)) poly
    simpa only [eval_mul,eval_add,eval_C,Lagrange.eval_nodal_at_node (Finset.mem_univ i),zero_mul,add_zero] using hh
  · intro i
    rw [←eval_mul,poly]
    exact hη i

end ForsytheKrylov.SignedRecovery
