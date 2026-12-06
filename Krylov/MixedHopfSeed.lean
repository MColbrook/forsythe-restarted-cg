module
public import Krylov.MixedHopfShooting
public import Krylov.MixedHopfAnalytic
public import Krylov.MixedHopfField
import all Init.Data.Array.Basic
import all Init.Data.List.Basic

/-! The reduced signed force and its certified six-dimensional crossing
supply the shooting data for any analytic coefficient of the quadratic
velocity term. -/
@[expose] public section
noncomputable section
namespace KrylovAnalysis.Mixed
open Quartic ProofProject Filter
open scoped Topology

theorem secondOrder_analytic {d : ℝ × (Fin 6 → ℝ)} (ins : ℝ → Nat → ℝ)
    (coeff : ∀ i, AnalyticAt ℝ (fun q => ins q i) d.1)
    (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins d.1 j)) (hv : d.2=0)
    (K : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ) (hk : AnalyticAt ℝ K (d.1,0)) :
    AnalyticAt ℝ (fun y : ℝ × (Fin 6 → ℝ) => secondOrder (physicalForce (ins y.1))
        (fun z => K (y.1,z)) y.2) d := by
  have point (j : Fin 6) : AnalyticAt ℝ (fun y : ℝ × (Fin 6 → ℝ) => y.2 j) d :=
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 6 => ℝ) j).analyticAt d.2).comp analyticAt_snd
  have pa : AnalyticAt ℝ (fun y : ℝ × (Fin 6 → ℝ) => posPart y.2) d :=
    analyticAt_pi_iff.mpr (fun j => point (left j))
  have pv : posPart d.2=0 := by rw [hv]; rfl
  have forceAn := analytic_force (fun i => (coeff i).comp analyticAt_fst) hi
    (fun j => point (left j)) pv
  have ka : AnalyticAt ℝ K (d.1,posPart d.2) := by rw [pv]; exact hk
  have kAn := ka.comp (f:=fun y : ℝ × (Fin 6 → ℝ) => (y.1,posPart y.2)) (analyticAt_fst.prod pa)
  apply analyticAt_pi_iff.mpr
  intro j
  obtain ⟨i,rfl⟩ := (finSumFinEquiv (m:=3) (n:=3)).surjective j
  cases i with
  | inl i =>
    change AnalyticAt ℝ (fun x => secondOrder _ _ x.2 (left i)) d
    simp only [secondOrder,combine_left]
    exact point (right i)
  | inr i =>
    change AnalyticAt ℝ (fun x => secondOrder _ _ x.2 (right i)) d
    simp only [secondOrder,combine_right]
    exact ((point (right i)).add ((analyticAt_pi_iff.mp forceAn) i)).add
      (((analyticAt_pi_iff.mp kAn) i).mul ((point (right 0)).pow 2))

/-- The equilibrium displacement is zero for all nearby q. The family retains
the actual nonlinear field in the three displacements and three velocities. -/
theorem quartic_family :
    ∃ (a q : ℝ) (g : ℝ → ℝ), aOK a ∧ qOK q ∧ g q=a ∧ AnalyticAt ℝ g q ∧
      (∀ᶠ t in 𝓝 q, Quartic.force.eval (coords (g t) t)=0) ∧
      ∀ K : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ, AnalyticAt ℝ K (0,0) →
        ∃ S : SignedHopfFamily 3, S.parameter=0 ∧ S.hopfFamily.equilibrium=0 ∧
          S.hopfFamily.field = fun y => secondOrder
            (physicalForce (coords (g (q+y.1)) (q+y.1))) (fun z => K (y.1,z)) y.2 := by
  obtain ⟨a,q,g,d,ha,hq,gv,ga,gf,hzero,hd,_,hdneg⟩ := canonicalTransverse
  refine ⟨a,q,g,ha,hq,gv,ga,gf,?_⟩
  intro K hK
  let ins := fun r : ℝ => coords (g (q+r)) (q+r)
  let M := fun r => companion (forceMatrix (ins r))
  let tr := fun r => tau.eval (ins r)
  let ck := fun r => k.eval (ins r)
  have base : ins 0=coords a q := by simp [ins,gv]
  have localInputs := nearby_inputs ha hq g ga.continuousAt gv
  have shift : AnalyticAt ℝ (fun r : ℝ => q+r) 0 := analyticAt_const.add analyticAt_id
  have ht : Tendsto (fun r : ℝ => q+r) (𝓝 0) (𝓝 q) := by simpa using shift.continuousAt.tendsto
  have boxed : ∀ᶠ r in 𝓝 0, ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins r j) := ht.eventually localInputs
  have bal : ∀ᶠ r in 𝓝 0, force.eval (ins r)=0 := ht.eventually gf
  have ga' : AnalyticAt ℝ g (q+0) := by simpa using ga
  have inputAn (j) : AnalyticAt ℝ (fun r => ins r j) 0 := by
    have ac : AnalyticAt ℝ (fun z : ℝ×ℝ => coords z.2 z.1 j) (q+0,g (q+0)) := by
      simpa [gv] using parameter_analytic a q (qInterior hq) j
    exact ac.comp (f:=fun r : ℝ => (q+r,g (q+r))) (shift.prod (ga'.comp shift))
  have good := boxed.self_of_nhds
  have eq0 := bal.self_of_nhds
  have trAn := expression_analytic tau ins 0 inputAn (match_regular _ good _ _ (by decide) tauMatch)
  have regD := match_regular _ good _ _ (by decide) discMatch
  have ckAn := expression_analytic k ins 0 inputAn regD.2.2
  have charac : ∀ᶠ r in 𝓝 0, (M r).charpoly=scalarHopfExpectedCharpoly 3 (tr r) (ck r) := by
    filter_upwards [boxed,bal] with r h1 h2
    exact companion_expected _ h1 h2
  have dis : scalarHopfThetaDiscriminant (tr 0) (ck 0)<0 := by
    change (tau.eval (ins 0))^2-4*k.eval (ins 0)<0
    rw [←eval_disc]
    have v := (realRange _ good 1965 (by decide) (-1381) (-138) 50 5 (by decide +kernel)).2
    rw [← matches_sound _ _ _ discMatch] at v
    exact v.trans (by norm_num)
  have same (r) : scalarHopfFunctionalFromTheta (tr r) (ck r)=hopf.eval (ins r) := by
    rw [eval_hopf,eval_disc]; rfl
  have zer : scalarHopfFunctionalFromTheta (tr 0) (ck 0)=0 := by rw [same,base,hzero]
  have cross : deriv (fun r => scalarHopfFunctionalFromTheta (tr r) (ck r)) 0≠0 := by
    have hc : HasDerivAt (fun r : ℝ => q+r) 1 0 := by simpa using (hasDerivAt_id' (0:ℝ)).const_add q
    have der : HasDerivAt (fun r => hopf.eval (coords (g r) r)) d (q+0) := by simpa using hd
    have ce := der.comp 0 hc
    rw [show (fun r => scalarHopfFunctionalFromTheta (tr r) (ck r)) =
      (fun r => hopf.eval (coords (g r) r)) ∘ (fun r => q+r) from funext same,ce.deriv]
    linarith
  let ω := scalarHopfFrequencyFromTheta (tr 0)
  have hω : 0<ω := (scalarHopfFrequencyFromTheta_spec dis zer).1
  let speed := -deriv (fun r => scalarHopfFunctionalFromTheta (tr r) (ck r)) 0/(1+4*ω^2)
  have ns : speed≠0 := div_ne_zero (neg_ne_zero.mpr cross) (by positivity)
  let lin := visibleTransverseHopfLinearDataOfExpectedCharpoly (r:=3) (M 0) (tr 0) (ck 0)
    charac.self_of_nhds dis zer 0 (companion_visible _ good eq0 hω) speed ns
  have lM : lin.linearization=M 0 ∧ lin.visibleIndex=0 := by
    dsimp only [lin]; unfold visibleTransverseHopfLinearDataOfExpectedCharpoly
    generalize scalarHopfFrequencyFromTheta_spec dis zer = spec
    rcases spec with ⟨ho,ht,hc⟩
    exact ⟨rfl,rfl⟩
  let field := fun y : ℝ × (Fin 6 → ℝ) => secondOrder (physicalForce (ins y.1)) (fun z => K (y.1,z)) y.2
  have hlocal : ∀ᶠ r in 𝓝 (0:ℝ), AnalyticAt ℝ K (r,0) :=
    ((continuousAt_id.prodMk continuousAt_const).tendsto).eventually hK.eventually_analyticAt
  have fder : ∀ᶠ r in 𝓝 (0:ℝ), HasFDerivAt (fun z => field (r,z)) (M r).toLin'.toContinuousLinearMap 0 := by
    filter_upwards [boxed,bal,hlocal] with r h1 h2 hk
    exact secondOrder_fderiv _ h1 h2 _ (hk.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
  have fzero : ∀ᶠ r in 𝓝 (0:ℝ), field (r,0)=0 := by
    filter_upwards [boxed,bal] with r h1 h2
    have h := physicalForce_equilibrium _ h1 h2
    funext i
    obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=3) (n:=3)).surjective i
    cases j with
    | inl j => exact combine_left _ _ _
    | inr j =>
      rw [show field (r,0) (right j)=_ from combine_right _ _ _]
      change (0 + physicalForce (ins r) 0 j + K (r,0) j*(0:ℝ)^2)=0
      simp [h]
  let seed : AnalyticVisibleHopfFamilySeed 6 := {
    field := field, equilibrium := 0, parameter := 0, linearData := lin
    field_analyticAt := secondOrder_analytic ins inputAn good rfl K hK
    equilibrium_analyticAt := analyticAt_const
    equilibrium_zero := fzero
    hasFDerivAt_state := lM.1.symm ▸ fder.self_of_nhds }
  let chr : SpectralHopfCharacteristicGerm 3 seed := {
    linearization := M, thetaTrace := tr, thetaConstant := ck
    linearization_zero := lM.1.symm
    stateDerivative_eventuallyEq := by
      filter_upwards [fder] with r hr
      simpa [parameterizedStateFDeriv,centeredAnalyticHopfField,seed] using hr.fderiv
    thetaTrace_analyticAt := trAn, thetaConstant_analyticAt := ckAn
    characteristic_eventuallyEq := charac, discriminant_neg := dis
    functional_zero := zer, functional_deriv_ne_zero := cross }
  exact ⟨⟨seed,chr,lM.2⟩,rfl,rfl,rfl⟩

end KrylovAnalysis.Mixed
