module
public import Krylov.MixedHopfOrbit

/-! Common analytic shooting criterion for the enlarged spectra. -/
@[expose] public section
noncomputable section
namespace KrylovAnalysis.Mixed
open ProofProject Quartic Polynomial Matrix Filter
open scoped Topology

theorem companion_visible_of (J : Matrix (Fin 3) (Fin 3) ℝ)
    (visible : ∀ θ : ℂ, θ.im≠0 → ∀ z : Fin 3 → ℂ, z≠0 → (J.map Complex.ofReal).mulVec z=θ • z → z 0≠0)
    {ω : ℝ} (hω : 0<ω) (u v : Fin 6 → ℝ) (hn : u≠0 ∨ v≠0)
    (hu : (companion J).mulVec u = (-ω) • v)
    (hv : (companion J).mulVec v = ω • u) : u 0≠0 ∨ v 0≠0 := by
  have ul (i) : velPart u i = -ω*posPart v i := by
    simpa only [companion_mul,combine_left,Pi.smul_apply,smul_eq_mul,posPart] using congrFun hu (left i)
  have vl (i) : velPart v i = ω*posPart u i := by
    simpa only [companion_mul,combine_left,Pi.smul_apply,smul_eq_mul,posPart] using congrFun hv (left i)
  have ur (i) : J.mulVec (posPart u) i+velPart u i= -ω*velPart v i := by
    simpa only [companion_mul,combine_right,Pi.add_apply,Pi.smul_apply,smul_eq_mul,velPart] using congrFun hu (right i)
  have vr (i) : J.mulVec (posPart v) i+velPart v i= ω*velPart u i := by
    simpa only [companion_mul,combine_right,Pi.add_apply,Pi.smul_apply,smul_eq_mul,velPart] using congrFun hv (right i)
  let z := fun i : Fin 3 => Complex.mk (posPart u i) (posPart v i)
  have nz : z≠0 := by
    intro eq
    have up (i) : posPart u i=0 := congrArg Complex.re (congrFun eq i)
    have vp (i) : posPart v i=0 := congrArg Complex.im (congrFun eq i)
    have uz : u=0 := by
      funext i
      obtain ⟨k,rfl⟩ := (finSumFinEquiv (m:=3) (n:=3)).surjective i
      cases k with
      | inl k => exact up k
      | inr k => exact (ul k).trans (by rw [vp,mul_zero]; rfl)
    have vz : v=0 := by
      funext i
      obtain ⟨k,rfl⟩ := (finSumFinEquiv (m:=3) (n:=3)).surjective i
      cases k with
      | inl k => exact vp k
      | inr k => exact (vl k).trans (by rw [up,mul_zero]; rfl)
    exact hn.elim (· uz) (· vz)
  let θ := Complex.mk (-ω^2) (-ω)
  have ev : (J.map Complex.ofReal).mulVec z=θ • z := by
    funext i
    apply Complex.ext
    · have eq := ur i
      rw [ul,vl] at eq
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,z,θ,Complex.mul_re] at eq ⊢
      linarith only [eq]
    · have eq := vr i
      rw [vl,ul] at eq
      simp [Matrix.mulVec,dotProduct,Fin.sum_univ_three,z,θ,Complex.mul_im] at eq ⊢
      linarith only [eq]
  have hx := visible θ (neg_ne_zero.mpr hω.ne') z nz ev
  by_contra! h
  apply hx
  change Complex.mk (u 0) (v 0)=0
  rw [h.1,h.2]; rfl

theorem secondOrder_derivative {f k : (Fin 3 → ℝ) → Fin 3 → ℝ} (J : Matrix (Fin 3) (Fin 3) ℝ)
    (state : HasFDerivAt f J.toLin'.toContinuousLinearMap 0) (hk : DifferentiableAt ℝ k 0) :
    HasFDerivAt (secondOrder f k) (companion J).toLin'.toContinuousLinearMap 0 := by
  let P : (Fin 6 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (R:=ℝ) (left i))
  let V : (Fin 6 → ℝ) →L[ℝ] (Fin 3 → ℝ) := ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (R:=ℝ) (right i))
  have state' : HasFDerivAt f J.toLin'.toContinuousLinearMap (P 0) := by simpa using state
  have k' : HasFDerivAt k (fderiv ℝ k 0) (P 0) := by simpa using hk.hasFDerivAt
  have hF := state'.comp (0:Fin 6 → ℝ) P.hasFDerivAt
  have hK := k'.comp (0:Fin 6 → ℝ) P.hasFDerivAt
  let proj (i : Fin 3) := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 3 => ℝ) i)
  let L := (companion J).toLin'.toContinuousLinearMap
  have splitting : L = ContinuousLinearMap.pi (fun i => (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 6 => ℝ) i).comp L) := by ext; rfl
  change HasFDerivAt (fun y i => secondOrder f k y i) L 0
  rw [splitting]
  apply hasFDerivAt_pi.mpr
  intro i
  obtain ⟨j,rfl⟩ := (finSumFinEquiv (m:=3) (n:=3)).surjective i
  cases j with
  | inl i =>
    convert (proj i).hasFDerivAt.comp 0 V.hasFDerivAt using 1
    · funext y; exact combine_left _ _ _
    · ext1 y
      exact congrFun (companion_mul J y) (left i) |>.trans (combine_left _ _ _)
  | inr i =>
    have vk := (proj 0).hasFDerivAt.comp 0 V.hasFDerivAt
    have vd := (proj i).hasFDerivAt.comp 0 V.hasFDerivAt
    have fd := (proj i).hasFDerivAt.comp 0 hF
    have kd := (proj i).hasFDerivAt.comp 0 hK
    convert (vd.add fd).add (kd.mul (vk.pow 2)) using 1
    · funext y; exact combine_right _ _ _
    · ext1 y
      change (companion J).mulVec y (right i) = _
      rw [companion_mul,combine_right]
      simp [proj,P,V,velPart,add_comm]
      rfl
theorem visible_from_balance (J : Matrix (Fin 3) (Fin 3) ℝ)
    (r1 : J 1 1+J 1 2=2) (r2 : J 2 1+J 2 2=2)
    (θ : ℂ) (hn : θ.im ≠ 0)
    (v : Fin 3 → ℂ) (nonzero : v ≠ 0)
    (he : (J.map Complex.ofReal).mulVec v = θ • v) : v 0 ≠ 0 := by
  intro zero
  have b : (J 1 2:ℂ) = 2-(J 1 1:ℂ) := by exact_mod_cast (show J 1 2 = 2-J 1 1 by linarith)
  have c : (J 2 2:ℂ) = 2-(J 2 1:ℂ) := by exact_mod_cast (show J 2 2 = 2-J 2 1 by linarith)
  have eqs (i : Fin 3) : (J i 1:ℂ)*v 1+(J i 2:ℂ)*v 2=θ*v i := by
    have e := congrFun he i
    simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_three,zero,Matrix.map_apply] using e
  have e1 := eqs 1
  have e2 := eqs 2
  rw [b] at e1
  rw [c] at e2
  have p : (θ-↑(J 1 1-J 2 1))*(v 1-v 2)=0 := by
    push_cast
    linear_combination e2-e1
  have θr (t : ℝ) : θ ≠ (t:ℂ) := by
    intro e
    exact hn (by rw [e]; rfl)
  have h12 := sub_eq_zero.mp ((mul_eq_zero.mp p).resolve_left (sub_ne_zero.mpr (θr _)))
  rw [h12] at e1
  have two : (θ-↑(2:ℝ))*v 2=0 := by push_cast; linear_combination -e1
  have h2 := (mul_eq_zero.mp two).resolve_left (sub_ne_zero.mpr (θr _))
  apply nonzero
  funext i
  fin_cases i
  · exact zero
  · exact h12.trans h2
  · exact h2

theorem expected_from_factor (J : Matrix (Fin 3) (Fin 3) ℝ) (tr k : ℝ)
    (factor : ∀ z : ℂ, let θ := z*(z-1)
      (θ • (1 : Matrix (Fin 3) (Fin 3) ℂ)-J.map Complex.ofReal).det=(θ-2)*(θ^2-(tr:ℂ)*θ+(k:ℂ))) :
    (companion J).charpoly=scalarHopfExpectedCharpoly 3 tr k := by
  apply Polynomial.funext
  intro x
  apply Complex.ofReal_injective
  have h := factor (x:ℂ)
  rw [companion_eval]
  change Complex.ofRealHom _ = _
  rw [RingHom.map_det]
  convert h using 1
  · congr 1
    ext i j
    by_cases hij : i=j <;> simp [Matrix.map_apply,Matrix.one_apply,hij]
  · simp [ProofProject.scalarHopfExpectedCharpoly]
    ring_nf <;> simp

/-- A centered six-dimensional analytic field with the actual companion
derivative, the two lower balanced rows and a transverse scalar zero has
periodic solutions distinguished by the first component. -/
theorem periodic_from_force (field : ℝ × (Fin 6 → ℝ) → Fin 6 → ℝ)
    (J : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (tr ck : ℝ → ℝ)
    (fa : AnalyticAt ℝ field (0,0)) (fz : ∀ᶠ r in 𝓝 (0:ℝ),field (r,0)=0)
    (der : ∀ᶠ r in 𝓝 (0:ℝ),HasFDerivAt (fun z => field (r,z)) (companion (J r)).toLin'.toContinuousLinearMap 0)
    (row1 : J 0 1 1+J 0 1 2=2) (row2 : J 0 2 1+J 0 2 2=2)
    (charac : ∀ᶠ r in 𝓝 (0:ℝ),(companion (J r)).charpoly=scalarHopfExpectedCharpoly 3 (tr r) (ck r))
    (trAn : AnalyticAt ℝ tr 0) (ckAn : AnalyticAt ℝ ck 0)
    (dis : scalarHopfThetaDiscriminant (tr 0) (ck 0)<0)
    (zer : scalarHopfFunctionalFromTheta (tr 0) (ck 0)=0)
    (cross : deriv (fun r => scalarHopfFunctionalFromTheta (tr r) (ck r)) 0≠0)
    (U : Set ℝ) (V : Set (Fin 6 → ℝ)) (hU : U∈𝓝 0) (hV : V∈𝓝 0) :
    ∃ μ∈U, ∃ T>0, ∃ y : ℝ → Fin 6 → ℝ, Function.Periodic y T ∧
      (∀ t, y t∈V ∧ HasDerivAt y (field (μ,y t)) t) ∧ y 0 0≠y (T/2) 0 := by
  let M := fun r => companion (J r)
  let ω := scalarHopfFrequencyFromTheta (tr 0)
  have hω : 0<ω := (scalarHopfFrequencyFromTheta_spec dis zer).1
  let speed := -deriv (fun r => scalarHopfFunctionalFromTheta (tr r) (ck r)) 0/(1+4*ω^2)
  have ns : speed≠0 := div_ne_zero (neg_ne_zero.mpr cross) (by positivity)
  let lin := visibleTransverseHopfLinearDataOfExpectedCharpoly (r:=3) (M 0) (tr 0) (ck 0)
    charac.self_of_nhds dis zer 0 (companion_visible_of (J 0) (visible_from_balance (J 0) row1 row2) hω) speed ns
  have lM : lin.linearization=M 0 ∧ lin.visibleIndex=0 := by
    dsimp only [lin]; unfold visibleTransverseHopfLinearDataOfExpectedCharpoly
    generalize scalarHopfFrequencyFromTheta_spec dis zer = spec
    rcases spec with ⟨ho,ht,hc⟩
    exact ⟨rfl,rfl⟩
  let seed : AnalyticVisibleHopfFamilySeed 6 := {
    field := field, equilibrium := 0, parameter := 0, linearData := lin
    field_analyticAt := fa
    equilibrium_analyticAt := analyticAt_const
    equilibrium_zero := fz
    hasFDerivAt_state := lM.1.symm ▸ der.self_of_nhds }
  let chr : SpectralHopfCharacteristicGerm 3 seed := {
    linearization := M, thetaTrace := tr, thetaConstant := ck
    linearization_zero := lM.1.symm
    stateDerivative_eventuallyEq := by
      filter_upwards [der] with r hr
      simpa [parameterizedStateFDeriv,centeredAnalyticHopfField,seed] using hr.fderiv
    thetaTrace_analyticAt := trAn, thetaConstant_analyticAt := ckAn
    characteristic_eventuallyEq := charac, discriminant_neg := dis
    functional_zero := zer, functional_deriv_ne_zero := cross }
  let family : SignedHopfFamily 3 := ⟨seed,chr,lM.2⟩
  exact periodic_of_family family rfl rfl U V hU hV

end KrylovAnalysis.Mixed
