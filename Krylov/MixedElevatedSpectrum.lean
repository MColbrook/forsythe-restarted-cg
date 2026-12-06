module

public import Krylov.MixedElevatedCrossing

@[expose] public section
namespace KrylovAnalysis.Mixed.Elevation
open Quartic Complex Filter
open scoped Topology

variable {m : Nat} (p r : Fin m → ℝ) (B : BoundedNodes) (Z : ScaledNodes m)
    (w : (ℝ×ℝ)×ℝ)

local notation "V(" d ")" => normalized d p r B Z w
@[simp] private lemma val_add (d e : Formula) : V(d+e)=V(d)+V(e) := rfl
@[simp] private lemma val_sub (d e : Formula) : V(d-e)=V(d)-V(e) := rfl
@[simp] private lemma val_mul (d e : Formula) : V(d*e)=V(d)*V(e) := rfl
@[simp] private lemma val_div (d e : Formula) : V(d/e)=V(d)/V(e) := rfl
@[simp] private lemma val_zero : V(0)=0 := by change ((0:ℤ):ℝ)/((1:ℕ):ℝ)=0; norm_num
@[simp] private lemma val_one : V(1)=1 := by change ((1:ℤ):ℝ)/((1:ℕ):ℝ)=1; norm_num
@[simp] private lemma val_two : V(2)=2 := by change ((2:ℤ):ℝ)/((1:ℕ):ℝ)=2; norm_num
@[simp] private lemma val_four : V(4)=4 := by change ((4:ℤ):ℝ)/((1:ℕ):ℝ)=4; norm_num
@[simp] private lemma val_base (d : Expr) : V(Formula.base d)=d.eval (parameters B w.1 w.2) := rfl
@[simp] private lemma val_a : V(Formula.base Quartic.a)=w.2 := rfl
@[simp] private lemma parameter_a : Quartic.a.eval (parameters B w.1 w.2)=w.2 := rfl

noncomputable def J : Matrix (Fin 3) (Fin 3) ℝ := fun i j => V(jacobian i.val j.val)
noncomputable def char (z : ℂ) :=
  ((z*(z-1)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - (J p r B Z w).map Complex.ofReal).det

theorem balanced (reg : RegularCrossing p r B Z w.1 w.2) (f : V(equilibrium)=0) :
    let M := J p r B Z w
    M 0 1+M 0 2=0 ∧ M 1 1+M 1 2=2 ∧ M 2 1+M 2 2=2 := by
  have eq : V(X 0)*V(amplitude 0)+V(X 1)*V(amplitude 1)=0 := by simpa [equilibrium] using f
  have ca (i : Fin 2) : V(matrix i.val 0)*V(amplitude 0)+V(matrix i.val 1)*V(amplitude 1)
      = (h i.val).eval (parameters B w.1 w.2)-w.2 := by
    have dn : V(determinant)≠0 := reg.2.1
    fin_cases i <;> simp only [Fin.val_zero,Fin.val_one,amplitude,beq_self_eq_true,ite_true,
      show ((1:ℕ)==0)=false from rfl,Bool.false_eq_true,ite_false,val_div,val_sub,val_mul,val_a,val_base,parameter_a]
      <;> field_simp [dn] <;> simp only [determinant,val_sub,val_mul] <;> ring
  have rows (i : Fin 2) :
      2*(V(matrix i.val 0)-V(X 0))*V(amplitude 0)/((h i.val).eval (parameters B w.1 w.2)-w.2)+
      2*(V(matrix i.val 1)-V(X 1))*V(amplitude 1)/((h i.val).eval (parameters B w.1 w.2)-w.2)=2 := by
    rw [←add_div,div_eq_iff (reg.2.2.1 i).1]
    linarith only [ca i,eq]
  refine ⟨?_,?_,?_⟩
  · change V(2*X 0*amplitude 0)+V(2*X 1*amplitude 1)=0
    simp only [val_mul,val_two]; linarith
  · simpa only [J,Fin.val_one,Fin.val_two,Fin.val_zero,jacobian,val_div,val_mul,val_sub,val_a,val_base,parameter_a,val_two] using rows 0
  · simpa only [J,Fin.val_one,Fin.val_two,Fin.val_zero,jacobian,val_div,val_mul,val_sub,val_a,val_base,parameter_a,val_two] using rows 1

theorem characteristicFactor (reg : RegularCrossing p r B Z w.1 w.2) (f : V(equilibrium)=0) (z : ℂ) :
    let θ := z*(z-1)
    char p r B Z w z=(θ-2)*(θ^2-(V(tr):ℂ)*θ+(V(determinant2):ℂ)) := by
  let M := J p r B Z w
  obtain ⟨r0,r1,r2⟩ := balanced p r B Z w reg f
  have a : (M 0 2:ℂ) = -(M 0 1:ℂ) := by exact_mod_cast (show M 0 2 = -M 0 1 by linarith)
  have b : (M 1 2:ℂ) = 2-(M 1 1:ℂ) := by exact_mod_cast (show M 1 2 = 2-M 1 1 by linarith)
  have c : (M 2 2:ℂ) = 2-(M 2 1:ℂ) := by exact_mod_cast (show M 2 2 = 2-M 2 1 by linarith)
  have t : V(tr)=M 0 0+M 1 1+M 2 2-2 := by simp [tr,M,J]
  have k : V(determinant2)=
      (M 0 0*M 1 1-M 0 1*M 1 0)+(M 0 0*M 2 2-M 0 2*M 2 0)+(M 1 1*M 2 2-M 1 2*M 2 1)-2*V(tr) := by
    simp [determinant2,principal,M,J]
  change ((z*(z-1)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) - M.map Complex.ofReal).det = _
  rw [Matrix.det_fin_three,k,t]
  norm_num only [Matrix.sub_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul,Matrix.one_apply,
    zero_mul,mul_zero,sub_zero,zero_sub,mul_one,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_mul,
    Complex.ofReal_ofNat,ite_true,ite_false]
  simp only [show (0:Fin 3) ≠ 1 by decide, show (0:Fin 3) ≠ 2 by decide,
    show (1:Fin 3) ≠ 0 by decide, show (1:Fin 3) ≠ 2 by decide,
    show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide, ite_false,mul_zero,zero_sub]
  rw [a,b,c]
  ring

theorem sixRoots (reg : RegularCrossing p r B Z w.1 w.2) (f : V(equilibrium)=0) (h : V(crossing)=0) :
    let ω := Real.sqrt (-V(discriminant))/2
    0<ω ∧ ∀ z : ℂ, char p r B Z w z=(z+1)*(z-2)*(z-ω*I)*(z+ω*I)*(z-(1+ω*I))*(z-(1-ω*I)) := by
  intro ω
  have pos : 0<ω := div_pos (Real.sqrt_pos.mpr (neg_pos.mpr reg.1)) (by norm_num)
  have sq : ω^2= -V(discriminant)/4 := by
    dsimp [ω]
    rw [div_pow,Real.sq_sqrt (neg_pos.mpr reg.1).le]; norm_num
  have hz : V(tr)/2-V(discriminant)/4=0 := by simpa only [crossing,val_sub,val_div,val_two,val_four] using h
  have dt : V(discriminant)=V(tr)^2-4*V(determinant2) := by simp [discriminant,pow_two]
  have traceval : V(tr)= -2*ω^2 := by linarith
  have kval : V(determinant2)=ω^4+ω^2 := by rw [traceval] at dt; nlinarith [sq]
  refine ⟨pos,fun z => ?_⟩
  rw [characteristicFactor p r B Z w reg f z,traceval,kval]
  push_cast
  ring_nf
  simp only [I_sq,I_pow_four]
  ring

#print axioms sixRoots

/-- On every fixed-ε slice the negative derivative of the crossing
invariant gives a strictly positive real-part derivative for the
analytic pair of roots of the actual characteristic determinant. -/
theorem movingPair (e q : ℝ) (A : ℝ×ℝ → ℝ)
    (aa : AnalyticAt ℝ A (e,q))
    (good : ∀ᶠ t in 𝓝 q, normalized equilibrium p r B Z ((e,t),A (e,t))=0 ∧
      RegularCrossing p r B Z (e,t) (A (e,t)))
    (h : normalized crossing p r B Z ((e,q),A (e,q))=0)
    (speed : deriv (fun t => normalized crossing p r B Z ((e,t),A (e,t))) q<0) :
    ∃ (ω : ℝ) (s y : ℝ → ℝ), 0<ω ∧ s 0=0 ∧ y 0=ω ∧
      AnalyticAt ℝ s 0 ∧ AnalyticAt ℝ y 0 ∧ 0<deriv s 0 ∧
      (∀ᶠ t in 𝓝 0, char p r B Z ((e,q+t),A (e,q+t)) ((s t:ℂ)+y t*I)=0) ∧
      ∀ z:ℂ, char p r B Z ((e,q),A (e,q)) z=(z+1)*(z-2)*(z-ω*I)*(z+ω*I)*(z-(1+ω*I))*(z-(1-ω*I)) := by
  let U := fun t : ℝ => ((e,q+t),A (e,q+t))
  let T := fun t => normalized tr p r B Z (U t)
  let D := fun t => normalized discriminant p r B Z (U t)
  let K := fun t => normalized determinant2 p r B Z (U t)
  let H := fun t => normalized crossing p r B Z ((e,t),A (e,t))
  let rho := fun t => Real.sqrt (-D t)
  let ω := rho 0/2
  obtain ⟨f0,reg⟩ := good.self_of_nhds
  have δ : AnalyticAt ℝ (fun t : ℝ => q+t) 0 := analyticAt_const.add analyticAt_id
  have v : AnalyticAt ℝ (fun t : ℝ => (e,q+t)) 0 := analyticAt_const.prod δ
  have ua : AnalyticAt ℝ U 0 := by
    have ax : AnalyticAt ℝ A (e,q+0) := by simpa using aa
    exact v.prod (ax.comp (f:=fun t : ℝ => (e,q+t)) v)
  have normA (d : Formula) (an : AnalyticAt ℝ (normalized d p r B Z) ((e,q),A (e,q))) :
      AnalyticAt ℝ (fun t => normalized d p r B Z (U t)) 0 := by
    have an' : AnalyticAt ℝ (normalized d p r B Z) (U 0) := by simpa [U] using an
    exact an'.comp (f:=U) ua
  have tn : AnalyticAt ℝ T 0 := normA _ reg.2.2.2.2
  have dn : AnalyticAt ℝ D 0 := normA _ reg.2.2.2.1
  have dneg : D 0<0 := by simpa [D,U] using reg.1
  have rn : AnalyticAt ℝ rho 0 := (ProofProject.analyticAt_real_sqrt_of_pos (neg_pos.mpr dneg)).comp
    (f:=fun t => -D t) dn.neg
  have gp := δ.continuousAt.tendsto
  have gp' : Tendsto (fun t : ℝ => q+t) (𝓝 0) (𝓝 q) := by simpa using gp
  have g := gp'.eventually good
  obtain ⟨wp,factors⟩ := sixRoots p r B Z ((e,q),A (e,q)) reg f0 h
  have omega : ω=Real.sqrt (-(normalized discriminant p r B Z ((e,q),A (e,q))))/2 := by simp [ω,rho,D,U]
  rw [←omega] at wp factors
  have r0 : rho 0=2*ω := by dsimp [ω]; ring
  have t0 : T 0= -2*ω^2 := by
    have sq := Real.sq_sqrt (neg_pos.mpr dneg).le
    change rho 0 ^ 2 = _ at sq
    have hz : T 0/2-D 0/4=0 := by
      simpa only [T,D,U,add_zero,crossing,val_sub,val_div,val_two,val_four] using h
    rw [r0] at sq
    nlinarith
  obtain ⟨s,y,sv,yv,sa,ya,roots⟩ := ProofProject.exists_analytic_hopfSpectralBranch T rho ω tn rn t0 r0
  have dn' : ∀ᶠ t in 𝓝 0, D t<0 := dn.continuousAt.eventually_lt continuousAt_const dneg
  have sq (t) (ht : D t<0) : rho t^2= -D t := Real.sq_sqrt (neg_pos.mpr ht).le
  have germ : (fun t => H (q+t)) =ᶠ[𝓝 0] ProofProject.hopfSpectralCrossingExpression s y := by
    filter_upwards [roots,dn'] with t rt dt
    have a := congrArg Prod.fst rt
    have b := congrArg Prod.snd rt
    change s t^2-s t-y t^2-T t/2=0 at a
    change y t*(2*s t-1)+rho t/2=0 at b
    change normalized crossing p r B Z (U t)=_
    rw [show normalized crossing p r B Z (U t)=T t/2-D t/4 by simp [crossing,T,D]]
    unfold ProofProject.hopfSpectralCrossingExpression
    rw [show y t*(2*s t-1)= -rho t/2 by linarith]
    nlinarith [sq t dt]
  have sd := ProofProject.realHopfSpectral_realPartDeriv_eq_shiftedCrossingQuotient
    H s y q ω _ _ sa.hasStrictDerivAt.hasDerivAt ya.hasStrictDerivAt.hasDerivAt sv yv germ
  refine ⟨ω,s,y,wp,sv,yv,sa,ya,?_,?_,factors⟩
  · rw [sd]
    exact div_pos (neg_pos.mpr speed) (by positivity)
  · filter_upwards [roots,g,dn'] with t rt gg dt
    have a := congrArg Prod.fst rt
    have b := congrArg Prod.snd rt
    change s t^2-s t-y t^2-T t/2=0 at a
    change y t*(2*s t-1)+rho t/2=0 at b
    rw [characteristicFactor p r B Z (U t) gg.2 gg.1]
    apply mul_eq_zero_of_right
    apply Mixed.quadratic_root (s t) (y t) (T t) (rho t) (K t) a b
    have dval : D t=T t^2-4*K t := by simp [D,T,K,discriminant,pow_two]
    linarith [sq t dt]

#print axioms movingPair

end KrylovAnalysis.Mixed.Elevation
