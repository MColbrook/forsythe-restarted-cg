module

public import Krylov.MixedSpectrum
public import Krylov.MixedTransverse
public import Krylov.MixedSpectralContract
public import ProofProject.ShiftedHopfCrossingDerivative
public import ProofProject.SixNodeAnalyticRecoveredCoordinates
import all Init.Data.Array.Basic

@[expose] public section

namespace KrylovAnalysis.Mixed
open Quartic Filter Complex
open scoped Topology

private theorem discriminant_negative (ins : Nat → ℝ)
    (hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (ins j)) : disc.eval ins < 0 := by
  have v := (realRange _ hi 1965 (by decide) (-1381) (-138) 50 5 (by decide +kernel)).2
  rw [← matches_sound _ _ _ discMatch] at v
  exact v.trans (by norm_num)

private lemma inside_nhds (b : Band) (x : ℝ) (h : Inside b x) : {t | Inside b t} ∈ 𝓝 x :=
  (isOpen_lt continuous_const (continuous_id.mul_const _)).inter
    (isOpen_lt (continuous_id.mul_const _) continuous_const) |>.mem_nhds h

private lemma aInterior {a : ℝ} (ha : aOK a) : Inside wholeInputs[0]! a := by
  unfold aOK at ha
  rw [abs_le] at ha
  norm_num [MixedContract.aCenter,MixedContract.radius] at ha
  norm_num [Inside,wholeInputs,scale]
  constructor <;> linarith

lemma quadratic_root (s w tr rho k : ℝ)
    (hr : s^2-s-w^2-tr/2=0) (hi : w*(2*s-1)+rho/2=0) (hk : tr^2+rho^2=4*k) :
    let z : ℂ := s+w*I
    let θ := z*(z-1)
    θ^2-(tr:ℂ)*θ+(k:ℂ)=0 := by
  let z : ℂ := s+w*I
  have hθ : z*(z-1) = ↑(tr/2) - ↑(rho/2)*I := by
    apply Complex.ext <;> simp [z,Complex.mul_re,Complex.mul_im] <;> linarith
  change (z*(z-1))^2-(tr:ℂ)*(z*(z-1))+(k:ℂ)=0
  rw [hθ]
  have hv : ((tr:ℂ)^2+(rho:ℂ)^2)=4*(k:ℂ) := by exact_mod_cast hk
  push_cast
  linear_combination (norm := (ring_nf; simp only [I_sq]; ring)) (-1/4:ℂ)*hv

/-- An analytic eigenvalue branch of the signed characteristic equation.
The parameter displacement r is measured from the certified physical q
coordinate. Its real-part derivative is strictly positive. -/
theorem spectralCrossing :
    ∃ (a q : ℝ) (g s w : ℝ → ℝ) (ω : ℝ), aOK a ∧ qOK q ∧ g q = a ∧ AnalyticAt ℝ g q ∧
      (∀ᶠ t in 𝓝 q, force.eval (coords (g t) t) = 0) ∧ 0 < ω ∧
      s 0 = 0 ∧ w 0 = ω ∧ AnalyticAt ℝ s 0 ∧ AnalyticAt ℝ w 0 ∧ 0 < deriv s 0 ∧
      (∀ᶠ r in 𝓝 0, characteristic (coords (g (q+r)) (q+r)) ((s r:ℂ)+w r*I) = 0) ∧
      ∀ z : ℂ, characteristic (coords a q) z =
        (z+1)*(z-2)*(z-ω*I)*(z+ω*I)*(z-(1+ω*I))*(z-(1-ω*I)) := by
  obtain ⟨a,q,g,d,ha,hq,gv,ga,gf,hzero,dH,_,du⟩ := canonicalTransverse
  let ins := fun t => coords (g t) t
  let tr := fun r => tau.eval (ins (q+r))
  let D := fun r => disc.eval (ins (q+r))
  let rho := fun r => Real.sqrt (-D r)
  let H := fun t => hopf.eval (ins t)
  have hi := contained ha hq
  have dn := discriminant_negative _ hi
  have fz : force.eval (coords a q) = 0 := by simpa [gv] using gf.self_of_nhds
  obtain ⟨ω,ωpos,ωeq,factors⟩ := characteristic_at_crossing _ hi fz hzero dn
  have ht : AnalyticAt ℝ (fun r : ℝ => q+r) 0 := analyticAt_const.add analyticAt_id
  have hag : AnalyticAt ℝ g (q+0) := by simpa using ga
  have path := ht.prod (hag.comp ht)
  have expr (e : Expr) (reg : e.regular (coords a q)) :
      AnalyticAt ℝ (fun r => e.eval (ins (q+r))) 0 := by
    have an := expression_analytic e _ _ (parameter_analytic a q (qInterior hq)) reg
    have an' : AnalyticAt ℝ (fun v : ℝ × ℝ => e.eval (coords v.2 v.1)) (q+0,g (q+0)) := by
      simpa [gv] using an
    exact an'.comp (f := fun r : ℝ => (q+r,g (q+r))) path
  have trAn : AnalyticAt ℝ tr 0 := expr tau (match_regular _ hi _ _ (by decide) tauMatch)
  have dAn : AnalyticAt ℝ D 0 := expr disc (match_regular _ hi _ _ (by decide) discMatch)
  have neg₀ : D 0 < 0 := by simpa [D,ins,gv] using dn
  have rhoAn : AnalyticAt ℝ rho 0 := (ProofProject.analyticAt_real_sqrt_of_pos (neg_pos.mpr neg₀)).comp
    (f := fun r : ℝ => -D r) dAn.neg
  have rho₀ : rho 0 = 2*ω := by rw [ωeq]; simp [rho,D,ins,gv]; ring
  have tr₀ : tr 0 = -2*ω^2 := by
    have sq := Real.sq_sqrt (neg_pos.mpr neg₀).le
    change (rho 0)^2 = _ at sq
    have eq : tr 0/2-D 0/4=0 := by
      simpa only [tr,D,ins,add_zero,gv] using ((eval_hopf _).symm.trans hzero)
    rw [rho₀] at sq
    nlinarith
  obtain ⟨s,w,s₀,w₀,sAn,wAn,roots⟩ :=
    ProofProject.exists_analytic_hopfSpectralBranch tr rho ω trAn rhoAn tr₀ rho₀
  have localD : ∀ᶠ r in 𝓝 0, D r < 0 := dAn.continuousAt.eventually_lt continuousAt_const neg₀
  have sq (r : ℝ) (hr : D r < 0) : (rho r)^2 = -D r := Real.sq_sqrt (neg_pos.mpr hr).le
  have germ : (fun r => H (q+r)) =ᶠ[𝓝 0] ProofProject.hopfSpectralCrossingExpression s w := by
    filter_upwards [roots,localD] with r er dr
    have p := congrArg Prod.fst er
    have y := congrArg Prod.snd er
    change s r^2-s r-w r^2-tr r/2=0 at p
    change w r*(2*s r-1)+rho r/2=0 at y
    rw [show H (q+r)=tr r/2-D r/4 from eval_hopf _]
    unfold ProofProject.hopfSpectralCrossingExpression
    rw [show w r*(2*s r-1) = -rho r/2 by linarith]
    nlinarith [sq r dr]
  have speed := ProofProject.realHopfSpectral_realPartDeriv_eq_shiftedCrossingQuotient
    H s w q ω _ _ sAn.hasStrictDerivAt.hasDerivAt wAn.hasStrictDerivAt.hasDerivAt s₀ w₀ germ
  have dh : deriv H q=d := dH.deriv
  rw [dh] at speed
  have shift : Tendsto (fun r : ℝ => q+r) (𝓝 0) (𝓝 q) := by simpa using ht.continuousAt.tendsto
  have shg : Tendsto (fun r : ℝ => g (q+r)) (𝓝 0) (𝓝 a) := by
    simpa [gv,Function.comp_def] using ga.continuousAt.tendsto.comp shift
  have qp : ∀ᶠ r in 𝓝 0, Inside wholeInputs[1]! (q+r) :=
    shift.eventually (inside_nhds _ _ (qInterior hq))
  have ap : ∀ᶠ r in 𝓝 0, Inside wholeInputs[0]! (g (q+r)) :=
    shg.eventually (inside_nhds _ _ (aInterior ha))
  have ff : ∀ᶠ r in 𝓝 0, force.eval (ins (q+r)) = 0 := shift.eventually gf
  refine ⟨a,q,g,s,w,ω,ha,hq,gv,ga,gf,ωpos,s₀,w₀,sAn,wAn,?_,?_,factors⟩
  · rw [speed]
    exact div_pos (by linarith) (by positivity)
  · filter_upwards [roots,localD,qp,ap,ff] with r er dr qr ar fr
    have p := congrArg Prod.fst er
    have y := congrArg Prod.snd er
    change s r^2-s r-w r^2-tr r/2=0 at p
    change w r*(2*s r-1)+rho r/2=0 at y
    have qr' := inside_holds qr
    have hin := KrylovAnalysis.in_boxes (inside_holds ar) qr'
      (fun i => (branch_spec _ qr' true i).1) (fun i => (branch_spec _ qr' false i).1)
    rw [characteristic_factor (coords (g (q+r)) (q+r)) hin fr]
    apply mul_eq_zero_of_right
    apply quadratic_root _ _ _ (rho r) _ p y
    have dv : D r = (tr r)^2-4*k.eval (ins (q+r)) := eval_disc _
    linarith [sq r dr]

#print axioms spectralCrossing

theorem signedSpectralCrossing : MixedContract.SpectralCrossing := by
  obtain ⟨a,q,g,s,w,ω,ha,hq,gv,ga,gf,ωp,s₀,w₀,sAn,wAn,speed,localRoot,factors⟩ := spectralCrossing
  let u := fun t i => branch true i t
  let v := fun t i => branch false i t
  have hi : ∀ j < wholeInputs.size, Holds wholeInputs[j]! (coords (g q) q j) := by
    rw [gv]; exact contained ha hq
  obtain ⟨cm,cm',cp,cp',_,_,_,_,core,external⟩ := KrylovAnalysis.quarticValues _ hi
  refine ⟨a,q,g,u,v,s,w,ω,ha,hq,gv,ga,?_,cm,cm',cp,cp',core,external,ωp,s₀,w₀,sAn,wAn,speed,localRoot,?_⟩
  · have ap : ∀ᶠ t in 𝓝 q, Inside wholeInputs[0]! (g t) := ga.continuousAt.tendsto.eventually
      (by rw [gv]; exact inside_nhds _ _ (aInterior ha))
    filter_upwards [gf,ap,inside_nhds _ _ (qInterior hq)] with t ft at' qt
    have qb := inside_holds qt
    have boxes := KrylovAnalysis.in_boxes (inside_holds at') qb
      (fun i => (branch_spec t qb true i).1) (fun i => (branch_spec t qb false i).1)
    have ordered (pos : Bool) : StrictMono (fun i => branch pos i t) := by
      intro i j hij
      have gap : ((boxAt wholeInputs pos i).hi:ℝ)<(boxAt wholeInputs pos j).lo := by
        exact_mod_cast wholeOrdered pos i j hij
      exact lt_of_mul_lt_mul_right ((branch_spec _ qb pos i).1.2.trans_lt
        (gap.trans_le (branch_spec _ qb pos j).1.1)) (by norm_num [scale])
    refine ⟨ordered true,ordered false,fun i => (branch_spec t qb true i).2,
      fun i => (branch_spec t qb false i).2,ft,?_⟩
    exact cramerEquations (coords (g t) t) boxes
  · intro z
    change characteristic (coords (g q) q) z = _
    rw [gv]
    exact factors z

#print axioms signedSpectralCrossing

end KrylovAnalysis.Mixed
