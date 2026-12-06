module

public import Krylov.MixedElevation
public import Krylov.MixedSpectralBranch

@[expose] public section

namespace KrylovAnalysis.Mixed
open Filter ProofProject
open scoped Topology

/-- Two scalar implicit-function applications with parameters (ε,q,a).
An equilibrium with a transverse scalar crossing persists for all small
ε; q and a both vary analytically. The derivative with respect to q
along the continued equilibrium stays strictly negative. -/
theorem analyticCrossingContinuation (F H : (ℝ × ℝ) × ℝ → ℝ) (a q : ℝ)
    (fA : AnalyticAt ℝ F ((0,q),a)) (hA : AnalyticAt ℝ H ((0,q),a))
    (fv : F ((0,q),a)=0) (hv : H ((0,q),a)=0)
    (fd : deriv (fun u => F ((0,q),u)) a≠0)
    (g : ℝ → ℝ) (ga : AnalyticAt ℝ g q) (gv : g q=a)
    (gf : ∀ᶠ u in 𝓝 q,F ((0,u),g u)=0)
    (speed : deriv (fun u => H ((0,u),g u)) q<0) :
    ∃ (A : ℝ × ℝ → ℝ) (Q : ℝ → ℝ), AnalyticAt ℝ A (0,q) ∧ A (0,q)=a ∧
      AnalyticAt ℝ Q 0 ∧ Q 0=q ∧ (∀ᶠ u in 𝓝 q,A (0,u)=g u) ∧
      (∀ᶠ z in 𝓝 ((0:ℝ),q), F (z,A z)=0) ∧
      ∀ᶠ e in 𝓝 (0:ℝ), let z := (e,Q e)
        F (z,A z)=0 ∧ H (z,A z)=0 ∧ deriv (fun u => H ((e,u),A (e,u))) (Q e)<0 := by
  obtain ⟨A,av,aa,af,unique⟩ := analytic_zero_unique_of_simple F (0,q) a fA fv fd
  have path : Tendsto (fun u : ℝ => (((0:ℝ),u),g u)) (𝓝 q) (𝓝 ((0,q),a)) := by
    rw [← gv]
    exact (continuousAt_const.prodMk continuousAt_id |>.prodMk ga.continuousAt).tendsto
  have coincide : ∀ᶠ u in 𝓝 q, A (0,u)=g u := by
    filter_upwards [path.eventually unique,gf] with u u1 u2
    exact u1.mp u2
  let K := fun z : ℝ×ℝ => H (z,A z)
  have ha' : AnalyticAt ℝ H ((0,q),A (0,q)) := by rw [av]; exact hA
  have ka : AnalyticAt ℝ K (0,q) := ha'.comp (f:=fun z => (z,A z)) (analyticAt_id.prod aa)
  have kv : K (0,q)=0 := by dsimp [K]; rw [av,hv]
  have kgerm : (fun u => K (0,u)) =ᶠ[𝓝 q] fun u => H ((0,u),g u) :=
    coincide.mono (fun u eq => congrArg (fun c => H ((0,u),c)) eq)
  have kd : deriv (fun u => K (0,u)) q<0 := by rw [kgerm.deriv_eq]; exact speed
  obtain ⟨Q,qv,qa,qk⟩ := analytic_zero_of_simple K 0 q ka kv kd.ne
  have ev : Tendsto (fun e : ℝ => (e,Q e)) (𝓝 0) (𝓝 ((0:ℝ),q)) := by
    rw [← qv]
    exact (continuousAt_id.prodMk qa.continuousAt).tendsto
  let slope := fun z : ℝ×ℝ => fderiv ℝ K z (0,1)
  have kc : ContDiffAt ℝ 2 K (0,q) := ka.contDiffAt
  have df : ContinuousAt (fderiv ℝ K) (0,q) := (kc.fderiv_right (m:=1) (by norm_num)).continuousAt
  have sc : ContinuousAt slope (0,q) := df.clm_apply continuousAt_const
  have ident {z : ℝ×ℝ} (az : AnalyticAt ℝ K z) : slope z=deriv (fun r => K (z.1,r)) z.2 :=
    ProofProject.AnalyticAt.fderiv_comp_inr_apply_one_eq_deriv_slice az
  have neg : slope (0,q)<0 := (ident ka).trans_lt kd
  have nearNeg := sc.eventually_lt continuousAt_const neg
  have nearAn : ∀ᶠ z in 𝓝 ((0:ℝ),q), AnalyticAt ℝ K z := ka.eventually_analyticAt
  refine ⟨A,Q,aa,av,qa,qv,coincide,af,?_⟩
  filter_upwards [ev.eventually af,qk,ev.eventually nearNeg,ev.eventually nearAn] with e f0 h0 ns an
  exact ⟨f0,h0,(ident an).symm.trans_lt ns⟩

#print axioms analyticCrossingContinuation

end KrylovAnalysis.Mixed
