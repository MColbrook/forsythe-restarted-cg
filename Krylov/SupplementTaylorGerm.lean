module
public import RestartedCG.AnalyticScaleDivision
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.TaylorIntegral

@[expose] public section
noncomputable section

open Filter Asymptotics Set
open scoped Topology BigOperators

namespace ForsytheKrylov.SupplementTaylorGerm

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

def coeff (F : ℝ × P → ℝ) (k : ℕ) (p : P) : ℝ :=
  (k.factorial : ℝ)⁻¹ * iteratedFDeriv ℝ k F (0,p) (fun _ => (1,0))

def numerator (F : ℝ × P → ℝ) (m : ℕ) (x : P × ℝ) : ℝ :=
  F (x.2,x.1) - ∑ k ∈ Finset.range m, x.2^k * coeff F k x.1

theorem coeff_analytic {F : ℝ × P → ℝ} {p : P} (hf : AnalyticAt ℝ F (0,p)) (k : ℕ) :
    AnalyticAt ℝ (coeff F k) p := by
  let eval : ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × P) ℝ →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun L => L (fun _ => (1,0))
        map_add' := by intro a b; rfl
        map_smul' := by intro a b; rfl } 1 (by
          intro L
          simp only [one_mul]
          apply L.unit_le_opNorm
          apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
          intro i
          simp [Prod.norm_def])
  have hh : AnalyticOnNhd ℝ F {x | AnalyticAt ℝ F x} := fun _ hx => hx
  have hd := hh.iteratedFDeriv k (0,p) hf
  have hc : AnalyticAt ℝ (fun y : P => ((0:ℝ),y)) p := analyticAt_const.prod analyticAt_id
  exact analyticAt_const.mul ((eval.analyticAt _).comp (hd.comp hc))

private theorem numerator_analytic {F : ℝ × P → ℝ} {p : P} (hf : AnalyticAt ℝ F (0,p)) (m : ℕ) :
    AnalyticAt ℝ (numerator F m) (p,0) := by
  have hF : AnalyticAt ℝ (fun x : P × ℝ => F (x.2,x.1)) (p,0) :=
    hf.comp (f := fun x : P × ℝ => (x.2,x.1)) (analyticAt_snd.prod analyticAt_fst)
  apply hF.sub
  let f := fun (k : ℕ) (x : P × ℝ) => x.2^k * coeff F k x.1
  have hC (k : ℕ) : AnalyticAt ℝ (fun x : P × ℝ => coeff F k x.1) (p,0) :=
    AnalyticAt.comp (g:=coeff F k) (f:=Prod.fst) (coeff_analytic hf k) analyticAt_fst
  convert
    (Finset.range m).analyticAt_sum (f := f) (c := (p,0)) (fun k _ =>
      (analyticAt_snd.pow k).mul (hC k)) using 1
  ext x
  simp only [Finset.sum_apply,f]

private theorem numerator_order {F : ℝ × P → ℝ} {p : P} (hf : AnalyticAt ℝ F (0,p)) (m : ℕ) :
    (fun t : ℝ => numerator F m (p,t)) =O[𝓝 0] (fun t => t^m) := by
  obtain ⟨u,r,hu⟩ := hf
  have hO := (show HasFPowerSeriesAt F u (0,p) from ⟨r,hu⟩).isBigO_sub_partialSum_pow m
  have ht : Tendsto (fun t : ℝ => (t, (0 : P))) (𝓝 0) (𝓝 0) :=
    continuousAt_id.prodMk continuousAt_const
  have h := hO.comp_tendsto ht
  have hc (k : ℕ) : u k (fun _ => ((1 : ℝ), (0 : P))) = coeff F k p := by
    unfold coeff
    rw [← hu.factorial_smul]
    have hfac : (k.factorial:ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
    simp [nsmul_eq_mul, hfac]
  have hterm (k : ℕ) (t : ℝ) :
      u k (fun _ => (t,(0 : P))) = t^k * coeff F k p := by
    rw [← hc]
    calc
      _ = u k (fun _ => t • ((1:ℝ),(0:P))) := by simp
      _ = _ := by simp only [ContinuousMultilinearMap.map_smul_univ,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  apply Asymptotics.isBigO_iff.mpr
  obtain ⟨C,hC⟩ := Asymptotics.isBigO_iff.mp h
  refine ⟨C,?_⟩
  filter_upwards [hC] with t ht
  simpa only [Function.comp_apply, Prod.mk_add_mk, zero_add, add_zero,
    FormalMultilinearSeries.partialSum, hterm, numerator, Prod.norm_def, norm_zero,
    max_eq_left (norm_nonneg t), norm_pow, Real.norm_eq_abs, max_eq_left (abs_nonneg t),
    abs_pow, abs_abs] using ht

variable [FiniteDimensional ℝ P]

/-- Analytic division by the time scale after subtracting the first m Taylor coefficients. -/
theorem factor {F : ℝ × P → ℝ} {p : P} (hf : AnalyticAt ℝ F (0,p)) (m : ℕ) :
    ∃ g : P × ℝ → ℝ, AnalyticAt ℝ g (p,0) ∧
      ∀ᶠ x in 𝓝 (p,0), numerator F m x = x.2^m * g x := by
  apply RestartedCG.analyticScaleDivision P m _ p (numerator_analytic hf m)
  have hi : Tendsto (fun y : P => ((0:ℝ),y)) (𝓝 p) (𝓝 (0,p)) :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [hi.eventually hf.eventually_analyticAt] with y hy
  exact (numerator_order hy m).mono inf_le_left

def tail (F : ℝ × P → ℝ) (m : ℕ) (x : P × ℝ) : ℝ :=
  if x.2 = 0 then coeff F m x.1 else numerator F m x / x.2^m

theorem tail_analytic_zero {F : ℝ × P → ℝ} {p : P} (hf : AnalyticAt ℝ F (0,p)) (m : ℕ) :
    AnalyticAt ℝ (tail F m) (p,0) := by
  obtain ⟨g,hg,heg⟩ := factor hf m
  obtain ⟨h,hh,heh⟩ := factor hf (m+1)
  have heq := heg.and heh
  apply hg.congr
  filter_upwards [heq, eventually_mem_nhds_iff.mpr heq, hg.eventually_analyticAt,
    hh.eventually_analyticAt] with x hx hx' hg' hh'
  rcases x with ⟨a,t⟩
  by_cases ht : t = 0
  · subst t
    simp only [tail,ite_true]
    have hi : Tendsto (fun v : ℝ => (a,v)) (𝓝 0) (𝓝 (a,0)) :=
      continuousAt_const.prodMk continuousAt_id
    let l := 𝓝[≠] (0 : ℝ)
    have hg0 := (hg'.continuousAt.tendsto.comp hi).mono_left
      (show l ≤ 𝓝 0 from inf_le_left)
    have hh0 := (hh'.continuousAt.tendsto.comp hi).mono_left
      (show l ≤ 𝓝 0 from inf_le_left)
    have ht0 : Tendsto id l (𝓝 (0:ℝ)) := tendsto_id.mono_left inf_le_left
    have he : (fun v : ℝ => g (a,v)) =ᶠ[l] fun v => coeff F m a + v*h (a,v) := by
      filter_upwards [(hi.eventually hx').filter_mono (show l ≤ 𝓝 0 from inf_le_left),
        (self_mem_nhdsWithin : ∀ᶠ v in l, v ∈ ({0}ᶜ : Set ℝ))] with v hE hv
      have hnv : v ≠ 0 := hv
      have hm := hE.1
      have hn := hE.2
      simp only [numerator, Finset.sum_range_succ, pow_succ] at hm hn
      apply mul_left_cancel₀ (pow_ne_zero m hnv)
      linarith only [hm,hn]
    have hlim := tendsto_const_nhds (x:=coeff F m a) |>.add (ht0.mul hh0)
    simpa using (tendsto_nhds_unique hg0 (hlim.congr' he.symm))
  · simp [tail,ht,hx.1,mul_div_cancel_left₀, pow_ne_zero m ht]

omit [FiniteDimensional ℝ P] in
theorem tail_analytic_nonzero {F : ℝ × P → ℝ} {p : P} {t : ℝ}
    (h0 : AnalyticAt ℝ F (0,p)) (hf : AnalyticAt ℝ F (t,p)) (ht : t ≠ 0) (m : ℕ) :
    AnalyticAt ℝ (tail F m) (p,t) := by
  have hF : AnalyticAt ℝ (fun x : P × ℝ => F (x.2,x.1)) (p,t) :=
    hf.comp (f := fun x : P × ℝ => (x.2,x.1)) (analyticAt_snd.prod analyticAt_fst)
  have hsum : AnalyticAt ℝ (fun x : P × ℝ => ∑ k ∈ Finset.range m, x.2^k * coeff F k x.1) (p,t) := by
    let f := fun (k : ℕ) (x : P × ℝ) => x.2^k * coeff F k x.1
    have hC (k : ℕ) : AnalyticAt ℝ (fun x : P × ℝ => coeff F k x.1) (p,t) :=
      AnalyticAt.comp (g:=coeff F k) (f:=Prod.fst) (coeff_analytic h0 k) analyticAt_fst
    convert
      (Finset.range m).analyticAt_sum (f := f) (c := (p,t)) (fun k _ =>
        (analyticAt_snd.pow k).mul (hC k)) using 1
    ext x
    simp only [Finset.sum_apply,f]
  apply ((hF.sub hsum).div (analyticAt_snd.pow m) (pow_ne_zero m ht)).congr
  filter_upwards [continuous_snd.continuousAt.eventually_ne ht] with x hx
  simp [tail,hx,numerator]

end ForsytheKrylov.SupplementTaylorGerm
