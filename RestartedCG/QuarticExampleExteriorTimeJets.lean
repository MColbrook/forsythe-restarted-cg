module

public import RestartedCG.QuarticExampleExteriorTimeJetsStatement
public import RestartedCG.QuarticExampleAnalyticWeightReturn
public import RestartedCG.QuarticExampleLiteralScaling
public import RestartedCG.QuarticExampleTimeCoefficient
public import RestartedCG.QuarticExampleQuadraticFactorJets
public import Mathlib.Analysis.Calculus.FDeriv.Analytic

@[expose] public section


open Filter
open scoped ContDiff Topology

namespace ForsytheCG

open ProofProject

private theorem analyticExteriorFactorMixed
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {F : X → X} {M : X → ℝ} (L : X →L[ℝ] ℝ) (b V e : X)
    (hf : AnalyticAt ℝ F b) (hm : AnalyticAt ℝ M b)
    (hEq : ∀ x, L (F x) = L x * M x) (hLb : L b = 0) (hLV : L V = 0)
    (hLe : L e = 1) :
    L ((fderiv ℝ (fderiv ℝ F) b V) e) = fderiv ℝ M b V := by
  let p := fun t : ℝ ↦ b + t • V
  have hline : HasDerivAt p V 0 := by
    simpa [p, id] using (((hasDerivAt_id (0 : ℝ)).smul_const V).const_add b)
  have hp : p 0 = b := by simp [p]
  have hA := hf.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hp.symm
  have hm' := hm.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hp.symm
  have hB := hA.clm_apply (hasDerivAt_const (0 : ℝ) e)
  have hLf := L.hasFDerivAt.comp_hasDerivAt 0 hB
  have hE : (fun t ↦ L (fderiv ℝ F (p t) e)) =ᶠ[𝓝 (0 : ℝ)] M ∘ p := by
    have htF := hline.continuousAt.eventually (by simpa only [hp] using hf.eventually_analyticAt)
    have htM := hline.continuousAt.eventually (by simpa only [hp] using hm.eventually_analyticAt)
    filter_upwards [htF, htM] with t hFt hMt
    have hdF := L.hasFDerivAt.comp (p t) (hFt.differentiableAt.hasFDerivAt)
    have hdM := L.hasFDerivAt.mul hMt.differentiableAt.hasFDerivAt
    have he : (L ∘ F) =ᶠ[𝓝 (p t)] (fun x ↦ L x * M x) :=
      Filter.Eventually.of_forall hEq
    have hD := hdF.unique (hdM.congr_of_eventuallyEq he)
    have hEv := congrArg (fun D : X →L[ℝ] ℝ ↦ D e) hD
    have hLp : L (p t) = 0 := by simp [p, hLb, hLV]
    simpa [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hLp, hLe,
      smul_eq_mul, Function.comp_apply] using hEv
  have hh := (hLf.congr_of_eventuallyEq hE.symm).unique hm'
  simpa only [map_zero, add_zero] using hh

set_option maxHeartbeats 950000 in
theorem prescribedExteriorTimeJets : PrescribedExteriorTimeJets := by
  intro α c v qStar omega d hd q hq z ha hz g x b V F B i C
  let M := fun y ↦ prescribedReturnMultiplier d y g
  let L := prescribedChartCoordinate i
  let E := prescribedWeightTwoDirections x
  let e := prescribedExteriorUnit g
  let p := fun t : ℝ ↦ b + t • V + t ^ 2 • E
  let m := fun t : ℝ ↦ z i * M (p t)
  let f := fun t : ℝ ↦ F (p t)
  have hb : b = (q, prescribedRawSheet (z 0)) := by
    refine Prod.ext rfl ?_
    funext j
    fin_cases j <;> rfl
  have hp : p 0 = b := by simp [p]
  have harg (t : ℝ) : (q, prescribedWeightScale t z) = p t := by
    apply Prod.ext
    · change q = q + t * 0 + t ^ 2 * 0
      ring
    · funext j
      fin_cases j <;>
        simp [p, b, V, E, x, prescribedChartBase, prescribedWeightOneDirections,
          prescribedWeightTwoDirections, prescribedChartMask, prescribedChartCoordinate,
          prescribedWeightScale, Prod.mk_add_mk, Prod.smul_mk, Pi.smul_apply, Pi.add_apply,
          smul_eq_mul]
  have hRaw : AnalyticAt ℝ F b ∧ AnalyticAt ℝ M b := by
    rw [hb]
    have hzero : (![0,0,0,0] : Fin 4 → ℝ) = 0 := by funext j; fin_cases j <;> rfl
    have hn : ‖(![0,0,0,0] : Fin 4 → ℝ)‖ + |(0 : ℝ)| + |(0 : ℝ)| ≤ supplementDyadic (-1000000) := by
      rw [hzero, norm_zero, abs_zero, add_zero, add_zero]
      exact (zpow_pos (by norm_num) _).le
    obtain ⟨heF, heM⟩ := prescribedAnalyticWeightReturn α c v qStar omega hd q hq
      (prescribedRawSheet (z 0)) ha hn
    exact ⟨heF, heM g⟩
  have hm₀ : M b = 1 := by
    rw [hb]
    exact (prescribedLiteralSheetNeutrality α c v qStar omega hd q hq (z 0) ha).2 g
  have hpa : AnalyticAt ℝ p 0 := by
    exact (analyticAt_const.add (analyticAt_id.smul analyticAt_const)).add
      ((analyticAt_id.pow 2).smul analyticAt_const)
  have hMa : AnalyticAt ℝ (M ∘ p) 0 := hRaw.2.comp_of_eq hpa hp
  have hFa : AnalyticAt ℝ f 0 := hRaw.1.comp_of_eq hpa hp
  have hma : AnalyticAt ℝ m 0 := (analyticAt_const.mul hMa)
  have hpc : HasDerivAt p V 0 := by
    have hv := ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add b
    have he := ((hasDerivAt_id (0 : ℝ)).pow 2).smul_const E
    change HasDerivAt ((fun t : ℝ ↦ b + t • V) + fun t ↦ t ^ 2 • E) V 0
    simpa [id] using hv.add he
  have hmix := analyticExteriorFactorMixed L b V e hRaw.1 hRaw.2
    (fun y ↦ (prescribedLiteralScaling d 0 y.1 y.2 g).1)
    (by fin_cases g <;> rfl) (by fin_cases g <;> rfl)
    (by fin_cases g <;> simp [L,i,e,prescribedExteriorUnit,prescribedChartCoordinate])
  have hD := (hRaw.2.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpc hp.symm).const_mul (z i)
  have hmD : deriv m 0 = z i * L (B V e) := by
    rw [← hmix] at hD
    exact hD.deriv
  have hf : L ∘ f = fun t ↦ t ^ 2 * m t := by
    funext t
    have hh := (prescribedLiteralScaling d t q (prescribedWeightScale t z) g).1
    change L (F (q, prescribedWeightScale t z)) = prescribedWeightScale t z i * M (q, prescribedWeightScale t z) at hh
    change L (F (p t)) = t ^ 2 * m t
    rw [harg t] at hh
    rw [hh]
    have hz : prescribedWeightScale t z i = t ^ 2 * z i := by fin_cases g <;> rfl
    rw [hz]
    dsimp [m]
    ring
  have hj := prescribedQuadraticFactorJets hma
  have hC (k : ℕ) (hk : k ≤ 3) :
      C k = (Nat.factorial k : ℝ)⁻¹ • iteratedDeriv k (L ∘ f) 0 := by
    have he := prescribedPhysicalTimeCoefficient α c v qStar omega hd q hq z ha hz k (by omega)
    have hFunc : (fun t : ℝ ↦ prescribedConjugatedReturn d (q, prescribedWeightScale t z)) = f :=
      funext (fun t ↦ congrArg F (harg t))
    rw [hFunc] at he
    have hCL := congrArg L he
    rw [map_smul] at hCL
    change C k = (Nat.factorial k : ℝ)⁻¹ • L (iteratedDeriv k f 0) at hCL
    have hProj := L.iteratedFDeriv_comp_left (hFa.contDiffAt (n := (3 : ℕ))) (i := k) (by exact_mod_cast hk)
    rw [iteratedDeriv_eq_iteratedFDeriv, hProj]
    exact hCL
  have hmV : m 0 = z i := by simp [m,hp,hm₀]
  refine ⟨?_, ?_, ?_⟩
  · rw [hC 1 (by decide), hf, hj.1]
    simp
  · rw [hC 2 (by decide), hf, hj.2.1, hmV]
    norm_num [smul_eq_mul] <;> ring
  · rw [hC 3 (by decide), hf, hj.2.2, hmD]
    change (Nat.factorial 3 : ℝ)⁻¹ * (6 * (z i * L (B V e))) = z i * L (B V e)
    norm_num <;> ring

end ForsytheCG
