module
public import Krylov.BranchFieldIdentity
public import Krylov.BranchFieldIdentityContinuation
public import Krylov.BranchFieldIdentityContract
public import Krylov.QuarticPulledBackField

@[expose] public section
noncomputable section
open ForsytheCG ProofProject Set Filter
open scoped Topology

namespace KrylovAnalysis.QuarticBranch

local notation "E" => (Fin 7 → ℝ)
local notation "d₄" => restartFourBranchSelectedData restartFourCriticalAlphaBounds_certified
local notation "A₄" => Function.uncurry pulledBackWeightField
local notation "S₄" => prescribedScalarLeadingField (d := d₄) prescribedBranchCertificate
local notation "q₄" => RestartFourAlgebraicData.qStar d₄
local notation "α₄" => RestartFourAlgebraicData.alpha d₄

/-- A line in the intrinsic normal direction through the reference tangent
coordinates. On this line the four quadratic coefficients can be read off at u=1. -/
def normalLine (a u : ℝ) : E :=
  ![a, u, restartFourCriticalB d₄ q₄ 0, restartFourCriticalB d₄ q₄ 1,
    restartFourCriticalB d₄ q₄ 2, 0, 0]

def normalProbe (qa : ℝ × ℝ) : ℝ × E := (qa.1, normalLine qa.2 1)

/-- The four entries of the quadratic correction obtained by inspecting the
physical leading field at unit intrinsic normal coordinate. -/
def normalCorrection (qa : ℝ × ℝ) : E :=
  A₄ (normalProbe qa) - restartFourLeadingFamily d₄ (normalProbe qa)

def branchBeta (qa : ℝ × ℝ) : ℝ := normalCorrection qa 1
def branchQTwo (qa : ℝ × ℝ) (j : Fin 3) : ℝ :=
  normalCorrection qa (j.succ.succ.castAdd 2)

/-- Equation (S.3.12), with the coefficients determined by the exact weight
map and the polynomial-factor change of variables. -/
def branchScalarField := restartFourLeadingFamilyWithQuadratic d₄ branchBeta branchQTwo

private theorem pulledAt {q : ℝ} (hq : q ∈ restartFourQInterval) {z : E}
    (hz : z 0 = α₄ q) : AnalyticAt ℝ A₄ (q,z) := by
  apply pulledBackFieldAnalytic hq
  · rw [hz]
    exact (prescribedBranchCertificate.2.2.2.2.2.1 q hq).2.2.2.1
  · rw [hz,sub_self,abs_zero]
    exact (zpow_pos (by norm_num) _).le

private theorem probeAnalytic (qa : ℝ × ℝ) : AnalyticAt ℝ normalProbe qa := by
  apply analyticAt_fst.prod
  apply analyticAt_pi_iff.mpr
  intro i
  fin_cases i <;> first | exact analyticAt_snd | exact analyticAt_const

theorem correctionAnalytic {q : ℝ} (hq : q ∈ restartFourQInterval) :
    AnalyticAt ℝ normalCorrection (q, α₄ q) := by
  have hA := pulledAt (z := normalLine (α₄ q) 1) hq rfl
  have hZ := zeroQuadraticAnalytic (d := d₄) prescribedBranchCertificate hq
    (z₀ := normalLine (α₄ q) 1) rfl
  exact (hA.sub hZ).comp_of_eq (probeAnalytic (q,α₄ q)) rfl

private theorem originalAt {z : E} (hz : z 0 = α₄ q₄) :
    AnalyticAt ℝ S₄ (q₄,z) := by
  have hd : IsRestartFourAlgebraicHopfCertificate d₄ := prescribedBranchCertificate
  exact quadraticFamilyAnalytic hd hd.2.2.2.2.2.2.1 hz
    (restartFourCurrentActualBeta_analyticAt hd) (restartFourCurrentActualQTwo_analyticAt hd)

private theorem probeCoefficients (qa : ℝ × ℝ) (h : A₄ (normalProbe qa) = S₄ (normalProbe qa)) :
    branchBeta qa = restartFourCurrentActualBeta d₄ prescribedBranchCertificate qa ∧
    branchQTwo qa = restartFourCurrentActualQTwo d₄ prescribedBranchCertificate qa := by
  have hE : normalCorrection qa =
      S₄ (normalProbe qa) - restartFourLeadingFamily d₄ (normalProbe qa) := by
    unfold normalCorrection
    rw [h]
  constructor
  · unfold branchBeta
    rw [hE]
    simp [prescribedScalarLeadingField, restartFourLeadingFamilyWithQuadratic,
      restartFourLeadingFamily, restartFourLeadingField, normalProbe, normalLine]
  · funext j
    unfold branchQTwo
    rw [hE]
    fin_cases j <;> simp [prescribedScalarLeadingField, restartFourLeadingFamilyWithQuadratic,
      restartFourLeadingFamily, restartFourLeadingField, normalProbe, normalLine]

/-- Agreement with the intrinsic quadratic coefficients calculated as second
derivatives of the two-restart return. The identity theorem extends the
physical formula from u=0 to the unit normal probe without restricting q or a
to the center of the germ. -/
theorem coefficientGermOf
    (hbase : A₄ =ᶠ[𝓝 (q₄,restartFourLeadingEquilibrium d₄ q₄)] S₄) :
    ∀ᶠ qa in 𝓝 (q₄,α₄ q₄),
      branchBeta qa = restartFourCurrentActualBeta d₄ prescribedBranchCertificate qa ∧
      branchQTwo qa = restartFourCurrentActualQTwo d₄ prescribedBranchCertificate qa := by
  let l := fun u : ℝ ↦ (q₄,normalLine (α₄ q₄) u)
  have hl : Continuous l := by
    apply continuous_const.prodMk
    apply continuous_pi
    intro i
    fin_cases i <;> first | exact continuous_id | exact continuous_const
  have hd : IsRestartFourAlgebraicHopfCertificate d₄ := prescribedBranchCertificate
  have hF : AnalyticOnNhd ℝ A₄ (range l) := by
    rintro _ ⟨u,rfl⟩
    exact pulledAt hd.2.2.2.2.2.2.1 rfl
  have hG : AnalyticOnNhd ℝ S₄ (range l) := by
    rintro _ ⟨u,rfl⟩
    exact originalAt rfl
  have h1 : A₄ =ᶠ[𝓝 (normalProbe (q₄,α₄ q₄))] S₄ :=
    continueGerm hF hG (isPreconnected_range hl) (mem_range_self 0) hbase (mem_range_self 1)
  exact ((probeAnalytic _).continuousAt.tendsto.eventually h1).mono (fun qa h ↦ probeCoefficients qa h)

private theorem scalarFieldAt {q : ℝ} (hq : q ∈ restartFourQInterval) {z : E}
    (hz : z 0 = α₄ q) : AnalyticAt ℝ branchScalarField (q,z) := by
  have hC := correctionAnalytic hq
  have hP (i : Fin 7) : AnalyticAt ℝ (fun qa ↦ normalCorrection qa i) (q, α₄ q) :=
    ((ContinuousLinearMap.proj i : E →L[ℝ] ℝ).analyticAt _).comp hC
  exact quadraticFamilyAnalytic prescribedBranchCertificate hq hz (hP 1)
    (fun j ↦ hP (j.succ.succ.castAdd 2))

private theorem oldScalarGermOf
    (hbase : A₄ =ᶠ[𝓝 (q₄,restartFourLeadingEquilibrium d₄ q₄)] S₄) :
    branchScalarField =ᶠ[𝓝 (q₄,restartFourLeadingEquilibrium d₄ q₄)] S₄ := by
  let qa := fun x : ℝ × E ↦ (x.1,x.2 0)
  have hc : Continuous qa := continuous_fst.prodMk ((continuous_apply 0).comp continuous_snd)
  have h := (hc.continuousAt (x := (q₄,restartFourLeadingEquilibrium d₄ q₄))).tendsto.eventually (coefficientGermOf hbase)
  filter_upwards [h] with x hx
  have hβ : branchBeta (x.1,x.2 0) = _ := hx.1
  have hQ : branchQTwo (x.1,x.2 0) = _ := hx.2
  simp only [branchScalarField, prescribedScalarLeadingField, restartFourLeadingFamilyWithQuadratic,
    restartFourLeadingField, hβ, hQ, qa]

/-- The exact scalar coefficient germs at the Hopf point determine these
coefficients on the entire certified parameter interval. -/
theorem coefficientGerm :
    ∀ᶠ qa in 𝓝 (q₄,α₄ q₄),
      branchBeta qa = restartFourCurrentActualBeta d₄ prescribedBranchCertificate qa ∧
      branchQTwo qa = restartFourCurrentActualQTwo d₄ prescribedBranchCertificate qa :=
  coefficientGermOf pulledBackFieldCriticalGerm

/-- The seven scalar equations with their intrinsic quadratic coefficients
agree with the pulled-back weight equations throughout a neighborhood of
every point on the sheet a=α(q), including the endpoint parameters. -/
theorem scalarFormulaOnBranch {q : ℝ} (hq : q ∈ restartFourQInterval)
    {z : E} (hz : z 0 = α₄ q) :
    branchScalarField =ᶠ[𝓝 (q,z)] A₄ := by
  have hd : IsRestartFourAlgebraicHopfCertificate d₄ := prescribedBranchCertificate
  let Q := restartFourQInterval
  let f := fun x : Q × E ↦ ((x.1 : ℝ),Function.update x.2 0 (α₄ x.1))
  have hQ : IsPreconnected Q := isPreconnected_Icc
  let _ : PreconnectedSpace Q := isPreconnected_iff_preconnectedSpace.mp hQ
  have hcα : ContinuousOn α₄ Q :=
    fun r hr ↦ (hd.2.2.1 r hr).continuousAt.continuousWithinAt
  have hca : Continuous (fun x : Q × E ↦ α₄ x.1) :=
    (continuousOn_iff_continuous_domRestrict.mp hcα).comp continuous_fst
  have hc : Continuous f := by
    apply (continuous_subtype_val.comp continuous_fst).prodMk
    apply continuous_pi
    intro i
    by_cases hi : i = 0
    · subst i
      simpa [Function.update] using hca
    · simpa [Function.update_of_ne hi,Function.comp_def] using (continuous_apply i).comp (continuous_snd : Continuous (Prod.snd : Q × E → E))
  have hF : AnalyticOnNhd ℝ branchScalarField (range f) := by
    rintro _ ⟨x,rfl⟩
    exact scalarFieldAt x.1.2 (by simp)
  have hA : AnalyticOnNhd ℝ A₄ (range f) := by
    rintro _ ⟨x,rfl⟩
    exact pulledAt x.1.2 (by simp)
  have hmem {r : ℝ} (hr : r ∈ Q) {v : E} (hv : v 0 = α₄ r) : (r,v) ∈ range f := by
    refine ⟨(⟨r,hr⟩, v), Prod.ext rfl ?_⟩
    change Function.update v 0 (α₄ r) = v
    rw [← hv,Function.update_eq_self]
  exact continueGerm hF hA (isPreconnected_range hc) (hmem hd.2.2.2.2.2.2.1 rfl)
    ((oldScalarGermOf pulledBackFieldCriticalGerm).trans pulledBackFieldCriticalGerm.symm) (hmem hq hz)

/-- For each certified parameter, (S.3.12) is the time derivative at zero
of the actual rescaled two-restart map in its local scalar chart. -/
theorem scalarFormulaIsExact {q : ℝ} (hq : q ∈ restartFourQInterval) :
    (fun z ↦ branchScalarField (q,z)) =ᶠ[𝓝 (restartFourLeadingEquilibrium d₄ q)]
      recenteredField q hq := by
  have h := scalarFormulaOnBranch (z := restartFourLeadingEquilibrium d₄ q) hq rfl
  have hi : Continuous (fun z : E ↦ (q,z)) := continuous_const.prodMk continuous_id
  have he : (fun z ↦ branchScalarField (q,z)) =ᶠ[𝓝 (restartFourLeadingEquilibrium d₄ q)] pulledBackWeightField q :=
    hi.continuousAt.tendsto.eventually h
  exact he.trans (eqPulledBackOfIdentity hq _ (fieldIdentity hq)).symm

theorem scalarWeightIdentity {q : ℝ} (hq : q ∈ restartFourQInterval) :
    ∀ᶠ z in 𝓝 (restartFourLeadingEquilibrium d₄ q),
      prescribedLeadingWeightField d₄ (q,prescribedScalarToWeightChartAtZero d₄ q z) =
        fderiv ℝ (prescribedScalarToWeightChartAtZero d₄ q) z (branchScalarField (q,z)) := by
  filter_upwards [scalarFormulaIsExact hq, fieldIdentity hq] with z hS hw
  rw [hS]
  exact hw

theorem scalarConjugacy : KrylovTheorems.QuarticScalarConjugacy := by
  refine ⟨prescribedBranchCertificate, branchBeta, branchQTwo, ?_, coefficientGerm, ?_⟩
  · intro q hq
    have hc := correctionAnalytic hq
    have hp (i : Fin 7) : AnalyticAt ℝ (fun qa ↦ normalCorrection qa i) (q,α₄ q) :=
      ((ContinuousLinearMap.proj i : E →L[ℝ] ℝ).analyticAt _).comp hc
    exact ⟨hp 1,analyticAt_pi_iff.mpr (fun j ↦ hp (j.succ.succ.castAdd 2))⟩
  · intro q hq
    let K := prescribedScalarToWeightChartAtZero d₄ q
    let S := fun x ↦ branchScalarField (q,x)
    let W := fun w ↦ prescribedLeadingWeightField d₄ (q,w)
    let p := restartFourLeadingEquilibrium d₄ q
    let w := prescribedWeightedCenter d₄ q
    have hcenter : K p = w := prescribedScalarToWeightChartAtZero_center _ _
    obtain ⟨he,hs,hew,ht,hws,hA,hI,hb⟩ := (analyticChart hq).choose_spec
    obtain ⟨hzero,hSA,hJ,hP⟩ := jacobianOfIdentity hq S (scalarWeightIdentity hq)
    change (fderiv ℝ W (K p)).comp (fderiv ℝ K p) = _ at hJ
    rw [hcenter] at hJ
    refine ⟨localChart hq,he,hs,hew,ht,hws,hA,hI,?_,?_,hzero,weightEquilibrium hq,hSA,hJ,hP⟩
    · rw [← he]
      exact hb
    · filter_upwards [recenteredJet hq,scalarFormulaIsExact hq,scalarWeightIdentity hq] with x hx hE hW
      refine ⟨?_,hW⟩
      change HasDerivAt (fun t ↦ recenteredReturn q hq t x) (branchScalarField (q,x)) 0
      rw [hE]
      exact hx.1

end KrylovAnalysis.QuarticBranch

#print axioms KrylovAnalysis.QuarticBranch.coefficientGerm
#print axioms KrylovAnalysis.QuarticBranch.scalarFormulaOnBranch
#print axioms KrylovAnalysis.QuarticBranch.scalarFormulaIsExact
#print axioms KrylovAnalysis.QuarticBranch.scalarWeightIdentity
#print axioms KrylovAnalysis.QuarticBranch.scalarConjugacy
