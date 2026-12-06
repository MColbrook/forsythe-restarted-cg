module
public import Krylov.QuarticBranchCharts
public import RestartedCG.QuarticExampleExactWeightTimeDerivative

@[expose] public section
noncomputable section
open ForsytheCG ProofProject Set Filter
open scoped Topology

namespace KrylovAnalysis.QuarticBranch

local notation "E" => (Fin 7 → ℝ)
local notation "d₄" => restartFourBranchSelectedData restartFourCriticalAlphaBounds_certified

def localChart {q : ℝ} (hq : q ∈ restartFourQInterval) : OpenPartialHomeomorph E E :=
  (analyticChart hq).choose

/-- The exact rescaled two-restart map in the limiting scalar coordinates. -/
def recenteredReturn (q : ℝ) (hq : q ∈ restartFourQInterval) (t : ℝ) (z : E) : E :=
  (localChart hq).symm
    (prescribedWeightReturnExtended d₄ q (t, prescribedScalarToWeightChartAtZero d₄ q z))

/-- The first time derivative of the exact recentered return. -/
def recenteredField (q : ℝ) (hq : q ∈ restartFourQInterval) (z : E) : E :=
  deriv (fun t ↦ recenteredReturn q hq t z) 0

theorem recenteredJet {q : ℝ} (hq : q ∈ restartFourQInterval) :
    ∀ᶠ z in 𝓝 (restartFourLeadingEquilibrium d₄ q),
      HasDerivAt (fun t : ℝ ↦ recenteredReturn q hq t z) (recenteredField q hq z) 0 ∧
      prescribedLeadingWeightField d₄ (q, prescribedScalarToWeightChartAtZero d₄ q z) =
        fderiv ℝ (prescribedScalarToWeightChartAtZero d₄ q) z (recenteredField q hq z) := by
  let e := localChart hq
  let p := restartFourLeadingEquilibrium d₄ q
  let w := prescribedWeightedCenter d₄ q
  obtain ⟨he,hsrc,hew,htgt,_,hEA,hIA,_⟩ := (analyticChart hq).choose_spec
  change (e : E → E) = prescribedScalarToWeightChartAtZero d₄ q at he
  change p ∈ e.source at hsrc
  change e p = w at hew
  change w ∈ e.target at htgt
  change AnalyticAt ℝ (⇑e) p at hEA
  change AnalyticAt ℝ (⇑e.symm) w at hIA
  have near (P : E → Prop) (hP : ∀ᶠ y in 𝓝 w, P y) : ∀ᶠ x in 𝓝 p, P (e x) := by
    rw [← hew] at hP
    exact hEA.continuousAt.tendsto.eventually hP
  have hsize := prescribedWeightedCenterBelowTimeMagnitude restartFourCriticalAlphaBounds_certified
    (d := d₄) rfl prescribedBranchCertificate q hq
  have hstrip : |w 0 - (d₄).alpha q| < supplementDyadic (-24) := by
    change |(d₄).alpha q - (d₄).alpha q| < (2:ℝ)^(-24:ℤ)
    rw [sub_self, abs_zero]
    positivity
  have hs : ∀ᶠ y in 𝓝 w, |y 0 - (d₄).alpha q| < supplementDyadic (-24) :=
    (((continuous_apply 0).sub continuous_const).abs.continuousAt).eventually_lt continuousAt_const hstrip
  have hn : ∀ᶠ y in 𝓝 w, ‖y‖ < prescribedTimeMagnitude :=
    continuous_norm.continuousAt.eventually_lt continuousAt_const hsize
  filter_upwards [e.open_source.mem_nhds hsrc, near _ hIA.eventually_analyticAt,
    hEA.eventually_analyticAt,near _ hs,near _ hn] with z hz hsA hzA hzstrip hznorm
  let F := fun t : ℝ ↦ prescribedWeightReturnExtended d₄ q (t,e z)
  let G := prescribedLeadingWeightField d₄ (q,e z)
  have hD := prescribedExactWeightTimeDerivative (d₄).alpha (d₄).amplitude (d₄).tangent
    (d₄).qStar (d₄).omegaStar prescribedBranchCertificate q hq (e z) hzstrip hznorm
  rw [show restartFourDataOf (d₄).alpha (d₄).amplitude (d₄).tangent (d₄).qStar (d₄).omegaStar = d₄ from rfl] at hD
  have hF : HasDerivAt F G 0 := by
    have h := hD.comp_hasDerivAt (0:ℝ) ((hasDerivAt_id (0:ℝ)).prodMk (hasDerivAt_const (0:ℝ) (e z)))
    convert! h using 1
    simp [G]
  have hF0 : F 0 = e z := by simp [F, prescribedWeightReturnExtended]
  have hIAz : DifferentiableAt ℝ (⇑e.symm) (F 0) := hF0 ▸ hsA.differentiableAt
  have hS := hIAz.hasFDerivAt.comp_hasDerivAt (0:ℝ) hF
  have htgt' : ∀ᶠ t in 𝓝 (0:ℝ), F t ∈ e.target :=
    hF.continuousAt.tendsto.eventually (e.open_target.mem_nhds (hF0 ▸ e.map_source hz))
  have hcomp : (fun t ↦ e (e.symm (F t))) =ᶠ[𝓝 (0:ℝ)] F :=
    htgt'.mono (fun t ht ↦ e.right_inv ht)
  have hpoint : e.symm (F 0) = z := by rw [hF0,e.left_inv hz]
  have hDe : HasFDerivAt (⇑e) (fderiv ℝ (⇑e) z) (e.symm (F 0)) :=
    hpoint ▸ hzA.differentiableAt.hasFDerivAt
  have hchain := (hDe.comp_hasDerivAt (0:ℝ) hS).congr_of_eventuallyEq hcomp.symm
  have hder : recenteredField q hq z = fderiv ℝ (⇑e.symm) (F 0) G := by
    simpa [recenteredField,recenteredReturn,e,F,G,← he, Function.comp_def] using hS.deriv
  constructor
  · rw [hder]
    simpa only [recenteredReturn, ← he, e, F, G, Function.comp_def] using hS
  · rw [← he,hder]
    exact hF.unique hchain

theorem fieldIdentity {q : ℝ} (hq : q ∈ restartFourQInterval) :
    ∀ᶠ z in 𝓝 (restartFourLeadingEquilibrium d₄ q),
      prescribedLeadingWeightField d₄ (q, prescribedScalarToWeightChartAtZero d₄ q z) =
        fderiv ℝ (prescribedScalarToWeightChartAtZero d₄ q) z (recenteredField q hq z) :=
  (recenteredJet hq).mono (fun _ h ↦ h.2)

end KrylovAnalysis.QuarticBranch
