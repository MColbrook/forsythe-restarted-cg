module
public import Krylov.FourierDerivativeBoundsField

@[expose] public section
noncomputable section
open ForsytheCG MeasureTheory Filter Set Metric
open scoped Topology ContDiff

namespace KrylovAnalysis.FourierDerivativeBounds
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def statePartial (H : E × ℝ → Y) (x : E × ℝ) : E →L[ℝ] Y :=
  fderiv ℝ (fun u ↦ H (u,x.2)) x.1

/-- The two strict bounds of (S.6.5) on the product of the prescribed
closed balls, for the ordinary derivatives on the ambient spaces. -/
def FourierDerivativeEstimates (H : E × ℝ → Y) : Prop :=
  (∀ ε : ℝ, |ε| ≤ prescribedAmplitude →
    ‖deriv (fun t : ℝ ↦ H (0,t)) ε‖ < supplementDyadic 70000000) ∧
  ∀ u : E, ‖u‖ ≤ supplementDyadic (-350000000) → ∀ ε : ℝ, |ε| ≤ prescribedAmplitude →
    ‖fderiv ℝ (fun v ↦ statePartial H (v,ε)) u‖ +
      ‖deriv (fun t : ℝ ↦ statePartial H (u,t)) ε‖ < supplementDyadic 70000000

private theorem partialRestrictions (H : E × ℝ → Y) {x : E × ℝ}
    (hH : ContDiffAt ℝ 2 H x) {K : ℝ} (hk :
      ‖fderiv ℝ (fderiv ℝ H) x‖ ≤ K) :
    ‖fderiv ℝ (fun v ↦ statePartial H (v,x.2)) x.1‖ ≤ K ∧
      ‖deriv (fun t : ℝ ↦ statePartial H (x.1,t)) x.2‖ ≤ K := by
  let i := ContinuousLinearMap.inl ℝ E ℝ
  let P := (ContinuousLinearMap.compL ℝ E (E × ℝ) Y).flip i
  have hi : ‖i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro u
    simp [i,Prod.norm_def]
  have hP : ‖P‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro L
    change ‖L.comp i‖ ≤ 1 * ‖L‖
    simpa only [one_mul,mul_one] using
      (L.opNorm_comp_le i).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))
  have he : (fun y ↦ P (fderiv ℝ H y)) =ᶠ[𝓝 x] statePartial H := by
    filter_upwards [hH.eventually (by norm_num)] with y hy
    exact (((hy.differentiableAt (by norm_num)).hasFDerivAt.comp _ (hasFDerivAt_prodMk_left ..)).fderiv).symm
  let B := P.comp (fderiv ℝ (fderiv ℝ H) x)
  have hB : HasFDerivAt (statePartial H) B x :=
    ((P.hasFDerivAt.comp _ ((hH.fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)).hasFDerivAt).congr_of_eventuallyEq he.symm)
  have hBK : ‖B‖ ≤ K := by
    exact ((P.opNorm_comp_le _).trans (mul_le_mul_of_nonneg_right hP (norm_nonneg _))).trans (by simpa using hk)
  have hui : HasFDerivAt (fun v : E ↦ (v,x.2)) i x.1 := hasFDerivAt_prodMk_left ..
  have hu := (hB.comp (f := fun v : E ↦ (v,x.2)) x.1 hui).fderiv
  have ht := (hB.comp_hasDerivAt x.2 ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))).deriv
  constructor
  · rw [show fderiv ℝ (fun v ↦ statePartial H (v,x.2)) x.1 = B.comp i from hu]
    exact (B.opNorm_comp_le i).trans ((by simpa using mul_le_mul_of_nonneg_left hi (norm_nonneg B) : ‖B‖*‖i‖ ≤ ‖B‖).trans hBK)
  · rw [show deriv (fun t ↦ statePartial H (x.1,t)) x.2 = B (0,1) from ht]
    exact (B.le_opNorm _).trans (by simpa [Prod.norm_def] using hBK)

private theorem analyticBounds (H : E × ℝ → Y)
    (h0 : H (0,0) = 0)
    (hH : ∀ x ∈ closedBall (0 : E × ℝ) (supplementDyadic (-350000000)), ContDiffAt ℝ 2 H x)
    (DH : (E × ℝ) → (E × ℝ) →L[ℝ] Y)
    (hD : ∀ x ∈ closedBall (0 : E × ℝ) (supplementDyadic (-350000000)),
      HasFDerivWithinAt H (DH x) (closedBall 0 (supplementDyadic (-350000000))) x)
    (hlip : ∀ x ∈ closedBall (0 : E × ℝ) (supplementDyadic (-350000000)),
      ∀ y ∈ closedBall (0 : E × ℝ) (supplementDyadic (-350000000)),
        ‖DH y-DH x‖ ≤ supplementDyadic 67030017*‖y-x‖)
    (hcen : ∀ t : ℝ, |t| ≤ supplementDyadic (-350000000) →
      ‖H (0,t)‖ ≤ supplementDyadic 30000000*|t|) : FourierDerivativeEstimates H := by
  let r := supplementDyadic (-350000000)
  let K := supplementDyadic 67030017
  let S := closedBall (0 : E × ℝ) r
  let U := ball (0 : E × ℝ) r
  let B := fderiv ℝ (fderiv ℝ H)
  have hr : 0 < r := zpow_pos (by norm_num) _
  have hK : 0 < K := zpow_pos (by norm_num) _
  have heSmall : prescribedAmplitude < r := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  have hr1 : r ≤ 1 := by
    change (2:ℝ)^(-350000000:ℤ) ≤ 1
    rw [← zpow_zero (2:ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hsum : K + K < supplementDyadic 70000000 := by
    have he : K + K = supplementDyadic (1+67030017) := by
      change _ = (2:ℝ)^(1+67030017:ℤ)
      rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,two_mul]
      rfl
    rw [he]
    exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
  have hDint (x : E × ℝ) (hx : x ∈ U) : fderiv ℝ H x = DH x :=
    ((hD x (ball_subset_closedBall hx)).hasFDerivAt
      (Filter.mem_of_superset (isOpen_ball.mem_nhds hx) ball_subset_closedBall)).fderiv
  have hBi (x : E × ℝ) (hx : x ∈ U) : ‖B x‖ ≤ K := by
    apply norm_fderiv_le_of_lip' ℝ hK.le
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    rw [hDint y hy, hDint x hx]
    exact hlip x (ball_subset_closedBall hx) y (ball_subset_closedBall hy)
  have hcl : closure U = S := closure_ball _ hr.ne'
  have hB (x : E × ℝ) (hx : x ∈ S) : ‖B x‖ ≤ K := by
    have hc : ContinuousOn (fun y ↦ ‖B y‖) (closure U) := by
      rw [hcl]
      intro y hy
      exact (((hH y hy).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
        (by norm_num)).continuousAt.norm.continuousWithinAt
    exact le_on_closure hBi hc continuousOn_const (hcl ▸ hx)
  constructor
  · intro ε hε
    have hεr := hε.trans_lt heSmall
    have hm (t : ℝ) (ht : |t| < r) : ((0,t) : E × ℝ) ∈ U := by
      simpa [U,mem_ball,Prod.norm_def,Real.norm_eq_abs] using ht
    have hz : ((0,0) : E × ℝ) ∈ U := hm 0 (by simpa using hr)
    have hx := hm ε hεr
    have hder (t : ℝ) (ht : ((0,t) : E × ℝ) ∈ U) :
        deriv (fun a : ℝ ↦ H (0,a)) t = DH (0,t) (0,1) := by
      rw [← hDint _ ht]
      exact (((hH _ (ball_subset_closedBall ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt
        t ((hasDerivAt_const t (0:E)).prodMk (hasDerivAt_id t))).deriv
    have hroot : ‖deriv (fun t : ℝ ↦ H (0,t)) 0‖ ≤ supplementDyadic 30000000 := by
      apply norm_deriv_le_of_lip' (C := supplementDyadic 30000000) (zpow_pos (by norm_num) _).le
      filter_upwards [ball_mem_nhds (0:ℝ) hr] with t ht
      have htr : |t| < r := by simpa [mem_ball,Real.dist_eq] using ht
      simpa only [h0,sub_zero,Real.norm_eq_abs] using hcen t htr.le
    rw [hder _ hz] at hroot
    rw [hder _ hx]
    have ht := hlip (0,0) (ball_subset_closedBall hz) (0,ε) (ball_subset_closedBall hx)
    have hdif : ‖DH (0,ε) (0,1)-DH (0,0) (0,1)‖ ≤ K*|ε| := by
      rw [← sub_apply]
      exact ((DH (0,ε)-DH (0,0)).le_opNorm _).trans (by simpa [Prod.norm_def,Real.norm_eq_abs] using ht)
    have hsmall : |ε| ≤ 1 := hεr.le.trans hr1
    have hA : supplementDyadic 30000000 ≤ K := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact (norm_le_norm_sub_add _ _).trans_lt <|
      (add_le_add (hdif.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hsmall hK.le))
        (hroot.trans hA)).trans_lt hsum
  · intro u hu ε hε
    have hx : (u,ε) ∈ S := by
      simpa only [S,mem_closedBall_zero_iff,Prod.norm_def,Real.norm_eq_abs,max_le_iff] using
        And.intro hu (hε.trans heSmall.le)
    have h := partialRestrictions H (hH (u,ε) hx) (hB (u,ε) hx)
    exact (add_le_add h.1 h.2).trans_lt hsum

def EstimatesForField : Prop :=
  ∀ (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z],
  ∀ (G : ℝ → Z → Z) (z z₁ z₂ : ℝ → Z) (q₀ omega : ℝ)
    (profiles : PrescribedHopfProfiles X Z),
    let E := X × ℝ × ℝ
    let U := E × ℝ
    let Y := PrescribedStateL2 Z
    let S := closedBall (0 : U) (supplementDyadic (-350000000))
    let H := prescribedHopfOperator G z q₀ omega profiles
    let field := fun p : ℝ × Z ↦ G p.1 p.2
    let q := fun x : U ↦ q₀+x.1.2.1
    let W := fun (x : U) θ ↦ profiles.mode θ + profiles.perturbation x.1.1 θ
    let φ := fun (x : U) θ (s : ℝ) ↦ (q x, z (q x) + (s*x.2) • W x θ)
    let D := supplementDyadic 3000010
    ∀ (E₀ : X →L[ℝ] C(PrescribedPeriodCircle,Z))
      (E' : X →L[ℝ] Y) (ψ' : Y),
      ‖E₀‖ ≤ 1 → ‖E'‖ ≤ 1 →
      (∀ θ h, E₀ h θ = profiles.perturbation h θ) → Continuous profiles.mode →
      (ψ' : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.modeDerivative →
      (∀ h : X, (E' h : PrescribedPeriodCircle → Z) =ᵐ[volume] profiles.perturbationDerivative h) →
      (∀ x ∈ S, ∀ θ, ‖W x θ‖ ≤ supplementDyadic 30002) →
      (∀ x ∈ S, HasDerivAt z (z₁ (q x)) (q x) ∧ ‖z₁ (q x)‖ ≤ supplementDyadic 21200000 ∧
        HasDerivAt z₁ (z₂ (q x)) (q x) ∧ ‖z₂ (q x)‖ ≤ supplementDyadic 64000000) →
      (∀ x ∈ S, ∀ θ s, s ∈ Icc (0 : ℝ) 1 →
        ContDiffAt ℝ 3 field (φ x θ s) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ 3 → ‖iteratedFDeriv ℝ k field (φ x θ s)‖ ≤ D) →
      H 0 0 = 0 →
      (∀ x ∈ S, ContDiffAt ℝ 2 (fun y : U ↦ H y.1 y.2) x) →
      FourierDerivativeEstimates (fun y : U ↦ H y.1 y.2)

theorem forField : EstimatesForField := by
  intro X Z _ _ _ _ _ _ G z z₁ z₂ q₀ omega profiles E U Y S H field q W φ D E₀ E' ψ'
    hE₀ hE' hProfile hMode hψ' hE'rep hW hEq hField hZero hC2
  obtain ⟨DH,hD,hL,hC⟩ := tightFieldBounds X Z G z z₁ z₂ q₀ omega profiles E₀ E' ψ'
    hE₀ hE' hProfile hMode hψ' hE'rep hW hEq hField hZero
  exact analyticBounds (fun y : U ↦ H y.1 y.2) hZero hC2 DH hD hL hC

end KrylovAnalysis.FourierDerivativeBounds
#print axioms KrylovAnalysis.FourierDerivativeBounds.forField
