module

public import RestartedCG.PrescribedPeriodicSourceFromJetStatement
public import RestartedCG.PrescribedLiteralOperatorBundle
public import RestartedCG.PrescribedHopfNewtonForField
public import RestartedCG.PrescribedAngularOrbit
public import RestartedCG.QuarticExamplePeriodWindow
public import RestartedCG.SupplementDyadic

@[expose] public section


open ProofProject MeasureTheory Set Metric Filter
open scoped ContDiff

namespace ForsytheCG

private theorem dyadicMul (i j : ℤ) :
    supplementDyadic i*supplementDyadic j = supplementDyadic (i+j) :=
  (zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0) i j).symm

private theorem contractiveEvaluation
    (X Z : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (evaluation : X →L[ℝ] C(PrescribedPeriodCircle, Z)) (h : ‖evaluation‖ ≤ 1)
    (x : X) (θ : PrescribedPeriodCircle) : ‖evaluation x θ‖ ≤ ‖x‖ :=
  ((evaluation x).norm_coe_le_norm θ).trans
    (by simpa only [one_mul] using evaluation.le_of_opNorm_le h x)

set_option maxHeartbeats 3200000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem prescribedPeriodicSourceFromJetWithProfiles : PrescribedPeriodicSourceFromJetWithProfiles := by
  unfold PrescribedPeriodicSourceFromJetWithProfiles PrescribedPeriodicSourceFromJetInput
  intro Z E C F c a G z z₁ z₂ J J' X q₀ omega r w D ε field
    hConj ha hA hJConj hJ hJ' hDer hJ₁ hSize hJSize hBranch hField
  let Y := PrescribedStateL2 Z
  let U := (X × ℝ × ℝ) × ℝ
  let S := closedBall (0 : U) r
  let normalizedSpace : NormedSpace ℝ ↥X := Submodule.normedSpace X
  let completeNormalizedSpace : CompleteSpace ↥X := (periodicFirstModeComplete E C.conj a).2
  obtain ⟨profiles,E₀,E₁,E',ψ,ψ',D₀,hE₀,hE',hProfile,hMode,hModeNorm,hψRep,hψ'Rep,
      hERep,hE'Rep,hψ,hψ',hE,hE'Coeff,hInv,hLin,hZero⟩ :=
    prescribedLiteralOperatorBundle 7 C F c a G z J J' hConj ha hJConj hJ hJ' hDer hJ₁ hSize hJSize
  let H := prescribedHopfOperator G z q₀ omega profiles
  let W (x : U) (θ : PrescribedPeriodCircle) := profiles.mode θ+profiles.perturbation x.1.1 θ
  have hPos (j : ℤ) : 0 < supplementDyadic j := zpow_pos (by norm_num) _
  have hR : prescribedHopfRadius < r := supplementHopfContractionScalars.2.2.1
  have hε : 0 < ε := hPos _
  have hεr : ε ≤ r := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hr1 : r ≤ 1 := by
    calc
      r ≤ supplementDyadic 0 := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      _ = 1 := by norm_num [supplementDyadic]
  have hNorm (x : U) (hx : x ∈ S) : ‖x‖ ≤ r := by
    exact (mem_closedBall_zero_iff : x ∈ closedBall (0 : U) r ↔ ‖x‖ ≤ r).mp hx
  have hMu (x : U) (hx : x ∈ S) : |x.1.2.1| ≤ r :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_left _ _).trans (hNorm x hx)))
  have hW (x : U) (hx : x ∈ S) (θ : PrescribedPeriodCircle) : ‖W x θ‖ ≤ w := by
    have hh : ‖x.1.1‖ ≤ 1 :=
      (le_max_left _ _).trans ((le_max_left _ _).trans ((hNorm x hx).trans hr1))
    have hSmall : ‖profiles.perturbation x.1.1 θ‖ ≤ 1 := by
      rw [← hProfile x.1.1 θ]
      exact (@contractiveEvaluation (↥X) Z inferInstance normalizedSpace inferInstance
        inferInstance E₀ hE₀ x.1.1 θ).trans hh
    calc
      _ ≤ ‖profiles.mode θ‖+‖profiles.perturbation x.1.1 θ‖ := norm_add_le _ _
      _ ≤ 2*supplementDyadic 30000+1 :=
        add_le_add ((hModeNorm θ).trans (mul_le_mul_of_nonneg_left hSize (by norm_num))) hSmall
      _ ≤ _ := by
        have hp : 1 ≤ supplementDyadic 30000 := by
          change (1 : ℝ) ≤ (2 : ℝ) ^ (30000 : ℤ)
          rw [← zpow_zero (2 : ℝ)]
          exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
        have hq : w = 4*supplementDyadic 30000 := by
          change supplementDyadic 30002 = _
          rw [show (4 : ℝ) = supplementDyadic 2 by norm_num [supplementDyadic]]
          exact (dyadicMul 2 30000).symm
        rw [hq]
        linarith only [hp]
  have hRay (x : U) (hx : x ∈ S) (θ : PrescribedPeriodCircle) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖(s*x.2) • W x θ‖ ≤ r*w := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg hs.1]
    have he : |x.2| ≤ r := (le_max_right _ _).trans (hNorm x hx)
    exact mul_le_mul ((mul_le_mul_of_nonneg_right hs.2 (abs_nonneg _)).trans (by rwa [one_mul]))
      (hW x hx θ) (norm_nonneg _) (hPos _).le
  obtain ⟨hMem,u,hu,hUnique⟩ := @prescribedHopfNewtonForField (↥X) Z inferInstance
    normalizedSpace completeNormalizedSpace inferInstance inferInstance inferInstance
    G z z₁ z₂ q₀ omega profiles
    E₀ E' ψ' D₀ hE₀ hE' (fun θ h ↦ hProfile h θ) hMode hψ'Rep hE'Rep hW
    (fun x hx ↦ (hBranch x.1.2.1 (hMu x hx)).2)
    (fun x hx θ s hs ↦ hField x.1.2.1 (hMu x hx) _ (hRay x hx θ s hs)) hInv hLin hZero
  have huS (v : X × ℝ × ℝ) (hv : ‖v‖ ≤ prescribedHopfRadius) : (v,ε) ∈ S := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff,Real.norm_eq_abs,abs_of_pos hε]
    exact ⟨hv.trans hR.le,hεr⟩
  have hUnique' (v : X × ℝ × ℝ) (hv : ‖v‖ ≤ prescribedHopfRadius) (hV : H v ε = 0) : v = u := by
    have hM := hMem (v,ε) (huS v hv)
    have hL : hM.toLp _ = (0 : Y) := by
      simpa only [H,prescribedHopfOperator,dif_pos hM] using hV
    have hL' := hM.coeFn_toLp
    rw [hL] at hL'
    exact hUnique v ⟨hv, hV, hL'.symm.trans
      (Lp.coeFn_zero Z 2 (volume : Measure PrescribedPeriodCircle))⟩
  let q := q₀+u.2.1
  let Ω := omega+u.2.2
  let T := 2*Real.pi/Ω
  have hμ : |u.2.1| ≤ prescribedHopfRadius := (le_max_left _ _).trans ((le_max_right _ _).trans hu.1)
  have hν : |u.2.2| ≤ prescribedHopfRadius := (le_max_right _ _).trans ((le_max_right _ _).trans hu.1)
  obtain ⟨hq,hΩ,hT₁,hT₂⟩ := prescribedPeriodWindow c.d c.certificate u.2.1 u.2.2 hμ hν
  let Wlp := ψ+E₁ u.1
  let Vlp := ψ'+E' u.1
  let V := fun θ ↦ profiles.modeDerivative θ+profiles.perturbationDerivative u.1 θ
  have hWrep : (Wlp : PrescribedPeriodCircle → Z) =ᵐ[volume] W (u,ε) := by
    filter_upwards [Lp.coeFn_add ψ (E₁ u.1),hψRep,hERep u.1] with θ ht hp hh
    simp only [Wlp,W,ht,Pi.add_apply,hp,hh]
  have hVrep : (Vlp : PrescribedPeriodCircle → Z) =ᵐ[volume] V := by
    filter_upwards [Lp.coeFn_add ψ' (E' u.1),hψ'Rep,hE'Rep u.1] with θ ht hp hh
    simp only [Vlp,V,ht,Pi.add_apply,hp,hh]
  obtain ⟨_,hAdd,_,_⟩ := prescribedVectorFourierAction 7 C F
  have hCoeffs (k : ℤ) : F.coefficient Vlp k = ((k : ℂ)*Complex.I) • F.coefficient Wlp k := by
    simp only [Wlp,Vlp,hAdd,hψ,hψ',hE,hE'Coeff,prescribedModeDerivative,smul_add]
  have hFirst : (F.coefficient Wlp 1).ofLp 0 = 1 := by
    have hv : c.v.ofLp 0 = 1 := by rw [← hA,← ha,c.a_v]
    have hh := u.1.property
    change a (u.1.val.val 1) = 0 at hh
    have hGauge : (periodicDecodedCoefficient periodicH1Weight (u.1.val.val) 1).ofLp 0 = 0 := by
      rw [← hA,periodicDecodedCoefficient,map_smul,hh,smul_zero]
    simp only [Wlp,hAdd,hψ,hE,prescribedModeCoefficients,if_true,
      PiLp.add_apply,hv,hGauge,add_zero]
  have hField₁ (θ : PrescribedPeriodCircle) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ 1 (prescribedTranslatedField G z q₀ u.2.1) ((s*ε) • W (u,ε) θ) := by
    let x := fun v : Z ↦ (q,z q+v)
    have hx : ContDiff ℝ 1 x := contDiff_const.prodMk (contDiff_const.add contDiff_id)
    have h := (hField u.2.1 (hμ.trans hR.le) _ (hRay (u,ε) (huS u hu.1) θ s hs)).1.of_le
      (show (1 : ℕ∞ω) ≤ 3 by norm_num)
    let y := (s * ε) • W (u, ε) θ
    change ContDiffAt ℝ 1 (field ∘ x) y
    have hAt : ContDiffAt ℝ 1 field (x y) := h
    exact hAt.comp (f := x) y hx.contDiffAt
  have hWC : Continuous (W (u,ε)) := by
    have hPerturb : profiles.perturbation u.1 = ⇑(E₀ u.1) :=
      funext fun θ ↦ (hProfile u.1 θ).symm
    change Continuous (profiles.mode + profiles.perturbation u.1)
    rw [hPerturb]
    exact hMode.add (E₀ u.1).continuous
  have hGamma := @prescribedAngularOrbit (↥X) inferInstance normalizedSpace
    C F G z q₀ omega profiles u ε Wlp Vlp hΩ hε.ne' hWC
    hField₁ (hBranch u.2.1 (hμ.trans hR.le)).1 hu.2.2 hWrep hVrep hCoeffs hFirst
  refine ⟨profiles,u,?_,?_⟩
  · unfold PrescribedPeriodicSourceOrbit
    refine ⟨hu.1,hu.2.1,hUnique',hq,hΩ,hT₁,hT₂,?_,hGamma⟩
    intro θ
    change ‖z q+ε • W (u,ε) θ-z q‖ ≤ supplementDyadic (-499969998)
    rw [add_comm (z q),add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left (hW (u,ε) (huS u hu.1) θ) hε.le).trans_eq
      (dyadicMul (-500000000) 30002)
  · exact ⟨E₀,E₁,E',ψ,ψ',hE₀,hE',hProfile,hMode,hModeNorm,hψRep,hψ'Rep,
      hERep,hE'Rep,hψ,hψ',hE,hE'Coeff⟩

set_option synthInstance.maxHeartbeats 150000 in
theorem prescribedPeriodicSourceFromJet : PrescribedPeriodicSourceFromJet := by
  unfold PrescribedPeriodicSourceFromJet PrescribedPeriodicSourceFromJetInput
  intro Z E C F c a G z z₁ z₂ J J' X q₀ omega r w D ε field
    hConj ha hA hJConj hJ hJ' hDer hJ₁ hSize hJSize hBranch hField
  obtain ⟨profiles,u,hOrbit,_⟩ := prescribedPeriodicSourceFromJetWithProfiles
    C F c a G z z₁ z₂ J J' hConj ha hA hJConj hJ hJ' hDer hJ₁ hSize hJSize hBranch hField
  exact ⟨profiles,u,hOrbit⟩

end ForsytheCG

#print axioms ForsytheCG.prescribedPeriodicSourceFromJetWithProfiles
#print axioms ForsytheCG.prescribedPeriodicSourceFromJet
