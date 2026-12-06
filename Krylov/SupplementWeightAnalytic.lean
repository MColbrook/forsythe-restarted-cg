module
public import Krylov.SupplementTaylorGerm
public import Krylov.SupplementWeightAnalyticContract
public import RestartedCG.QuarticExampleExactWeightedExpansion
public import RestartedCG.QuarticExampleExactWeightTimeDerivativeStatement
public import RestartedCG.QuarticExampleAnalyticWeightReturn
public import RestartedCG.PrescribedAnalyticWeightField

/-! The analytic remainders of the physical return in the signed weight box.
The scaled-box estimates are those in RestartedCG.QuarticExampleNormalizedTimeJet. -/
@[expose] public section
noncomputable section

open Filter Set
open scoped Topology BigOperators

namespace ForsytheKrylov.SupplementWeightAnalytic
open ForsytheCG ProofProject
open ForsytheKrylov.SupplementTaylorGerm

private theorem timeScalePos : 0 < prescribedTimeMagnitude := zpow_pos (by norm_num) _

private def raw (d : RestartFourAlgebraicData) :=
  prescribedConjugatedReturn d ∘ prescribedNormalizedTimeArgument

private def row (i : Fin 7) : PrescribedRawResult →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ ℝ (Fin 7 → ℝ))

private def scalar (d : RestartFourAlgebraicData) (i : Fin 7) :=
  (row i) ∘ raw d

private theorem argument_analytic (p : PrescribedWeightTimePoint) :
    AnalyticAt ℝ prescribedNormalizedTimeArgument p := by
  apply AnalyticAt.prod
  · exact analyticAt_fst.comp analyticAt_snd
  · apply analyticAt_pi_iff.mpr
    intro i
    have hz (j : Fin 7) : AnalyticAt ℝ (fun a : PrescribedWeightTimePoint => a.2.2 j) p :=
      ((ContinuousLinearMap.proj j : (Fin 7 → ℝ) →L[ℝ] ℝ).analyticAt _).comp
        (f:=fun a : PrescribedWeightTimePoint => a.2.2) (analyticAt_snd.comp analyticAt_snd)
    have ht : AnalyticAt ℝ (fun a : PrescribedWeightTimePoint => a.1 / prescribedTimeMagnitude) p :=
      analyticAt_fst.div analyticAt_const timeScalePos.ne'
    fin_cases i
    · exact hz 0
    · exact ht.mul (hz 1)
    · exact ht.mul (hz 2)
    · exact ht.mul (hz 3)
    · exact ht.mul (hz 4)
    · exact (ht.pow 2).mul (hz 5)
    · exact (ht.pow 2).mul (hz 6)

private theorem raw_analytic
    (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ)
    (hd : IsRestartFourAlgebraicHopfCertificate (restartFourDataOf α c v qStar omega))
    (q : ℝ) (hq : q ∈ restartFourQInterval) (t : ℝ) (z : Fin 7 → ℝ)
    (ha : |z 0 - α q| ≤ supplementDyadic (-24)) (hz : ‖z‖ ≤ prescribedTimeMagnitude)
    (ht : |t| ≤ supplementDyadic (-2000000)) :
    AnalyticAt ℝ (raw (restartFourDataOf α c v qStar omega)) (prescribedTimeMagnitude*t,q,z) := by
  let d := restartFourDataOf α c v qStar omega
  let y := prescribedWeightScale t z
  have hζ : ‖(![z 1, z 2, z 3, z 4] : Fin 4 → ℝ)‖ ≤ prescribedTimeMagnitude := by
    apply (pi_norm_le_iff_of_nonneg timeScalePos.le).mpr
    intro i
    fin_cases i
    · exact (norm_le_pi_norm z 1).trans hz
    · exact (norm_le_pi_norm z 2).trans hz
    · exact (norm_le_pi_norm z 3).trans hz
    · exact (norm_le_pi_norm z 4).trans hz
  have hsmall : |t| * prescribedTimeMagnitude ≤ supplementDyadic (-1499998) := by
    apply (mul_le_mul_of_nonneg_right ht timeScalePos.le).trans
    change (2 : ℝ) ^ (-2000000 : ℤ) * (2 : ℝ) ^ (500002 : ℤ) ≤ (2 : ℝ) ^ (-1499998 : ℤ)
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact le_rfl
  have ht1 : |t| ≤ 1 := ht.trans (by
    change (2 : ℝ) ^ (-2000000 : ℤ) ≤ (1 : ℝ)
    rw [← zpow_zero (2 : ℝ)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have hscaledCore : ‖(![y 1, y 2, y 3, y 4] : Fin 4 → ℝ)‖ ≤ supplementDyadic (-1499998) := by
    have he : ![y 1, y 2, y 3, y 4] = t • (![z 1, z 2, z 3, z 4] : Fin 4 → ℝ) := by
      funext i
      fin_cases i <;> rfl
    rw [he, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hζ (abs_nonneg _)).trans hsmall
  have hscaledExt (i : Fin 7) : |t ^ 2 * z i| ≤ supplementDyadic (-1499998) := by
    rw [abs_mul, abs_pow]
    have hpower : |t| ^ 2 ≤ |t| := by
      rw [pow_two]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht1 (abs_nonneg _)
    have hZi : |z i| ≤ prescribedTimeMagnitude := by
      simpa only [Real.norm_eq_abs] using (norm_le_pi_norm z i).trans hz
    exact (mul_le_mul hpower hZi (abs_nonneg _) (abs_nonneg _)).trans hsmall
  have hδ : ‖(![y 1, y 2, y 3, y 4] : Fin 4 → ℝ)‖ + |y 5| + |y 6| ≤ supplementDyadic (-1000000) := by
    apply (add_le_add (add_le_add hscaledCore (hscaledExt 5)) (hscaledExt 6)).trans
    let v := supplementDyadic (-1499998)
    have hv : 0 < v := zpow_pos (by norm_num) _
    have hsum : v + v + v ≤ supplementDyadic 2 * v := by
      rw [show supplementDyadic 2 = (4 : ℝ) by norm_num [supplementDyadic]]
      linarith only [hv]
    apply hsum.trans
    dsimp only [v, supplementDyadic]
    rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hy0 : y 0 = z 0 := rfl
  have hMay : |y 0 - α q| ≤ supplementDyadic (-24) := by simpa only [hy0] using ha

  have harg : prescribedNormalizedTimeArgument (prescribedTimeMagnitude*t,q,z) = (q,y) := by
    change (q,prescribedWeightScale (prescribedTimeMagnitude*t/prescribedTimeMagnitude) z) = _
    rw [mul_comm prescribedTimeMagnitude,mul_div_cancel_right₀ _ timeScalePos.ne']
  exact (prescribedAnalyticWeightReturn α c v qStar omega hd q hq y hMay hδ).1.comp_of_eq
    (argument_analytic _) harg

private def tcoeff (d : RestartFourAlgebraicData) (k : ℕ) (i : Fin 7) (x : PrescribedTimeState) : ℝ :=
  prescribedTimeMagnitude^k * coeff (scalar d i) k x

private def trem (d : RestartFourAlgebraicData) (k : ℕ) (i : Fin 7) (p : PrescribedTimeState × ℝ) : ℝ :=
  prescribedTimeMagnitude^k * tail (scalar d i) k (p.1,prescribedTimeMagnitude*p.2)

private theorem tcoeff_eq (d : RestartFourAlgebraicData) (k : ℕ) (i : Fin 7) (x : PrescribedTimeState)
    (hf : AnalyticAt ℝ (raw d) (0,x)) :
    tcoeff d k i x = (prescribedTimeTaylorCoefficient d k x).2 i := by
  have hr := (row i).iteratedFDeriv_comp_left (hf.contDiffAt (n:=k)) (i:=k) le_rfl
  unfold tcoeff coeff scalar
  rw [hr]
  rfl

private theorem trem_eq
    (α : ℝ → ℝ) (c : ℝ → Fin 2 → ℝ) (v : ℝ → ℝ → Fin 2 → Fin 3 → ℝ) (qStar omega : ℝ)
    (hd : IsRestartFourAlgebraicHopfCertificate (restartFourDataOf α c v qStar omega))
    (q : ℝ) (hq : q ∈ restartFourQInterval) (t : ℝ) (z : Fin 7 → ℝ)
    (ha : |z 0 - α q| ≤ supplementDyadic (-24)) (hz : ‖z‖ ≤ prescribedTimeMagnitude)
    (ht : |t| ≤ supplementDyadic (-2000000)) (n : ℕ) (hn : n ≤ 3) (i : Fin 7) :
    let d := restartFourDataOf α c v qStar omega
    trem d (n+1) i ((q,z),t) = (prescribedTimeTaylorRemainder d n t (q,z)).2 i := by
  let d := restartFourDataOf α c v qStar omega
  let M := prescribedTimeMagnitude
  have hM : M ≠ 0 := timeScalePos.ne'
  change trem d (n+1) i ((q,z),t) = (prescribedTimeTaylorRemainder d n t (q,z)).2 i
  have h0 : AnalyticAt ℝ (raw d) (0,q,z) := by
    simpa using raw_analytic α c v qStar omega hd q hq 0 z ha hz
      (by rw [abs_zero]; exact (zpow_pos (by norm_num) _).le)
  by_cases htz : t = 0
  · subst t
    rw [← prescribedTimeCoefficient_eq_zeroTimeRemainder]
    simpa [trem,tail,tcoeff] using tcoeff_eq d (n+1) i (q,z) h0
  · have he := (prescribedTimeTaylorRemainderBound α c v qStar omega hd q hq t z ha hz ht n hn).1
    have hr := congrArg (row i) he
    simp only [map_add,map_sum,map_smul,smul_eq_mul] at hr
    change row i (prescribedConjugatedReturn d (q,prescribedWeightScale t z)) =
      (∑ k ∈ Finset.range (n+1), t^k * row i (prescribedTimeTaylorCoefficient d k (q,z))) +
      t^(n+1) * row i (prescribedTimeTaylorRemainder d n t (q,z)) at hr
    have hsum (k : ℕ) : (M*t)^k * coeff (scalar d i) k (q,z) =
        t^k * row i (prescribedTimeTaylorCoefficient d k (q,z)) := by
      change _ = t^k * (prescribedTimeTaylorCoefficient d k (q,z)).2 i
      rw [← tcoeff_eq d k i _ h0]
      unfold tcoeff
      rw [mul_pow]
      ring
    have hsource : scalar d i (M*t,q,z) =
        row i (prescribedConjugatedReturn d (q,prescribedWeightScale t z)) := by
      simp only [scalar,raw,Function.comp_apply,prescribedNormalizedTimeArgument]
      rw [mul_comm M, mul_div_cancel_right₀ _ hM]
    change M^(n+1) * tail (scalar d i) (n+1) ((q,z),M*t) = _
    rw [tail,ite_eq_right (mul_ne_zero hM htz)]
    simp only [numerator,hsum,hsource]
    rw [hr,add_sub_cancel_left]
    rw [mul_pow]
    change M^(n+1) * (t^(n+1) * (prescribedTimeTaylorRemainder d n t (q,z)).2 i /
      (M^(n+1) * t^(n+1))) = (prescribedTimeTaylorRemainder d n t (q,z)).2 i
    field_simp [hM,htz]

/-- An analytic representative of the signed integral remainder in (S.4.7). -/
private def remainder (d : RestartFourAlgebraicData) (p : PrescribedTimeState × ℝ) (i : Fin 7) : ℝ :=
  if i.val = 0 then trem d 2 i p
  else if i.val ≤ 4 then tcoeff d 2 i p.1 + (1+p.2)*trem d 3 i p
  else p.1.2 i + (2+p.2)*tcoeff d 3 i p.1 + (1+p.2)^2*trem d 4 i p

private theorem remainder_analytic (d : RestartFourAlgebraicData) (x : PrescribedTimeState) (t : ℝ)
    (h0 : AnalyticAt ℝ (raw d) (0,x))
    (ht : AnalyticAt ℝ (raw d) (prescribedTimeMagnitude*t,x)) :
    AnalyticAt ℝ (remainder d) (x,t) := by
  have hs₀ (i : Fin 7) : AnalyticAt ℝ (scalar d i) (0,x) := ((row i).analyticAt _).comp h0
  have hs (i : Fin 7) : AnalyticAt ℝ (scalar d i) (prescribedTimeMagnitude*t,x) :=
    ((row i).analyticAt _).comp ht
  have tc (k : ℕ) (i : Fin 7) :
      AnalyticAt ℝ (fun pt : PrescribedTimeState × ℝ => tcoeff d k i pt.1) (x,t) := by
    apply analyticAt_const.mul
    exact AnalyticAt.comp (g:=coeff (scalar d i) k) (f:=Prod.fst) (coeff_analytic (hs₀ i) k) analyticAt_fst
  have tr (k : ℕ) (i : Fin 7) : AnalyticAt ℝ (trem d k i) (x,t) := by
    let f := fun p : PrescribedTimeState × ℝ => (p.1,prescribedTimeMagnitude*p.2)
    have hf : AnalyticAt ℝ f (x,t) := analyticAt_fst.prod (analyticAt_const.mul analyticAt_snd)
    have hg : AnalyticAt ℝ (tail (scalar d i) k) (f (x,t)) := by
      by_cases h : t = 0
      · subst t
        simpa [f] using tail_analytic_zero (hs₀ i) k
      · exact tail_analytic_nonzero (hs₀ i) (hs i) (mul_ne_zero timeScalePos.ne' h) k
    exact analyticAt_const.mul (AnalyticAt.comp (g:=tail (scalar d i) k) (f:=f) hg hf)
  apply analyticAt_pi_iff.mpr
  intro i
  unfold remainder
  split_ifs
  · exact tr 2 i
  · exact (tc 2 i).add ((analyticAt_const.add analyticAt_snd).mul (tr 3 i))
  · have coord : AnalyticAt ℝ (fun p : PrescribedTimeState × ℝ => p.1.2 i) (x,t) :=
      ((ContinuousLinearMap.proj i : (Fin 7 → ℝ) →L[ℝ] ℝ).analyticAt _).comp
        (f:=fun p : PrescribedTimeState × ℝ => p.1.2) (analyticAt_snd.comp analyticAt_fst)
    exact (coord.add ((analyticAt_const.add analyticAt_snd).mul (tc 3 i))).add
      (((analyticAt_const.add analyticAt_snd).pow 2).mul (tr 4 i))

/-- The analytic representative equals the physical Taylor remainder, even at zero scale. -/
theorem signedWeightAnalytic : SupplementWeightAnalyticContract.SignedWeightAnalytic := by
  intro α c v qStar omega d hd
  let Φ := fun p : PrescribedTimeState × ℝ => p.1.2 +
    p.2 • prescribedLeadingWeightField d p.1 + p.2^2 • remainder d p
  refine ⟨remainder d,Φ,?_⟩
  intro q hq t z ha hz ht p
  let x : PrescribedTimeState := (q,z)
  have h0 : AnalyticAt ℝ (raw d) (0,x) := by
    simpa [x] using raw_analytic α c v qStar omega hd q hq 0 z ha hz
      (by rw [abs_zero]; exact (zpow_pos (by norm_num) _).le)
  have hR := remainder_analytic d x t h0 (raw_analytic α c v qStar omega hd q hq t z ha hz ht)
  have hF : AnalyticAt ℝ (fun pt : PrescribedTimeState × ℝ => prescribedLeadingWeightField d pt.1) p :=
    AnalyticAt.comp (f:=Prod.fst) (g:=prescribedLeadingWeightField d)
      (prescribedAnalyticWeightField α c v qStar omega hd q hq z ha) analyticAt_fst
  have hp : AnalyticAt ℝ Φ p :=
    ((analyticAt_snd.comp analyticAt_fst).add (analyticAt_snd.smul hF)).add
      ((analyticAt_snd.pow 2).smul hR)
  have hRe : remainder d p = prescribedWeightedRemainder d t x := by
    have h1 (i) := trem_eq α c v qStar omega hd q hq t z ha hz ht 1 (by decide) i
    have h2 (i) := trem_eq α c v qStar omega hd q hq t z ha hz ht 2 (by decide) i
    have h3 (i) := trem_eq α c v qStar omega hd q hq t z ha hz ht 3 (by decide) i
    change ∀ i, trem d 2 i p = (prescribedTimeTaylorRemainder d 1 t x).2 i at h1
    change ∀ i, trem d 3 i p = (prescribedTimeTaylorRemainder d 2 t x).2 i at h2
    change ∀ i, trem d 4 i p = (prescribedTimeTaylorRemainder d 3 t x).2 i at h3
    funext i
    fin_cases i <;> simp [remainder,prescribedWeightedRemainder,prescribedRemainderHead,
      prescribedRemainderCore,prescribedRemainderExterior,h1,h2,h3, tcoeff_eq d _ _ x h0,
      smul_eq_mul, p, x]
  refine ⟨hR,hp,hRe,?_,rfl⟩
  by_cases h : t = 0
  · subst t
    simp [Φ,p,prescribedWeightReturnExtended]
  · have he := (prescribedExactWeightedExpansion α c v qStar omega hd q hq t z ha hz ht).1 h
    change z + t • prescribedLeadingWeightField d x + t^2 • remainder d p =
      prescribedWeightReturnExtended d q (t,z)
    rw [hRe]
    simpa only [prescribedWeightReturnExtended,ite_eq_right h] using he.symm

#print axioms signedWeightAnalytic

end ForsytheKrylov.SupplementWeightAnalytic
