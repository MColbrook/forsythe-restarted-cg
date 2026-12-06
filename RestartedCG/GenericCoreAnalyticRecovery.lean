module

public import RestartedCG.GenericCoreAnalyticRecoveryStatement
public import RestartedCG.GenericCoprimeProductChart
public import Mathlib.Analysis.Analytic.Polynomial

@[expose] public section


namespace RestartedCG

open Polynomial Filter
open scoped Topology

private theorem coreFactorVariation_degree {s : ℕ} (hs : 0 < s) (v : Fin s → ℝ) :
    (coreFactorVariation s v).natDegree < s := by
  let p := (degreeLTEquiv ℝ s).symm v
  change p.val.natDegree < s
  by_cases hp : p.val = 0
  · simpa [hp] using hs
  · exact (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp p.property)

private theorem coreFactorVariation_zero (s : ℕ) : coreFactorVariation s 0 = 0 := by
  simp [coreFactorVariation]

theorem genericCoreAnalyticRecovery : genericCoreAnalyticRecoveryStatement := by
  intro s ξ P Q H₀ a₀ C₀
  dsimp only
  intro hs hξ hP hQ hH hcoprime hC₀ hbase hpositive
  let Δ := Lagrange.nodal Finset.univ ξ
  let z₀ : GenericCoreCoordinates s := (a₀, 0, C₀, 0)
  let x (i : Fin (2 * s)) : ℝ := a₀ + 1 + (i.val : ℝ)
  have hx : Function.Injective x := by
    intro i j hij
    apply Fin.ext
    have h : (i.val : ℝ) = (j.val : ℝ) := add_left_cancel hij
    exact_mod_cast h
  have hxa (i : Fin (2 * s)) : x i - a₀ ≠ 0 := by
    have h : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
    dsimp [x]
    linarith
  let Y (z : GenericCoreCoordinates s) (i : Fin (2 * s)) : ℝ :=
    z.2.2.1 + Δ.eval (x i) * (H₀.eval (x i) + coreFactorEvalCLM (s - 2) (x i) z.2.2.2) +
      z.2.1 * ((Δ.eval (x i) - Δ.eval z.1) / (x i - z.1))
  have ha : AnalyticAt ℝ (fun z : GenericCoreCoordinates s ↦ z.1) z₀ := analyticAt_fst
  have hu : AnalyticAt ℝ (fun z : GenericCoreCoordinates s ↦ z.2.1) z₀ :=
    analyticAt_fst.comp analyticAt_snd
  have hC : AnalyticAt ℝ (fun z : GenericCoreCoordinates s ↦ z.2.2.1) z₀ :=
    analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)
  have hHc : AnalyticAt ℝ (fun z : GenericCoreCoordinates s ↦ z.2.2.2) z₀ :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  have hY : AnalyticAt ℝ Y z₀ := by
    apply AnalyticAt.pi
    intro i
    have hE : AnalyticAt ℝ (fun a : ℝ ↦ Δ.eval a) a₀ :=
      (AnalyticOnNhd.eval_polynomial (𝕜 := ℝ) Δ) a₀ (Set.mem_univ a₀)
    have hquot : AnalyticAt ℝ (fun z : GenericCoreCoordinates s ↦
        (Δ.eval (x i) - Δ.eval z.1) / (x i - z.1)) z₀ :=
      (analyticAt_const.sub (hE.comp ha)).div (analyticAt_const.sub ha) (hxa i)
    exact (hC.add (analyticAt_const.mul (analyticAt_const.add
      (((coreFactorEvalCLM (s - 2) (x i)).analyticAt _).comp hHc)))).add (hu.mul hquot)
  let F := coreProductValues s P Q x
  have hY₀ : Y z₀ = F 0 := by
    funext i
    have h := congrArg (fun p : ℝ[X] ↦ p.eval (x i)) hbase
    simp only [eval_mul, eval_add, eval_C] at h
    change C₀ + Δ.eval (x i) * (H₀.eval (x i) + coreFactorEvalCLM (s - 2) (x i) 0) +
      0 * _ = ((P + coreFactorVariation s 0) * (Q + coreFactorVariation s 0)).eval (x i)
    simpa only [map_zero, coreFactorVariation_zero, add_zero, zero_mul, eval_mul] using h.symm
  obtain ⟨φ, hφ₀, hφ, hright, _⟩ := genericCoprimeProductChart s P Q (by omega) hP hQ hcoprime x hx
  change φ (F 0) = 0 at hφ₀
  change AnalyticAt ℝ φ (F 0) at hφ
  let split := φ ∘ Y
  have hsplit₀ : split z₀ = 0 := by simpa only [split, Function.comp_apply, hY₀] using hφ₀
  have hsplit : AnalyticAt ℝ split z₀ := (hY₀.symm ▸ hφ).comp hY
  let D (z : GenericCoreCoordinates s) := P + coreFactorVariation s (split z).1
  let Dplus (z : GenericCoreCoordinates s) := Q + coreFactorVariation s (split z).2
  let v (z : GenericCoreCoordinates s) := genericCoreRawWeight s ξ (D z) z.1
  let weight (z : GenericCoreCoordinates s) (i : Fin (s + 2)) := (∑ j, v z j)⁻¹ * v z i
  have hD₀ : D z₀ = P := by simp [D, hsplit₀, coreFactorVariation_zero]
  have hv₀ (i : Fin (s + 2)) : v z₀ i = genericCoreRawWeight s ξ P a₀ i := by
    change genericCoreRawWeight s ξ (D z₀) a₀ i = _
    rw [hD₀]
  have hvpos (i : Fin (s + 2)) : 0 < v z₀ i := by rw [hv₀]; exact hpositive i
  have hdenom₀ (i : Fin (s + 2)) : (D z₀).eval (ξ i) * Δ.derivative.eval (ξ i) ≠ 0 := by
    intro h
    have hz := hvpos i
    change 0 < (ξ i - a₀) / ((D z₀).eval (ξ i) * Δ.derivative.eval (ξ i)) at hz
    rw [h, div_zero] at hz
    exact (lt_irrefl 0) hz
  have hDval (i : Fin (s + 2)) : AnalyticAt ℝ (fun z ↦ (D z).eval (ξ i)) z₀ := by
    change AnalyticAt ℝ (fun z ↦ (P + coreFactorVariation s (split z).1).eval (ξ i)) z₀
    simp only [eval_add]
    exact analyticAt_const.add (((coreFactorEvalCLM s (ξ i)).analyticAt _).comp (analyticAt_fst.comp hsplit))
  have hv (i : Fin (s + 2)) : AnalyticAt ℝ (fun z ↦ v z i) z₀ :=
    (analyticAt_const.sub ha).div ((hDval i).mul analyticAt_const) (hdenom₀ i)
  have hsum₀ : 0 < ∑ i, v z₀ i := Finset.sum_pos (fun i _ ↦ hvpos i) Finset.univ_nonempty
  have hweight : AnalyticAt ℝ weight z₀ := by
    apply AnalyticAt.pi
    intro i
    have hsum : AnalyticAt ℝ (fun z ↦ ∑ j, v z j) z₀ :=
      Finset.univ.analyticAt_fun_sum (fun j _ ↦ hv j)
    exact (hsum.inv hsum₀.ne').mul (hv i)
  have hYt : Tendsto Y (𝓝 z₀) (𝓝 (F 0)) := hY₀ ▸ hY.continuousAt
  have hsplit_eq : ∀ᶠ z in 𝓝 z₀, F (split z) = Y z := hYt.eventually hright
  have hxaev (i : Fin (2 * s)) : ∀ᶠ z : GenericCoreCoordinates s in 𝓝 z₀, x i - z.1 ≠ 0 :=
    (continuousAt_const.sub ha.continuousAt).eventually_ne (hxa i)
  have hvev (i : Fin (s + 2)) : ∀ᶠ z in 𝓝 z₀, 0 < v z i :=
    continuousAt_const.eventually_lt (hv i).continuousAt (hvpos i)
  have hCev : ∀ᶠ z : GenericCoreCoordinates s in 𝓝 z₀, 0 < z.2.2.1 :=
    continuousAt_const.eventually_lt hC.continuousAt hC₀
  refine ⟨split, weight, hsplit₀, hsplit, hweight, ?_, ?_⟩
  · funext i
    change (∑ j, v z₀ j)⁻¹ * v z₀ i = _
    simp only [hv₀]
  · filter_upwards [hsplit_eq, Filter.eventually_all.mpr hxaev, Filter.eventually_all.mpr hvev, hCev]
      with z hz hzx hzv hzC
    have hDz : IsMonicOfDegree (D z) s := hP.add_right (coreFactorVariation_degree (by omega) _)
    have hDzplus : IsMonicOfDegree (Dplus z) s := hQ.add_right (coreFactorVariation_degree (by omega) _)
    have hH₀z : IsMonicOfDegree (H₀ + coreFactorVariation (s - 2) z.2.2.2) (s - 2) :=
      hH.add_right (coreFactorVariation_degree (by omega) _)
    let M := genericCoreProduct s Δ H₀ z
    have hΔ : IsMonicOfDegree Δ (s + 2) := ⟨by simp [Δ], Lagrange.nodal_monic⟩
    have hM : IsMonicOfDegree M (2 * s) := by
      have hmain := hΔ.mul hH₀z
      have hmain' : IsMonicOfDegree (Δ * (H₀ + coreFactorVariation (s - 2) z.2.2.2)) (2 * s) :=
        (show s + 2 + (s - 2) = 2 * s by omega) ▸ hmain
      have hdd : (corePolynomialDividedDifference Δ z.1).natDegree = s + 1 := by
        unfold corePolynomialDividedDifference
        rw [natDegree_divByMonic _ (monic_X_sub_C _), hΔ.natDegree_eq, natDegree_X_sub_C]
        omega
      have hsmall : (C z.2.1 * corePolynomialDividedDifference Δ z.1).natDegree < 2 * s := by
        apply lt_of_le_of_lt natDegree_mul_le
        rw [natDegree_C, hdd]
        omega
      exact (IsMonicOfDegree.add_left (by simp; omega) hmain').add_right hsmall
    have hprod : D z * Dplus z = M := by
      have hmonic : IsMonicOfDegree (D z * Dplus z) (2 * s) := by
        simpa only [two_mul] using hDz.mul hDzplus
      apply sub_eq_zero.mp
      apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx
      · intro i
        have hi := congrFun hz i
        have hdd := modByMonic_add_div Δ (X - C z.1)
        rw [modByMonic_X_sub_C_eq_C_eval] at hdd
        have hdiv := congrArg (fun p : ℝ[X] ↦ p.eval (x i)) hdd
        simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X] at hdiv
        have hdiv' : (corePolynomialDividedDifference Δ z.1).eval (x i) =
            (Δ.eval (x i) - Δ.eval z.1) / (x i - z.1) := by
          apply (eq_div_iff (hzx i)).mpr
          change (Δ /ₘ (X - C z.1)).eval (x i) * (x i - z.1) = _
          linarith
        rw [eval_sub, sub_eq_zero]
        change F (split z) i = M.eval (x i)
        rw [hi]
        simp only [M, genericCoreProduct, eval_add, eval_mul, eval_C, hdiv']
        rfl
      · simpa only [Fintype.card_fin] using hmonic.natDegree_sub_lt (by omega) hM
    have hDne (i : Fin (s + 2)) : (D z).eval (ξ i) ≠ 0 := by
      intro h
      have hh := hzv i
      change 0 < (ξ i - z.1) / ((D z).eval (ξ i) * Δ.derivative.eval (ξ i)) at hh
      rw [h, zero_mul, div_zero] at hh
      exact (lt_irrefl 0) hh
    have hsum : 0 < ∑ i, v z i := Finset.sum_pos (fun i _ ↦ hzv i) Finset.univ_nonempty
    refine ⟨hprod, hDz, hDzplus, hzC, hDne, hzv, fun _ ↦ rfl, ?_, ?_⟩
    · exact (Finset.mul_sum ..).symm.trans (inv_mul_cancel₀ hsum.ne')
    · exact fun i ↦ mul_pos (inv_pos.mpr hsum) (hzv i)

end RestartedCG

#print axioms RestartedCG.genericCoreAnalyticRecovery
