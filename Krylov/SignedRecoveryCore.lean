module

public import RestartedCG.GenericCoreAnalyticRecoveryStatement
public import RestartedCG.GenericCoprimeProductChart
public import Krylov.MixedElevatedSigns
public import Mathlib.Analysis.Analytic.Polynomial

/-! Adapted from `RestartedCG.GenericCoreAnalyticRecovery` by Matthew J. Colbrook,
George Stepaniants and Alex Townsend. Here the core masses may have both signs.
The moment normalisation follows from barycentric interpolation, and the
zero-scale chart is identified on the whole line of displacements. -/
@[expose] public section
noncomputable section
namespace ForsytheKrylov.SignedRecovery
open Polynomial Filter RestartedCG KrylovAnalysis
open scoped Topology BigOperators

private theorem coreFactorVariation_degree {s : ℕ} (hs : 0 < s) (v : Fin s → ℝ) :
    (coreFactorVariation s v).natDegree < s := by
  let p := (degreeLTEquiv ℝ s).symm v
  change p.val.natDegree < s
  by_cases hp : p.val = 0
  · simpa [hp] using hs
  · exact (natDegree_lt_iff_degree_lt hp).mpr (mem_degreeLT.mp p.property)

private theorem coreFactorVariation_zero (s : ℕ) : coreFactorVariation s 0 = 0 := by
  simp [coreFactorVariation]

/-- The two phase factors and the signed unit-mass measure in the
coordinates `(a,U,C₊,H-H₀)`. The sheet `U=0, C₊=C₀, H=H₀` is exact. -/
theorem core_chart {s : ℕ} (ξ : Fin (s+2) → ℝ) (P Q H₀ : ℝ[X]) (a₀ C₀ : ℝ)
    (hs : 4 ≤ s) (hξ : Function.Injective ξ) (hP : IsMonicOfDegree P s)
    (hQ : IsMonicOfDegree Q s) (hH : IsMonicOfDegree H₀ (s-2)) (hcoprime : IsCoprime P Q)
    (hC₀ : 0<C₀) (hbase : P*Q=C C₀+Lagrange.nodal Finset.univ ξ*H₀) :
    let z₀ : GenericCoreCoordinates s := (a₀,0,C₀,0)
    ∃ (split : GenericCoreCoordinates s → (Fin s → ℝ) × (Fin s → ℝ))
      (weight : GenericCoreCoordinates s → Fin (s+2) → ℝ),
      split z₀=0 ∧ AnalyticAt ℝ split z₀ ∧ AnalyticAt ℝ weight z₀ ∧
      (∀ a : ℝ, split (a,0,C₀,0)=0 ∧ weight (a,0,C₀,0)=Signed.phaseMass ξ a Q) ∧
      ∀ᶠ z in 𝓝 z₀,
        let D := P+coreFactorVariation s (split z).1
        let Dplus := Q+coreFactorVariation s (split z).2
        let v := genericCoreRawWeight s ξ D z.1
        D*Dplus=genericCoreProduct s (Lagrange.nodal Finset.univ ξ) H₀ z ∧
        IsMonicOfDegree D s ∧ IsMonicOfDegree Dplus s ∧ 0<z.2.2.1 ∧
        (∀ i, D.eval (ξ i)≠0) ∧ 0<∑ i, v i ∧ (∀ i, weight z i=(∑ j,v j)⁻¹*v i) ∧
        (∑ i,weight z i)=1 := by
  dsimp only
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
  have nodal (i : Fin (s+2)) : P.eval (ξ i)*Q.eval (ξ i)=C₀ := by
    simpa only [eval_mul,eval_add,eval_C,Lagrange.eval_nodal_at_node (Finset.mem_univ i),zero_mul,add_zero] using
      congrArg (fun R : ℝ[X] ↦ R.eval (ξ i)) hbase
  have den (i : Fin (s+2)) : P.eval (ξ i)*Δ.derivative.eval (ξ i)≠0 := by
    refine mul_ne_zero (fun h ↦ hC₀.ne' ?_) ?_
    · simpa only [h,zero_mul] using (nodal i).symm
    · exact (Mixed.nodalDerivative_eval ξ i).symm ▸ Mixed.nodalDerivative_ne_zero hξ i
  have hdenom₀ (i : Fin (s+2)) : (D z₀).eval (ξ i)*Δ.derivative.eval (ξ i)≠0 := by rw [hD₀]; exact den i
  have raw (a : ℝ) (i : Fin (s+2)) :
      genericCoreRawWeight s ξ P a i=Signed.phaseMass ξ a Q i/C₀ := by
    dsimp only [genericCoreRawWeight,Signed.phaseMass]
    rw [←nodal i]
    have h1 : P.eval (ξ i)≠0 := left_ne_zero_of_mul (den i)
    have h2 : (Lagrange.nodal Finset.univ ξ).derivative.eval (ξ i)≠0 := right_ne_zero_of_mul (den i)
    have h3 : Q.eval (ξ i)≠0 := right_ne_zero_of_mul (nodal i ▸ hC₀.ne')
    field_simp [h1,h2,h3]
  have raw_sum (a : ℝ) : (∑ i, genericCoreRawWeight s ξ P a i)=1/C₀ := by
    simp only [raw,←Finset.sum_div,Signed.phaseMass_sum ξ hξ a Q hQ.monic hQ.natDegree_eq]
  have hDval (i : Fin (s + 2)) : AnalyticAt ℝ (fun z ↦ (D z).eval (ξ i)) z₀ := by
    change AnalyticAt ℝ (fun z ↦ (P + coreFactorVariation s (split z).1).eval (ξ i)) z₀
    simp only [eval_add]
    exact analyticAt_const.add (((coreFactorEvalCLM s (ξ i)).analyticAt _).comp (analyticAt_fst.comp hsplit))
  have hv (i : Fin (s + 2)) : AnalyticAt ℝ (fun z ↦ v z i) z₀ :=
    (analyticAt_const.sub ha).div ((hDval i).mul analyticAt_const) (hdenom₀ i)
  have hsum₀ : 0 < ∑ i, v z₀ i := by simp only [hv₀,raw_sum]; positivity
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
  have hdev (i : Fin (s+2)) : ∀ᶠ z in 𝓝 z₀, (D z).eval (ξ i)≠0 :=
    (hDval i).continuousAt.eventually_ne (left_ne_zero_of_mul (hdenom₀ i))
  have hsev : ∀ᶠ z in 𝓝 z₀, 0 < ∑ i,v z i :=
    continuousAt_const.eventually_lt (Finset.univ.analyticAt_fun_sum (fun i _ ↦ hv i)).continuousAt hsum₀
  have hCev : ∀ᶠ z : GenericCoreCoordinates s in 𝓝 z₀, 0 < z.2.2.1 :=
    continuousAt_const.eventually_lt hC.continuousAt hC₀
  refine ⟨split,weight,hsplit₀,hsplit,hweight,?_,?_⟩
  · intro a
    have atzero : Y (a,0,C₀,0)=Y z₀ := by ext i; simp [Y,z₀]
    have split0 : split (a,0,C₀,0)=0 := by simpa only [split,Function.comp_apply,atzero] using hsplit₀
    refine ⟨split0,?_⟩
    have de : D (a,0,C₀,0)=P := by simp [D,split0,coreFactorVariation_zero]
    funext i
    change (∑ j,genericCoreRawWeight s ξ (D (a,0,C₀,0)) a j)⁻¹*
      genericCoreRawWeight s ξ (D (a,0,C₀,0)) a i=_
    rw [de,raw_sum,raw,one_div,inv_inv]
    field_simp
  · filter_upwards [hsplit_eq,Filter.eventually_all.mpr hxaev,Filter.eventually_all.mpr hdev,hsev,hCev]
      with z hz hzx hDz0 hsum hzC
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
    exact ⟨hprod,hDz,hDzplus,hzC,hDz0,hsum,fun _ ↦ rfl,
      (Finset.mul_sum ..).symm.trans (inv_mul_cancel₀ hsum.ne')⟩

end ForsytheKrylov.SignedRecovery
