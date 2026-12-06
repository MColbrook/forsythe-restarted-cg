module

public import RestartedCG.BareAdjacentCoreRemaindersStatement
public import RestartedCG.BareCoreFactorChartAnalytic
public import RestartedCG.GenericCorePureReturn
public import RestartedCG.GenericCoreNumerator
public import RestartedCG.GenericCoreDivision
public import ProofProject.CanonicalTranslation

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

/-- The exact first-moment identity in the canonical forward chart. -/
theorem bareCoreCanonicalMoment (s : ℕ) (ξ w : Fin (s+2) → ℝ)
    (hs : 0 < s) (hξ : Function.Injective ξ) (hG : (finiteMomentGram s ξ w).det ≠ 0)
    (hν : 0 < canonicalMonicEnergy s ξ w) :
    ∀ i, w i * (canonicalMonicPolynomial s ξ w).eval (ξ i) =
      canonicalMonicEnergy s ξ w * (ξ i - bareCoreRecoveryRoot s ξ w) /
        (Lagrange.nodal Finset.univ ξ).derivative.eval (ξ i) := by
  let P := canonicalMonicPolynomial s ξ w
  have hP : IsMonicOfDegree P s := generalMonicPolynomial_isMonicOfDegree hs _
  have hOrth (v : ℝ[X]) (hv : v.natDegree < s) : ∑ i, w i * P.eval (ξ i) * v.eval (ξ i) = 0 :=
    canonicalMonicPolynomial_orthogonal_polynomial hG hv
  have h := (genericCoreNumerator_identity s ξ w P hs hξ hP hν hOrth).2
  intro i
  rw [bareCoreNumeratorRootIdentity s ξ w hξ]
  exact h i

private theorem lowerFamilyCoefficients {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {b : E → Fin s → ℝ} {p : E} (hb : AnalyticAt ℝ b p) :
    SpectralPolynomialCoeffAnalyticAt (fun x ↦ twoRestartLowerVariationPolynomial (b x)) p := by
  intro j
  simp only [twoRestartLowerVariationPolynomial, finsetSum_coeff, coeff_C_mul]
  apply Finset.univ.analyticAt_fun_sum
  intro i _
  exact ((analyticAt_pi_iff.mp hb) i).mul analyticAt_const

private theorem canonicalFamilyCoefficients
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ) (ξ w : E → Fin (s+2) → ℝ) (p : E)
    (hξ : ∀ i, AnalyticAt ℝ (fun x ↦ ξ x i) p)
    (hw : ∀ i, AnalyticAt ℝ (fun x ↦ w x i) p)
    (hG : (finiteMomentGram s (ξ p) (w p)).det ≠ 0) :
    SpectralPolynomialCoeffAnalyticAt (fun x ↦ canonicalMonicPolynomial s (ξ x) (w x)) p := by
  intro j
  simp only [canonicalMonicPolynomial, generalMonicPolynomial, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul]
  apply analyticAt_const.add
  apply Finset.univ.analyticAt_fun_sum
  intro i _
  exact ((analyticAt_pi_iff.mp (analyticAt_generalMonicCoefficients_comp s ξ w hξ hw hG)) i).mul
    analyticAt_const

theorem bareAdjacentCoreRemainders : BareAdjacentCoreRemainders := by
  intro E _ _ s hs ξ w p step w₁ w₂ z z₁ a₂ Δ iU U C₁ hξ hw hInj hG hG₁ hG₂ hν hC₁ hC₂
  classical
  let a (x : E) := (z x).1
  let a₁ (x : E) := (z₁ x).1
  let P (x : E) := canonicalMonicPolynomial s (ξ x) (w x)
  let Q (x : E) := canonicalMonicPolynomial s (ξ x) (w₁ x)
  let P₂ (x : E) := canonicalMonicPolynomial s (ξ x) (w₂ x)
  let ν (x : E) := canonicalMonicEnergy s (ξ x) (w x)
  let C₂ (x : E) := canonicalMonicEnergy s (ξ x) (w₂ x)
  let recov (x : E) : ℝ[X] := X - C (a x)
  let dd (x : E) := corePolynomialDividedDifference (Δ x) (a x)
  let G (x : E) := finiteMomentGram s (ξ x) (w₂ x)
  let B (x : E) (j : Fin s) :=
    -(∑ i, w x i * (P x).eval (ξ x i) * (dd x).eval (ξ x i)^2 * ξ x i ^ (j : ℕ)) /
       (ν x * C₁ x)
  let R (x : E) := twoRestartLowerVariationPolynomial ((G x)⁻¹.mulVec (B x))
  let T (x : E) := Q x * R x
  let URem (x : E) := (T x %ₘ Δ x).coeff (s+1)
  let J (x : E) (i : Fin (s+2)) := (dd x).eval (ξ x i) + U x * (T x).eval (ξ x i)
  let CRem (x : E) := (∑ i, w₁ x i * (J x i)^2) / C₁ x
  let K (x : E) := (Δ x).eval (a x) / C₁ x
  let RA (x : E) :=
    URem x * (Δ x).eval (a₁ x) / C₂ x + K x * (dd x).eval (a₁ x) / C₂ x -
      U x * (Δ x).eval (a x) * CRem x / (C₁ x * C₂ x)
  let RB (x : E) (j : Fin s) :=
    if j.1 = 0 then URem x else if j.1 = 1 then CRem x else ((T x) /ₘ Δ x).coeff (j.1 - 2)
  have hsp : 0 < s := by omega
  obtain ⟨hEnergy, hW₁⟩ := bareMonicEnergyAndWeightAnalytic s ξ w p hξ hw hG hν.ne'
  have hw₁ := analyticAt_pi_iff.mp hW₁
  obtain ⟨hEnergy₁, hW₂⟩ := bareMonicEnergyAndWeightAnalytic s ξ w₁ p hξ hw₁ hG₁ hC₁.ne'
  have hw₂ := analyticAt_pi_iff.mp hW₂
  obtain ⟨hEnergy₂, _⟩ := bareMonicEnergyAndWeightAnalytic s ξ w₂ p hξ hw₂ hG₂ hC₂.ne'
  have hz : AnalyticAt ℝ z p := bareCoreFactorChartAnalytic E s (by omega) ξ w p hξ hw hG hG₁ hν.ne'
  have hz₁ : AnalyticAt ℝ z₁ p := bareCoreFactorChartAnalytic E s (by omega) ξ w₁ p hξ hw₁ hG₁ hG₂ hC₁.ne'
  have ha : AnalyticAt ℝ a p := analyticAt_fst.comp hz
  have ha₁ : AnalyticAt ℝ a₁ p := analyticAt_fst.comp hz₁
  have hU : AnalyticAt ℝ U p := (analyticAt_pi_iff.mp (analyticAt_snd.comp hz)) iU
  have hΔ : SpectralPolynomialCoeffAnalyticAt Δ p := fun j ↦ analyticAt_coeff_prod_X_sub_C hξ j
  have hΔMonic (x : E) : IsMonicOfDegree (Δ x) (s+2) := ⟨by simp [Δ], Lagrange.nodal_monic⟩
  have hΔDeg : ∀ᶠ x in 𝓝 p, (Δ x).natDegree < s+3 :=
    Eventually.of_forall fun x ↦ by rw [(hΔMonic x).natDegree_eq]; omega
  have hRecov : SpectralPolynomialCoeffAnalyticAt recov p := by
    have hX : SpectralPolynomialCoeffAnalyticAt (fun _ : E ↦ X : E → ℝ[X]) p :=
      fun _ ↦ analyticAt_const
    exact hX.sub (spectralPolynomialC_coeffAnalyticAt ha)
  have hdd : SpectralPolynomialCoeffAnalyticAt dd p :=
    hΔ.divByMonic hRecov hΔDeg (Eventually.of_forall fun x ↦ isMonicOfDegree_X_sub_one (a x))
  have hddDeg : ∀ᶠ x in 𝓝 p, (dd x).natDegree < s+2 :=
    Eventually.of_forall fun x ↦ by
      dsimp only [dd, corePolynomialDividedDifference]
      rw [natDegree_divByMonic _ (monic_X_sub_C _), (hΔMonic x).natDegree_eq, natDegree_X_sub_C]
      omega
  have hB (j : Fin s) : AnalyticAt ℝ (fun x ↦ B x j) p := by
    dsimp only [B]
    refine (AnalyticAt.neg ?_).div (hEnergy.mul hEnergy₁) (mul_ne_zero hν.ne' hC₁.ne')
    apply Finset.univ.analyticAt_fun_sum
    intro i _
    exact (((hw i).mul (analyticAt_canonicalMonicPolynomial_comp_eval
      s ξ w (fun x ↦ ξ x i) hξ hw (hξ i) hG)).mul ((hdd.eval hddDeg (hξ i)).pow 2)).mul
      ((hξ i).pow (j : ℕ))
  have hVec : AnalyticAt ℝ (fun x ↦ (G x)⁻¹.mulVec (B x)) p := by
    apply AnalyticAt.pi
    intro j
    unfold Matrix.mulVec dotProduct
    apply Finset.univ.analyticAt_fun_sum
    intro i _
    exact (analyticAt_finiteMomentGram_comp_inv_entry s ξ w₂ hξ hw₂ hG₂ j i).mul (hB i)
  have hR : SpectralPolynomialCoeffAnalyticAt R p := lowerFamilyCoefficients hVec
  have hT : SpectralPolynomialCoeffAnalyticAt T p :=
    (canonicalFamilyCoefficients s ξ w₁ p hξ hw₁ hG₁).mul hR
  have hTDeg : ∀ᶠ x in 𝓝 p, (T x).natDegree < 2*s+1 :=
    Eventually.of_forall fun x ↦ by
      have hQ : IsMonicOfDegree (Q x) s := generalMonicPolynomial_isMonicOfDegree hsp _
      have hRdeg : (R x).natDegree < s := twoRestartLowerVariationPolynomial_natDegree_lt hsp _
      apply natDegree_mul_le.trans_lt
      change (Q x).natDegree + (R x).natDegree < 2*s+1
      rw [hQ.natDegree_eq]
      omega
  have hRem : SpectralPolynomialCoeffAnalyticAt (fun x ↦ T x %ₘ Δ x) p :=
    hT.modByMonic hΔ hTDeg (Eventually.of_forall hΔMonic)
  have hQuot : SpectralPolynomialCoeffAnalyticAt (fun x ↦ T x /ₘ Δ x) p :=
    hT.divByMonic hΔ hTDeg (Eventually.of_forall hΔMonic)
  have hJ (i : Fin (s+2)) : AnalyticAt ℝ (fun x ↦ J x i) p :=
    (hdd.eval hddDeg (hξ i)).add (hU.mul (hT.eval hTDeg (hξ i)))
  have hCRem : AnalyticAt ℝ CRem p :=
    (Finset.univ.analyticAt_fun_sum (fun i _ ↦ (hw₁ i).mul ((hJ i).pow 2))).div hEnergy₁ hC₁.ne'
  have hK : AnalyticAt ℝ K p := (hΔ.eval hΔDeg ha).div hEnergy₁ hC₁.ne'
  have hRA : AnalyticAt ℝ RA p :=
    ((((hRem (s+1)).mul (hΔ.eval hΔDeg ha₁)).div hEnergy₂ hC₂.ne').add
      ((hK.mul (hdd.eval hddDeg ha₁)).div hEnergy₂ hC₂.ne')).sub
      (((hU.mul (hΔ.eval hΔDeg ha)).mul hCRem).div (hEnergy₁.mul hEnergy₂)
        (mul_ne_zero hC₁.ne' hC₂.ne'))
  have hRB : AnalyticAt ℝ RB p := by
    apply AnalyticAt.pi
    intro j
    split_ifs
    · exact hRem (s+1)
    · exact hCRem
    · exact hQuot _
  refine ⟨RA, RB, hRA, hRB, ?_⟩
  have hInjLocal : ∀ᶠ x in 𝓝 p, Function.Injective (ξ x) := by
    have hSep (i j : Fin (s+2)) : ∀ᶠ x in 𝓝 p, i ≠ j → ξ x i ≠ ξ x j := by
      by_cases h : i = j
      · exact Eventually.of_forall fun x hn ↦ False.elim (hn h)
      · have hf : ContinuousAt (fun x ↦ ξ x i - ξ x j) p := ((hξ i).sub (hξ j)).continuousAt
        have hne : ξ p i - ξ p j ≠ 0 := sub_ne_zero.mpr (hInj.ne h)
        exact (hf.eventually (compl_singleton_mem_nhds_iff.mpr hne)).mono fun x hx _ ↦ sub_ne_zero.mp hx
    filter_upwards [eventually_all.mpr (fun i ↦ eventually_all.mpr (hSep i))] with x hx
    intro i j heq
    by_contra hn
    exact hx i j hn heq
  have hG₀loc : ∀ᶠ x in 𝓝 p, (finiteMomentGram s (ξ x) (w x)).det ≠ 0 :=
    (analyticAt_finiteMomentGram_comp_det s ξ w hξ hw).continuousAt.eventually
      (compl_singleton_mem_nhds_iff.mpr hG)
  have hG₁loc : ∀ᶠ x in 𝓝 p, (finiteMomentGram s (ξ x) (w₁ x)).det ≠ 0 :=
    (analyticAt_finiteMomentGram_comp_det s ξ w₁ hξ hw₁).continuousAt.eventually
      (compl_singleton_mem_nhds_iff.mpr hG₁)
  have hG₂loc : ∀ᶠ x in 𝓝 p, (G x).det ≠ 0 :=
    (analyticAt_finiteMomentGram_comp_det s ξ w₂ hξ hw₂).continuousAt.eventually
      (compl_singleton_mem_nhds_iff.mpr hG₂)
  filter_upwards [hInjLocal, hG₀loc, hG₁loc, hG₂loc,
    hEnergy.continuousAt.eventually (Ioi_mem_nhds hν),
    hEnergy₁.continuousAt.eventually (Ioi_mem_nhds hC₁),
    hEnergy₂.continuousAt.eventually (Ioi_mem_nhds hC₂)] with x hx hg hg₁ hg₂ hνx hc₁ hc₂
  have m₀ := bareCoreCanonicalMoment s (ξ x) (w x) hsp hx hg hνx
  have m₁ := bareCoreCanonicalMoment s (ξ x) (w₁ x) hsp hx hg₁ hc₁
  have m₂ := bareCoreCanonicalMoment s (ξ x) (w₂ x) hsp hx hg₂ hc₂
  have hMass : ∑ i, w₁ x i = 1 := by
    dsimp only [w₁, step, generalMonicSquaredWeightMap]
    rw [← Finset.sum_div]
    change ν x / ν x = 1
    exact div_self hνx.ne'
  have hMap₀ (i : Fin (s+2)) : w₁ x i = w x i * (P x).eval (ξ x i)^2 / ν x := rfl
  have hMap₁ (i : Fin (s+2)) : w₂ x i = w₁ x i * (Q x).eval (ξ x i)^2 / C₁ x := rfl
  obtain ⟨_, hH, hNormal, hC, hA⟩ := genericCorePureReturn s (ξ x) (w x) (w₁ x) (w₂ x)
    (generalMonicCoefficients s (ξ x) (w x)) (generalMonicCoefficients s (ξ x) (w₁ x))
    (a x) (a₁ x) (a₂ x) (ν x) (C₁ x) (C₂ x) hs hx hνx hc₁ hc₂ hg₂ hMass m₀ m₁ m₂
    hMap₀ hMap₁ (fun _ hv ↦ canonicalMonicPolynomial_orthogonal_polynomial hg₁ hv) rfl rfl
  refine ⟨?_, ?_⟩
  · change a₂ x - a x = 2 * U x * (Δ x).eval (a x) / C₁ x + (U x)^2 * RA x
    have hA' : a₂ x - a x = 2*(U x)*K x + (U x)^2 * RA x := hA
    rw [hA']
    dsimp only [K]
    ring
  · have hcOld : (z x).2 ⟨1, by omega⟩ = C₁ x := by
      have h := (genericCoreDivision s (ξ x) (w x) (w₁ x) (P x) (Q x)
        (a x) (a₁ x) (ν x) (C₁ x) hs hx (generalMonicPolynomial_isMonicOfDegree hsp _)
        (generalMonicPolynomial_isMonicOfDegree hsp _) hνx hc₁ m₀ hMap₀ m₁).1
      simp only [z, bareCoreFactorCoordinates, twoRestartPhaseFactorCoordinates_one,
        twoRestartPhaseFactorC, twoRestartPhaseFactorRemainder,
        twoRestartPhaseFactorProduct]
      change (((X - C (a x)) * P x * Q x) %ₘ Lagrange.nodal Finset.univ (ξ x)).coeff 1 = _
      rw [h]
      simp [mul_sub]
    have hcNew : (z₁ x).2 ⟨1, by omega⟩ = C₂ x := by
      have h := (genericCoreDivision s (ξ x) (w₁ x) (w₂ x) (Q x) (P₂ x)
        (a₁ x) (a₂ x) (C₁ x) (C₂ x) hs hx (generalMonicPolynomial_isMonicOfDegree hsp _)
        (generalMonicPolynomial_isMonicOfDegree hsp _) hc₁ hc₂ m₁ hMap₁ m₂).1
      simp only [z₁, bareCoreFactorCoordinates, twoRestartPhaseFactorCoordinates_one,
        twoRestartPhaseFactorC, twoRestartPhaseFactorRemainder,
        twoRestartPhaseFactorProduct]
      change (((X - C (a₁ x)) * Q x * P₂ x) %ₘ Lagrange.nodal Finset.univ (ξ x)).coeff 1 = _
      rw [h]
      simp [mul_sub]
    funext j
    change (z₁ x).2 j - (z x).2 j = (U x)^2 * RB x j
    by_cases hzero : j.val = 0
    · have hj : j = ⟨0, by omega⟩ := Fin.ext hzero
      rw [hj]
      exact hNormal
    · by_cases hone : j.val = 1
      · have hj : j = ⟨1, by omega⟩ := Fin.ext hone
        rw [hj, hcOld, hcNew]
        exact hC
      · have hH' : twoRestartPhaseFactorH (Δ x) (a₁ x) (Q x) (P₂ x) -
          twoRestartPhaseFactorH (Δ x) (a x) (P x) (Q x) = (U x)^2 • (T x /ₘ Δ x) := hH
        have hh := congrArg (fun F : ℝ[X] ↦ F.coeff (j.val - 2)) hH'
        simp only [z, z₁, bareCoreFactorCoordinates, twoRestartPhaseFactorCoordinates,
          RB, hzero, hone, if_false]
        change (twoRestartPhaseFactorH (Δ x) (a₁ x) (Q x) (P₂ x)).coeff (j.val - 2) -
          (twoRestartPhaseFactorH (Δ x) (a x) (P x) (Q x)).coeff (j.val - 2) =
            (U x)^2 * (T x /ₘ Δ x).coeff (j.val - 2)
        simpa only [coeff_sub, coeff_smul, smul_eq_mul] using hh

end RestartedCG
