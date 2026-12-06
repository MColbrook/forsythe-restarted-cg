module

public import RestartedCG.BareCoreFactorChartAnalyticStatement
public import ProofProject.SpectralAnalyticPolynomialFamilies
public import ProofProject.CanonicalTranslation

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject Filter
open scoped Topology

theorem bareCoreNumeratorRootIdentity : BareCoreNumeratorRootIdentity := by
  intro s ξ w hξ
  let P := canonicalMonicPolynomial s ξ w
  let Δ := Lagrange.nodal Finset.univ ξ
  have hPoly : genericCoreNumerator s ξ w P =
      ∑ i, C (w i * P.eval (ξ i)) * Lagrange.nodal (Finset.univ.erase i) ξ := by
    unfold genericCoreNumerator
    rw [Lagrange.interpolate_eq_nodalWeight_mul_nodal_div_X_sub_C]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Lagrange.nodal_erase_eq_nodal_div hi]
    have hΔ' : Δ.derivative.eval (ξ i) ≠ 0 := by
      have h := Lagrange.nodalWeight_ne_zero (s := Finset.univ) (v := ξ) hξ.injOn hi
      rw [Lagrange.nodalWeight_eq_eval_derivative_nodal hi] at h
      intro hz
      exact h (by rw [show (Lagrange.nodal Finset.univ ξ).derivative.eval (ξ i) = 0 from hz, inv_zero])
    let k := Lagrange.nodalWeight Finset.univ ξ i
    calc
      _ = C (k * (w i * P.eval (ξ i) * Δ.derivative.eval (ξ i))) *
          Lagrange.nodal (Finset.univ.erase i) ξ := by
        dsimp only [k, Δ, P]
        simp only [map_mul]
        ring
      _ = _ := by
        have hk : k = (Δ.derivative.eval (ξ i))⁻¹ := Lagrange.nodalWeight_eq_eval_derivative_nodal hi
        have h : k * (w i * P.eval (ξ i) * Δ.derivative.eval (ξ i)) = w i * P.eval (ξ i) := by
          rw [hk]
          field_simp [hΔ']
        rw [h]
  rw [bareCoreRecoveryRoot, coeff_zero_eq_eval_zero, hPoly, eval_finsetSum]
  simp only [eval_mul, eval_C]
  rfl

/-- Joint analyticity of the monic energy and normalized squared-weight
step follows from the moving-node Gram solve without residual rescaling. -/
theorem bareMonicEnergyAndWeightAnalytic
    {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (s : ℕ) (ξ w : E → ι → ℝ) (p : E)
    (hξ : ∀ i, AnalyticAt ℝ (fun x ↦ ξ x i) p)
    (hw : ∀ i, AnalyticAt ℝ (fun x ↦ w x i) p)
    (hG : (finiteMomentGram s (ξ p) (w p)).det ≠ 0)
    (hE : canonicalMonicEnergy s (ξ p) (w p) ≠ 0) :
    AnalyticAt ℝ (fun x ↦ canonicalMonicEnergy s (ξ x) (w x)) p ∧
      AnalyticAt ℝ (fun x ↦ generalMonicSquaredWeightMap s (ξ x) (w x)) p := by
  have heval (i : ι) := analyticAt_canonicalMonicPolynomial_comp_eval
    s ξ w (fun x ↦ ξ x i) hξ hw (hξ i) hG
  have hEnergy : AnalyticAt ℝ (fun x ↦ canonicalMonicEnergy s (ξ x) (w x)) p := by
    unfold canonicalMonicEnergy
    apply Finset.univ.analyticAt_fun_sum
    intro i _
    exact (hw i).mul ((heval i).pow 2)
  refine ⟨hEnergy, AnalyticAt.pi fun i ↦ ?_⟩
  unfold generalMonicSquaredWeightMap
  exact ((hw i).mul ((heval i).pow 2)).div hEnergy hE

private theorem monicFamilyCoefficients {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {b : E → Fin s → ℝ} {p : E} (hb : AnalyticAt ℝ b p) :
    SpectralPolynomialCoeffAnalyticAt (fun x ↦ generalMonicPolynomial s (b x)) p := by
  intro n
  simp only [generalMonicPolynomial, coeff_add, coeff_X_pow, finsetSum_coeff, coeff_C_mul]
  apply analyticAt_const.add
  apply Finset.univ.analyticAt_fun_sum
  intro j _
  exact ((analyticAt_pi_iff.mp hb) j).mul analyticAt_const

theorem bareCoreFactorChartAnalytic : BareCoreFactorChartAnalytic := by
  intro E _ _ s hs ξ w p hξ hw hG hGPlus hν
  classical
  let a (x : E) := bareCoreRecoveryRoot s (ξ x) (w x)
  let P (x : E) := canonicalMonicPolynomial s (ξ x) (w x)
  let wPlus (x : E) := generalMonicSquaredWeightMap s (ξ x) (w x)
  let PPlus (x : E) := canonicalMonicPolynomial s (ξ x) (wPlus x)
  let Δ (x : E) := Lagrange.nodal Finset.univ (ξ x)
  let recovery (x : E) : ℝ[X] := X - C (a x)
  let F (x : E) := (recovery x) * P x * PPlus x
  let Q (x : E) := F x /ₘ Δ x
  let rem (x : E) := F x %ₘ Δ x
  let H (x : E) := Q x /ₘ recovery x
  have hsp : 0 < s := by omega
  obtain ⟨hEnergy, hPlus⟩ := bareMonicEnergyAndWeightAnalytic s ξ w p hξ hw hG hν
  have ha : AnalyticAt ℝ a p := by
    dsimp only [a, bareCoreRecoveryRoot]
    refine (AnalyticAt.neg ?_).div hEnergy hν
    apply Finset.univ.analyticAt_fun_sum
    intro i _
    have heval := analyticAt_canonicalMonicPolynomial_comp_eval s ξ w (fun x ↦ ξ x i) hξ hw (hξ i) hG
    have hNodal : AnalyticAt ℝ
        (fun x ↦ (Lagrange.nodal (Finset.univ.erase i) (ξ x)).eval 0) p := by
      simp only [Lagrange.eval_nodal, zero_sub]
      exact (Finset.univ.erase i).analyticAt_fun_prod fun j _ ↦ (hξ j).neg
    exact ((hw i).mul heval).mul hNodal
  have hP : SpectralPolynomialCoeffAnalyticAt P p :=
    monicFamilyCoefficients (analyticAt_generalMonicCoefficients_comp s ξ w hξ hw hG)
  have hPPlus : SpectralPolynomialCoeffAnalyticAt PPlus p :=
    monicFamilyCoefficients (analyticAt_generalMonicCoefficients_comp s ξ wPlus
      hξ (analyticAt_pi_iff.mp hPlus) hGPlus)
  have hΔ : SpectralPolynomialCoeffAnalyticAt Δ p := by
    intro n
    exact analyticAt_coeff_prod_X_sub_C hξ n
  have hRecovery : SpectralPolynomialCoeffAnalyticAt recovery p := by
    have hX : SpectralPolynomialCoeffAnalyticAt (fun _ : E ↦ X : E → ℝ[X]) p := fun _ ↦ analyticAt_const
    exact hX.sub (spectralPolynomialC_coeffAnalyticAt ha)
  have hF : SpectralPolynomialCoeffAnalyticAt F p := (hRecovery.mul hP).mul hPPlus
  have hFDeg : ∀ᶠ x in 𝓝 p, (F x).natDegree < (1 + s + s) + 1 :=
    Eventually.of_forall fun x ↦ by
      have hMonic : IsMonicOfDegree (F x) (1+s+s) :=
        ((isMonicOfDegree_X_sub_one (a x)).mul
          (generalMonicPolynomial_isMonicOfDegree hsp _)).mul (generalMonicPolynomial_isMonicOfDegree hsp _)
      rw [hMonic.natDegree_eq]
      omega
  have hΔDeg : ∀ᶠ x in 𝓝 p, IsMonicOfDegree (Δ x) (s+2) :=
    Eventually.of_forall fun x ↦ ⟨by simp [Δ], Lagrange.nodal_monic⟩
  have hQ : SpectralPolynomialCoeffAnalyticAt Q p := hF.divByMonic hΔ hFDeg hΔDeg
  have hRem : SpectralPolynomialCoeffAnalyticAt rem p := hF.modByMonic hΔ hFDeg hΔDeg
  have hQDeg : ∀ᶠ x in 𝓝 p, (Q x).natDegree < (1+s+s)+1 := by
    filter_upwards [hΔDeg, hFDeg] with x hx hxf
    dsimp only [Q]
    rw [natDegree_divByMonic _ hx.monic]
    exact (Nat.sub_le _ _).trans_lt hxf
  have hRecoveryDeg : ∀ᶠ x in 𝓝 p, IsMonicOfDegree (recovery x) 1 :=
    Eventually.of_forall fun x ↦ isMonicOfDegree_X_sub_one (a x)
  have hH : SpectralPolynomialCoeffAnalyticAt H p :=
    hQ.divByMonic hRecovery hQDeg hRecoveryDeg
  refine ha.prod (AnalyticAt.pi fun j ↦ ?_)
  simp only [twoRestartPhaseFactorCoordinates]
  split_ifs with hzero hone
  · change AnalyticAt ℝ (fun x ↦ (Q x).eval (a x)) p
    exact hQ.eval hQDeg ha
  · change AnalyticAt ℝ (fun x ↦ (rem x).coeff 1) p
    exact hRem 1
  · change AnalyticAt ℝ (fun x ↦ (H x).coeff (j.1 - 2)) p
    exact hH _

end RestartedCG
