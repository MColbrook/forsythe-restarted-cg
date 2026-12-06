module

public import RestartedCG.BareCoreReconstructionIdentityStatement
public import RestartedCG.BareCoreFactorChartAnalytic
public import RestartedCG.GenericCoreNumerator
public import RestartedCG.GenericCoreRecovery
public import ProofProject.RestartFourFixedSheetReturn
public import ProofProject.GeneralMomentGramInverse

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject

theorem bareCoreReconstructionIdentity : BareCoreReconstructionIdentity := by
  intro s hs ξ D DPlus H a U c Δ v w wPlus hξ hD hDPlus hc hDne hv hProduct
  classical
  let ν : ℝ := (∑ j, v j)⁻¹
  let Y (i : Fin (s+2)) := w i * D.eval (ξ i)^2 / ν
  let aPlus := a + U * Δ.eval a / c
  let dd := corePolynomialDividedDifference Δ a
  have hsp : 0 < s := by omega
  obtain ⟨hν, hMass, hPos, hFirst, hOrth, hEnergy, _, hPosPlus, hFirstPlus,
    hOrthPlus, hEnergyPlus⟩ :=
    genericCoreRecovery s ξ D DPlus H a U c hξ hD hDPlus hc hDne hv hProduct
  change 0 < ν at hν
  change (∑ i, w i * D.eval (ξ i)^2) = ν at hEnergy
  change ∀ t : ℝ[X], t.natDegree < s → (∑ i, w i * D.eval (ξ i) * t.eval (ξ i)) = 0 at hOrth
  change ∀ t : ℝ[X], t.natDegree < s → (∑ i, Y i * DPlus.eval (ξ i) * t.eval (ξ i)) = 0 at hOrthPlus
  have hGram (y : Fin (s+2) → ℝ) (h : ∀ i, 0 < y i) :
      (finiteMomentGram s ξ y).det ≠ 0 :=
    finiteMomentGram_det_ne_zero_of_positive_subsystem ξ y (Fin.castAdd 2)
      (hξ.comp (Fin.castAdd_injective s 2)) (fun i ↦ (h i).le) (fun j ↦ h _)
  have hG : (finiteMomentGram s ξ w).det ≠ 0 := hGram w hPos
  have hGY : (finiteMomentGram s ξ Y).det ≠ 0 := hGram Y hPosPlus
  have hP : canonicalMonicPolynomial s ξ w = D := by
    apply (eq_canonicalMonicPolynomial_of_monic_orthogonal hsp hG hD ?_).symm
    intro j
    simpa only [eval_X, eval_pow] using hOrth (X ^ (j : ℕ)) (by rw [natDegree_X_pow]; exact j.isLt)
  have hEnergyEq : canonicalMonicEnergy s ξ w = ν := by
    rw [canonicalMonicEnergy, hP]
    exact hEnergy
  have hY : wPlus = Y := by
    funext i
    change generalMonicSquaredWeightMap s ξ w i = Y i
    rw [generalMonicSquaredWeightMap, hP, hEnergyEq]
  have hGPlus : (finiteMomentGram s ξ wPlus).det ≠ 0 := hY.symm ▸ hGY
  have hPPlus : canonicalMonicPolynomial s ξ wPlus = DPlus := by
    rw [hY]
    apply (eq_canonicalMonicPolynomial_of_monic_orthogonal hsp hGY hDPlus ?_).symm
    intro j
    simpa only [eval_X, eval_pow] using hOrthPlus (X ^ (j : ℕ)) (by rw [natDegree_X_pow]; exact j.isLt)
  let aActual := bareCoreRecoveryRoot s ξ w
  have hA : aActual = -(genericCoreNumerator s ξ w D).coeff 0 / ν := by
    dsimp only [aActual]
    rw [bareCoreNumeratorRootIdentity s ξ w hξ, hP, hEnergyEq]
  have hRoot : aActual = a := by
    have ⟨_, hNum⟩ := genericCoreNumerator_identity s ξ w D hsp hξ hD (hEnergy.symm ▸ hν) hOrth
    let i : Fin (s+2) := ⟨0, by omega⟩
    have h₁ := hNum i
    change w i * D.eval (ξ i) =
      (∑ j, w j * D.eval (ξ j)^2) *
      (ξ i - (-((genericCoreNumerator s ξ w D).coeff 0) / (∑ j, w j * D.eval (ξ j)^2))) /
        Δ.derivative.eval (ξ i) at h₁
    rw [hEnergy, ← hA] at h₁
    have hΔ' : Δ.derivative.eval (ξ i) ≠ 0 := by
      have h := Lagrange.nodalWeight_ne_zero (s := Finset.univ) (v := ξ) hξ.injOn (Finset.mem_univ i)
      rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i)] at h
      intro hz
      exact h (by rw [show (Lagrange.nodal Finset.univ ξ).derivative.eval (ξ i) = 0 from hz, inv_zero])
    have hEq : ν * (ξ i - aActual) / Δ.derivative.eval (ξ i) =
        ν * (ξ i - a) / Δ.derivative.eval (ξ i) := h₁.symm.trans (hFirst i)
    have hSub := mul_left_cancel₀ hν.ne' ((div_left_inj' hΔ').mp hEq)
    linarith only [hSub]
  refine ⟨hMass, hPos, hG, hGPlus, hP, hPPlus, ?_⟩
  have hdd : (X - C a) * dd = Δ - C (Δ.eval a) := by
    apply eq_sub_iff_add_eq.mpr
    have h := modByMonic_add_div Δ (X - C a)
    rw [modByMonic_X_sub_C_eq_C_eval] at h
    exact (add_comm _ _).trans h
  let F := (X - C a) * D * DPlus
  let Q₀ := (X - C a) * H + C U
  let R₀ := C c * (X - C aPlus)
  have hShift : c * (aPlus - a) = U * Δ.eval a := by
    dsimp only [aPlus]
    field_simp [hc.ne']
    ring
  have hR₀ : R₀ = (X - C a) * C c - C (U * Δ.eval a) := by
    rw [← hShift, map_mul, map_sub]
    dsimp only [R₀]
    ring
  have hProd : D * DPlus = C c + Δ * H + C U * dd := hProduct
  have hDecomp : F = Δ * Q₀ + R₀ := by
    dsimp only [F, Q₀]
    rw [mul_assoc, hProd, hR₀, mul_add, mul_add]
    calc
      _ = (X - C a) * C c + (X - C a) * (Δ * H) + C U * ((X - C a) * dd) := by ring
      _ = _ := by rw [hdd, map_mul]; ring
  have hΔdeg : IsMonicOfDegree Δ (s+2) := ⟨by simp [Δ], Lagrange.nodal_monic⟩
  have hRdeg : R₀.degree < Δ.degree := by
    rw [degree_eq_natDegree hΔdeg.monic.ne_zero, hΔdeg.natDegree_eq]
    have hRdegreeNat : R₀.natDegree ≤ 1 := by
      dsimp only [R₀]
      exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_sub_C])
    exact degree_le_natDegree.trans_lt (by exact_mod_cast (show R₀.natDegree < s+2 by omega))
  have hQR : F /ₘ Δ = Q₀ ∧ F %ₘ Δ = R₀ :=
    div_modByMonic_unique Q₀ R₀ hΔdeg.monic ⟨by rw [hDecomp]; ring, hRdeg⟩
  have hH : Q₀ /ₘ (X-C a) = H := by
    refine (div_modByMonic_unique H (C U) (monic_X_sub_C a) ⟨?_, ?_⟩).1
    · dsimp only [Q₀]
      ring
    · exact degree_C_le.trans_lt (by rw [degree_X_sub_C]; norm_num)
  change (aActual, twoRestartPhaseFactorCoordinates (by omega : 2 ≤ s) Δ aActual
      (canonicalMonicPolynomial s ξ w) (canonicalMonicPolynomial s ξ wPlus)) = _
  rw [hRoot, hP, hPPlus]
  refine Prod.ext rfl ?_
  funext j
  simp only [twoRestartPhaseFactorCoordinates, bareCoreFactorState]
  split_ifs with hzero hone
  · change (F /ₘ Δ).eval a = U
    rw [hQR.1]
    simp [Q₀]
  · change (F %ₘ Δ).coeff 1 = c
    rw [hQR.2]
    simp [R₀, mul_sub]
  · change (F /ₘ Δ /ₘ (X-C a)).coeff (j.1-2) = H.coeff (j.1-2)
    rw [hQR.1, hH]

end RestartedCG
