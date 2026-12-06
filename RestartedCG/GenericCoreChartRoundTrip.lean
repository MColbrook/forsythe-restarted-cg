module

public import RestartedCG.GenericCoreChartRoundTripStatement
public import RestartedCG.GenericCoreForwardChart
public import RestartedCG.GenericCoreRecovery
public import RestartedCG.GenericCoreNumerator

@[expose] public section


namespace RestartedCG

open Polynomial ProofProject
open scoped BigOperators

theorem genericCoreChartRoundTrip : genericCoreChartRoundTripStatement := by
  intro s ξ D Dplus H a U Cplus
  dsimp only
  intro hs hξ hD hDplus hC hNe hPos hProduct
  let Δ := Lagrange.nodal Finset.univ ξ
  let v := genericCoreRawWeight s ξ D a
  let ν := (∑ i, v i)⁻¹
  let w := fun i ↦ ν * v i
  let wplus := fun i ↦ w i * (D.eval (ξ i)) ^ 2 / ν
  obtain ⟨hν, hsum, hwPos, hbar, horth, henergy, hsumplus, hwplusPos, hbarplus, horthplus, henergyplus⟩ :=
    genericCoreRecovery s ξ D Dplus H a U Cplus hξ hD hDplus hC hNe hPos hProduct
  change 0 < ν at hν
  change (∀ i, 0 < w i) at hwPos
  change (∀ i, 0 < wplus i) at hwplusPos
  change (∀ i, w i * D.eval (ξ i) = ν * (ξ i - a) / Δ.derivative.eval (ξ i)) at hbar
  change (∀ p : ℝ[X], p.natDegree < s → ∑ i, w i * D.eval (ξ i) * p.eval (ξ i) = 0) at horth
  change (∀ p : ℝ[X], p.natDegree < s → ∑ i, wplus i * Dplus.eval (ξ i) * p.eval (ξ i) = 0) at horthplus
  change (∑ i, w i * D.eval (ξ i) ^ 2) = ν at henergy
  change (∑ i, wplus i * Dplus.eval (ξ i) ^ 2) = Cplus at henergyplus
  have hgram (z : Fin (s + 2) → ℝ) (hz : ∀ i, 0 < z i) : (finiteMomentGram s ξ z).det ≠ 0 :=
    finiteMomentGram_det_ne_zero_of_positive_subsystem ξ z (Fin.castAdd 2)
      (hξ.comp (Fin.castAdd_injective s 2)) (fun i ↦ (hz i).le) (fun i ↦ hz _)
  have hcanon : D = canonicalMonicPolynomial s ξ w :=
    eq_canonicalMonicPolynomial_of_monic_orthogonal (by omega) (hgram w hwPos) hD (by
      intro j
      simpa only [eval_pow, eval_X] using horth (X ^ (j : ℕ)) (by simp [j.isLt]))
  have hcanonplus : Dplus = canonicalMonicPolynomial s ξ wplus :=
    eq_canonicalMonicPolynomial_of_monic_orthogonal (by omega) (hgram wplus hwplusPos) hDplus (by
      intro j
      simpa only [eval_pow, eval_X] using horthplus (X ^ (j : ℕ)) (by simp [j.isLt]))
  have hνcanon : canonicalMonicEnergy s ξ w = ν := by
    unfold canonicalMonicEnergy
    rw [← hcanon]
    exact henergy
  have hmap : generalMonicSquaredWeightMap s ξ w = wplus := by
    unfold generalMonicSquaredWeightMap
    rw [← hcanon, hνcanon]
  have hCcanon : canonicalMonicEnergy s ξ wplus = Cplus := by
    unfold canonicalMonicEnergy
    rw [← hcanonplus]
    exact henergyplus
  let N := genericCoreNumerator s ξ w D
  let atN := -N.coeff 0 / ν
  have hnform : N = C ν * (X - C atN) := by
    have hν' : 0 < ∑ i, w i * (D.eval (ξ i)) ^ 2 := by rw [henergy]; exact hν
    have h := (genericCoreNumerator_identity s ξ w D (by omega) hξ hD hν' horth).1
    change N = C (∑ i, w i * (D.eval (ξ i)) ^ 2) *
      (X - C (-N.coeff 0 / (∑ i, w i * (D.eval (ξ i)) ^ 2))) at h
    rwa [henergy] at h
  let i : Fin (s + 2) := 0
  have hevalN : N.eval (ξ i) = w i * D.eval (ξ i) * Δ.derivative.eval (ξ i) :=
    Lagrange.eval_interpolate_at_node _ hξ.injOn (Finset.mem_univ i)
  have hnode : Δ.derivative.eval (ξ i) ≠ 0 := by
    have h := Lagrange.nodalWeight_ne_zero (s := Finset.univ) (v := ξ) hξ.injOn (Finset.mem_univ i)
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i)] at h
    intro hh
    change (Lagrange.nodal Finset.univ ξ).derivative.eval (ξ i) = 0 at hh
    rw [hh, inv_zero] at h
    exact h rfl
  have hata : atN = a := by
    have h := hevalN
    rw [hnform, eval_mul, eval_sub, eval_C, eval_X, eval_C, hbar i] at h
    change ν * (ξ i - atN) = ν * (ξ i - a) / Δ.derivative.eval (ξ i) *
      Δ.derivative.eval (ξ i) at h
    rw [div_mul_cancel₀ _ hnode] at h
    have hh := mul_left_cancel₀ hν.ne' h
    linarith
  have hRecovery : -(coreNodalResiduePolynomial s ξ (fun i ↦ w i * D.eval (ξ i))).eval 0 / ν = a := by
    rw [coreNodalResiduePolynomial_eq s ξ w D hξ]
    change -N.eval 0 / ν = a
    simpa only [atN, coeff_zero_eq_eval_zero] using hata
  let F := (X - C a) * D * Dplus
  let Q := (X - C a) * H + C U
  let aplus := a + U * Δ.eval a / Cplus
  let R := C Cplus * (X - C aplus)
  have hΔ : IsMonicOfDegree Δ (s + 2) := ⟨by simp [Δ], Lagrange.nodal_monic⟩
  have hdd : (X - C a) * corePolynomialDividedDifference Δ a = Δ - C (Δ.eval a) := by
    have h := modByMonic_add_div Δ (X - C a)
    rw [modByMonic_X_sub_C_eq_C_eval] at h
    apply eq_sub_iff_add_eq.mpr
    exact (add_comm _ _).trans h
  have hl : R = (X - C a) * C Cplus - C U * C (Δ.eval a) := by
    have hsa : Cplus * (aplus - a) = U * Δ.eval a := by
      dsimp only [aplus]
      field_simp [hC.ne'] <;> ring
    rw [← C_mul, ← hsa, C_mul, C_sub]
    dsimp only [R]
    ring
  have hQ : F /ₘ Δ = Q := by
    apply (div_modByMonic_unique Q R hΔ.monic ?_).1
    constructor
    · rw [hl]
      dsimp only [Q, F]
      rw [mul_assoc (X - C a) D Dplus, hProduct]
      calc
        _ = (X - C a) * (C Cplus + Δ * H) + C U * (Δ - C (Δ.eval a)) := by ring
        _ = _ := by rw [← hdd]; ring
    · have hR : R.natDegree ≤ 1 := by
        dsimp only [R]
        exact natDegree_mul_le.trans (by rw [natDegree_C, zero_add, natDegree_X_sub_C])
      have hmono := degree_eq_natDegree hΔ.monic.ne_zero
      rw [hmono, hΔ.natDegree_eq]
      exact degree_le_natDegree.trans_lt (by exact_mod_cast hR.trans_lt (by omega : 1 < s + 2))
  have hU : Q.eval a = U := by simp [Q]
  have hH : Q /ₘ (X - C a) = H := by
    apply (div_modByMonic_unique H (C U) (monic_X_sub_C _) ?_).1
    refine ⟨?_, ?_⟩
    · dsimp only [Q]
      rw [add_comm]
    · exact (degree_C_le).trans_lt (by rw [degree_X_sub_C]; norm_num)
  change genericCoreForwardChart s ξ w = _
  unfold genericCoreForwardChart
  dsimp only
  rw [hmap, ← hcanon, ← hcanonplus, hνcanon, hCcanon]
  change ((-(coreNodalResiduePolynomial s ξ (fun i ↦ w i * D.eval (ξ i))).eval 0 / ν), _, _, _) = _
  rw [hRecovery]
  change (a, (F /ₘ Δ).eval a, Cplus, fun j : Fin (s - 2) ↦ (F /ₘ Δ /ₘ (X - C a)).coeff j) = _
  rw [hQ, hU, hH]

end RestartedCG

#print axioms RestartedCG.genericCoreChartRoundTrip
