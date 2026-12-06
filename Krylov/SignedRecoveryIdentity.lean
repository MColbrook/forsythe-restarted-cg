module
public import RestartedCG.BareCoreReconstructionIdentityStatement
public import RestartedCG.GenericCoreAnalyticRecoveryStatement
public import RestartedCG.BareCoreFactorChartAnalytic
public import RestartedCG.GenericCoreNumerator
public import Krylov.MixedAnalyticPhases

/-! The core reconstruction and its inverse follow Colbrook, Stepaniants and Townsend. Signed
orthogonality gives nonsingular moment matrices for the signed masses. -/
@[expose] public section
noncomputable section
namespace ForsytheKrylov.SignedRecovery
open Polynomial ProofProject RestartedCG KrylovAnalysis
open scoped BigOperators
/-- The linear nodal numerator determines orthogonality and normalization
for any monic polynomial of the stated degree. -/
private theorem barycentric_moments {s : ℕ} (ξ w : Fin (s + 2) → ℝ)
    (hξ : Function.Injective ξ) (D : ℝ[X]) (hD : IsMonicOfDegree D s) (a ν : ℝ)
    (h : ∀ i, w i * D.eval (ξ i) = ν * (ξ i - a) /
      (Lagrange.nodal Finset.univ ξ).derivative.eval (ξ i)) :
    (∀ p : ℝ[X], p.natDegree < s → ∑ i, w i * D.eval (ξ i) * p.eval (ξ i) = 0) ∧
      (∑ i, w i * (D.eval (ξ i)) ^ 2) = ν := by
  let Δ := Lagrange.nodal Finset.univ ξ
  have hsum (p : ℝ[X]) (hp : p.natDegree ≤ s) :
      (∑ i, w i * D.eval (ξ i) * p.eval (ξ i)) = ν * ((X - C a) * p).coeff (s + 1) := by
    have hd := natDegree_mul_le (p := X - C a) (q := p)
    rw [natDegree_X_sub_C] at hd
    have hC := twoRestart_sum_eval_div_nodal_derivative_eq_topCoeff ξ hξ
      (by omega : 0 < s + 2) (R := (X - C a) * p) (by omega)
    have hC' : (∑ i, ((X - C a) * p).eval (ξ i) / Δ.derivative.eval (ξ i)) =
        ((X - C a) * p).coeff (s + 1) := hC
    rw [← hC', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [h i, eval_mul, eval_sub, eval_C, eval_X]
    ring
  constructor
  · intro p hp
    have hd := natDegree_mul_le (p := X - C a) (q := p)
    rw [natDegree_X_sub_C] at hd
    rw [hsum p hp.le, coeff_eq_zero_of_natDegree_lt (by omega), mul_zero]
  · have hprod : IsMonicOfDegree ((X - C a) * D) (s + 1) := by
      simpa only [Nat.add_comm 1 s] using (isMonicOfDegree_X_sub_one a).mul hD
    calc
      _ = ∑ i, w i * D.eval (ξ i) * D.eval (ξ i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = ν := by
        have htop : ((X - C a) * D).coeff (s + 1) = 1 := by
          rw [← hprod.natDegree_eq]
          exact hprod.leadingCoeff_eq
        rw [hsum D hD.natDegree_eq.le, htop, mul_one]

private theorem core_moments {s : ℕ} (ξ : Fin (s+2) → ℝ) (D DPlus H : ℝ[X]) (a U CPlus : ℝ)
    (hξ : Function.Injective ξ) (hD : IsMonicOfDegree D s) (hDPlus : IsMonicOfDegree DPlus s)
    (hC : 0<CPlus) (hDne : ∀ i, D.eval (ξ i)≠0)
    (hsum : 0<∑ i,genericCoreRawWeight s ξ D a i)
    (hprod : D*DPlus=bareCoreFactorProduct s ξ a U CPlus H) :
    let Δ := Lagrange.nodal Finset.univ ξ
    let v := genericCoreRawWeight s ξ D a
    let ν := (∑ i,v i)⁻¹
    let w := fun i ↦ ν*v i
    let wPlus := fun i ↦ w i*(D.eval (ξ i))^2/ν
    let aPlus := a+U*Δ.eval a/CPlus
    0<ν ∧ (∑ i,w i)=1 ∧
      (∀ i, w i*D.eval (ξ i)=ν*(ξ i-a)/Δ.derivative.eval (ξ i)) ∧
      (∀ p : ℝ[X], p.natDegree < s → ∑ i,w i*D.eval (ξ i)*p.eval (ξ i)=0) ∧
      (∑ i,w i*(D.eval (ξ i))^2)=ν ∧
      (∀ i, wPlus i*DPlus.eval (ξ i)=CPlus*(ξ i-aPlus)/Δ.derivative.eval (ξ i)) ∧
      (∀ p : ℝ[X], p.natDegree < s → ∑ i,wPlus i*DPlus.eval (ξ i)*p.eval (ξ i)=0) ∧
      (∑ i,wPlus i*(DPlus.eval (ξ i))^2)=CPlus := by
  dsimp only
  let Δ := Lagrange.nodal Finset.univ ξ
  let v := fun i ↦ (ξ i - a) / (D.eval (ξ i) * Δ.derivative.eval (ξ i))
  let ν := (∑ i, v i)⁻¹
  let w := fun i ↦ ν * v i
  let wPlus := fun i ↦ w i * (D.eval (ξ i)) ^ 2 / ν
  let aPlus := a + U * Δ.eval a / CPlus
  change 0<∑ i,v i at hsum
  have hν : 0 < ν := inv_pos.mpr hsum
  have hw : (∑ i, w i) = 1 := by
    dsimp only [w, ν]
    rw [← Finset.mul_sum, inv_mul_cancel₀ hsum.ne']
  have hΔ' (i : Fin (s + 2)) : Δ.derivative.eval (ξ i) ≠ 0 := by
    have h := Lagrange.nodalWeight_ne_zero (s := Finset.univ) (v := ξ) hξ.injOn (Finset.mem_univ i)
    rw [Lagrange.nodalWeight_eq_eval_derivative_nodal (Finset.mem_univ i)] at h
    intro hh
    change (Lagrange.nodal Finset.univ ξ).derivative.eval (ξ i) = 0 at hh
    exact h (by rw [hh, inv_zero])
  have hb (i : Fin (s + 2)) : w i * D.eval (ξ i) = ν * (ξ i - a) / Δ.derivative.eval (ξ i) := by
    dsimp only [w, v]
    field_simp [hΔ' i, hDne i]
  obtain ⟨horth, henergy⟩ := barycentric_moments ξ w hξ D hD a ν hb
  have hbPlus (i : Fin (s + 2)) : wPlus i * DPlus.eval (ξ i) = CPlus * (ξ i - aPlus) / Δ.derivative.eval (ξ i) := by
    have hz : Δ.eval (ξ i) = 0 := Lagrange.eval_nodal_at_node (Finset.mem_univ i)
    have hdd := modByMonic_add_div Δ (X - C a)
    rw [modByMonic_X_sub_C_eq_C_eval] at hdd
    have he := congrArg (fun T : ℝ[X] ↦ T.eval (ξ i)) hdd
    simp only [eval_add, eval_mul, eval_sub, eval_C, eval_X, hz] at he
    have he' : (ξ i - a) * (corePolynomialDividedDifference Δ a).eval (ξ i) = -Δ.eval a :=
      by simpa only [corePolynomialDividedDifference] using eq_neg_of_add_eq_zero_right he
    have hP := congrArg (fun T : ℝ[X] ↦ T.eval (ξ i)) hprod
    simp only [bareCoreFactorProduct,eval_mul, eval_add, eval_C] at hP
    change D.eval (ξ i) * DPlus.eval (ξ i) =
      CPlus + Δ.eval (ξ i) * H.eval (ξ i) + U * (corePolynomialDividedDifference Δ a).eval (ξ i) at hP
    rw [hz, zero_mul, add_zero] at hP
    calc
      _ = (w i * D.eval (ξ i)) * (D.eval (ξ i) * DPlus.eval (ξ i) / ν) := by dsimp only [wPlus]; ring
      _ = ((ξ i - a) * (D.eval (ξ i) * DPlus.eval (ξ i))) / Δ.derivative.eval (ξ i) := by
        rw [hb i]
        field_simp [hν.ne', hΔ' i]
      _ = _ := by
        apply congrArg (fun v : ℝ ↦ v / Δ.derivative.eval (ξ i))
        rw [hP, mul_add, mul_left_comm (ξ i - a) U, he']
        dsimp only [aPlus]
        field_simp [hC.ne']
        ring
  obtain ⟨horthPlus, henergyPlus⟩ := barycentric_moments ξ wPlus hξ DPlus hDPlus aPlus CPlus hbPlus
  exact ⟨hν,hw,hb,horth,henergy,hbPlus,horthPlus,henergyPlus⟩

/-- Reading the factor coordinates of the reconstructed signed core measure
returns precisely the input coordinates. Both factors are the canonical
orthogonal polynomials at consecutive actual signed restarts. -/
theorem core_inverse {s : ℕ} (hs : 4 ≤ s) (ξ : Fin (s+2) → ℝ) (D DPlus H : ℝ[X]) (a U c : ℝ)
    (hξ : Function.Injective ξ) (hx0 : ∀ i, ξ i≠0)
    (hD : IsMonicOfDegree D s) (hDPlus : IsMonicOfDegree DPlus s) (hc : 0<c)
    (hDne : ∀ i, D.eval (ξ i)≠0) (hv : 0<∑ i,genericCoreRawWeight s ξ D a i)
    (hSign : Signed.SameSign ξ (bareCoreReconstructedWeights s ξ a D))
    (hProduct : D*DPlus=bareCoreFactorProduct s ξ a U c H) :
    let w := bareCoreReconstructedWeights s ξ a D
    let wPlus := generalMonicSquaredWeightMap s ξ w
    (∑ i,w i)=1 ∧ (finiteMomentGram s ξ w).det≠0 ∧ (finiteMomentGram s ξ wPlus).det≠0 ∧
      canonicalMonicPolynomial s ξ w=D ∧ canonicalMonicPolynomial s ξ wPlus=DPlus ∧
      bareCoreFactorCoordinates s (by omega) ξ w=bareCoreFactorState s a U c H := by
  classical
  let Δ := Lagrange.nodal Finset.univ ξ
  let v := genericCoreRawWeight s ξ D a
  let w := bareCoreReconstructedWeights s ξ a D
  let wPlus := generalMonicSquaredWeightMap s ξ w
  let ν : ℝ := (∑ j, v j)⁻¹
  let Y (i : Fin (s+2)) := w i * D.eval (ξ i)^2 / ν
  let aPlus := a + U * Δ.eval a / c
  let dd := corePolynomialDividedDifference Δ a
  have hsp : 0 < s := by omega
  obtain ⟨hν,hMass,hFirst,hOrth,hEnergy,_,hOrthPlus,hEnergyPlus⟩ :=
    core_moments ξ D DPlus H a U c hξ hD hDPlus hc hDne hv hProduct
  change 0 < ν at hν
  change (∑ i, w i * D.eval (ξ i)^2) = ν at hEnergy
  change ∀ t : ℝ[X], t.natDegree < s → (∑ i, w i * D.eval (ξ i) * t.eval (ξ i)) = 0 at hOrth
  change ∀ t : ℝ[X], t.natDegree < s → (∑ i, Y i * DPlus.eval (ξ i) * t.eval (ξ i)) = 0 at hOrthPlus
  have hS : 0 < ν := hν
  have hSignY : Signed.SameSign ξ Y := by
    have e (i) : Y i/ξ i=(w i/ξ i)*((D.eval (ξ i))^2/ν) := by dsimp [Y]; ring
    have hfac i : 0<(D.eval (ξ i))^2/ν := div_pos (sq_pos_of_ne_zero (hDne i)) hS
    rcases hSign with h | h
    · exact Or.inl fun i ↦ (e i).symm ▸ mul_pos (h i) (hfac i)
    · exact Or.inr fun i ↦ (e i).symm ▸ mul_neg_of_neg_of_pos (h i) (hfac i)
  have hGram (y : Fin (s+2) → ℝ) (sg : Signed.SameSign ξ y) (M : ℝ[X]) (hd : IsMonicOfDegree M s)
      (ho : ∀ p : ℝ[X], p.natDegree < s → ∑ i,y i*M.eval (ξ i)*p.eval (ξ i)=0) :
      (finiteMomentGram s ξ y).det≠0 := by
    apply Mixed.gram_det_of_nondegenerate
    have card : M.natDegree<Fintype.card (Fin (s+2)) := by rw [hd.natDegree_eq,Fintype.card_fin]; omega
    have ort (R : ℝ[X]) (hR : R.natDegree<M.natDegree) := ho R (hR.trans_le hd.natDegree_eq.le)
    simpa only [hd.natDegree_eq] using Signed.gram_nondegenerate sg hx0 hξ M hd.monic card ort
  have hG := hGram w hSign D hD hOrth
  have hGY := hGram Y hSignY DPlus hDPlus hOrthPlus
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
  refine ⟨hMass,hG,hGPlus,hP,hPPlus,?_⟩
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

end ForsytheKrylov.SignedRecovery
