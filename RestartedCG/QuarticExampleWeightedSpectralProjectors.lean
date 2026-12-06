module

public import RestartedCG.QuarticExampleWeightedSpectralProjectorsStatement
public import RestartedCG.QuarticExampleWeightedSpectralBasis
public import RestartedCG.QuarticExampleProjector
public import RestartedCG.QuarticExampleFourier

@[expose] public section


open scoped BigOperators

namespace ForsytheCG

open ProofProject

private theorem list_product_eigenvector
    (l : List ((PrescribedComplexState →L[ℂ] PrescribedComplexState) × ℂ))
    (x : PrescribedComplexState) (h : ∀ f ∈ l, f.1 x = f.2 • x) :
    (l.map Prod.fst).prod x = (l.map Prod.snd).prod • x := by
  induction l with
  | nil => simp
  | cons f l ih =>
    have hf := h f (List.mem_cons_self)
    have hl (g) (hg : g ∈ l) := h g (List.mem_cons_of_mem _ hg)
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp,
      ih hl, map_smul, hf, smul_smul, mul_comm]

set_option maxHeartbeats 800000 in
theorem prescribedWeightedSpectralProjectors : PrescribedWeightedSpectralProjectors := by
  classical
  intro d hd L J
  dsimp only
  intro hConj hCoord hJ
  let lam := fourierSpectrumValue d.omegaStar
  let P := prescribedPolynomialProjector d.omegaStar J
  obtain ⟨b, hEigen, hVisible⟩ := prescribedWeightedSpectralBasis d hd L J hConj hCoord
  let ell (i : Fin 7) := (b.coord i).toContinuousLinearMap
  have hGap (i j : Fin 7) (hij : i ≠ j) : lam i - lam j ≠ 0 := by
    have h := (prescribedFourierSpectrumBounds d hd).2.1 i j hij
    change 1 ≤ ‖lam i - lam j‖ at h
    intro hZero
    norm_num [hZero] at h
  have hCoordinate (i j : Fin 7) : ell i (b j) = if i = j then 1 else 0 := by
    simp only [ell, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, eq_comm]
  have hPBasis (i j : Fin 7) : P i (b j) = if i = j then b j else 0 := by
    let Q (k : Fin 6) : PrescribedComplexState →L[ℂ] PrescribedComplexState :=
      (lam i - lam (i.succAbove k))⁻¹ •
        (J - lam (i.succAbove k) • ContinuousLinearMap.id ℂ PrescribedComplexState)
    let r (k : Fin 6) := (lam i - lam (i.succAbove k))⁻¹ * (lam j - lam (i.succAbove k))
    let l := List.ofFn fun k : Fin 6 ↦ (Q k, r k)
    have hQ (k : Fin 6) : Q k (b j) = r k • b j := by
      simp only [Q, r, smul_apply, sub_apply,
        ContinuousLinearMap.id_apply, hEigen, ← sub_smul, smul_smul, lam]
    have hEval := list_product_eigenvector l (b j) (by
      intro f hf
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hf
      exact hQ k)
    have hf : P i (b j) = (List.ofFn r).prod • b j := by
      change (List.ofFn Q).prod (b j) = _
      simp only [l, List.map_ofFn, Function.comp_def] at hEval
      exact hEval
    rw [hf]
    by_cases hij : i = j
    · subst j
      have hr (k : Fin 6) : r k = 1 := inv_mul_cancel₀ (hGap i (i.succAbove k) (Fin.ne_succAbove _ _))
      simp [hr]
    · obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hij)
      have hr : r k = 0 := by simp [r, hk]
      have hmem : 0 ∈ List.ofFn r := List.mem_ofFn.mpr ⟨k, hr⟩
      rw [List.prod_eq_zero hmem, zero_smul, if_neg hij]
  have hPi (i : Fin 7) : P i = (ell i).smulRight (b i) := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro j
    change P i (b j) = ell i (b j) • b i
    rw [hPBasis, hCoordinate]
    by_cases h : i = j <;> simp [h]
  have hAction (i : Fin 7) (x : PrescribedComplexState) : P i x = ell i x • b i := by
    rw [hPi]
    rfl
  have hSum : (∑ i, P i) = ContinuousLinearMap.id ℂ PrescribedComplexState := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro j
    simp [hPBasis]
  have hLeft (i : Fin 7) : J.comp (P i) = lam i • P i := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [ContinuousLinearMap.comp_apply, smul_apply, hAction, map_smul, hEigen]
    exact smul_comm ((ell i) x) (lam i) (b i)
  have hRight (i : Fin 7) : (P i).comp J = lam i • P i := by
    apply ContinuousLinearMap.coe_injective
    apply b.ext
    intro j
    change P i (J (b j)) = lam i • P i (b j)
    rw [hEigen, map_smul, hPBasis]
    by_cases h : i = j
    · subst j
      rfl
    · simp only [if_neg h, smul_zero]
  have hEll (i : Fin 7) (x : PrescribedComplexState) : ell i (J x) = lam i * ell i x := by
    have hh := DFunLike.congr_fun (hRight i) x
    change P i (J x) = lam i • P i x at hh
    rw [hAction, hAction, smul_smul] at hh
    exact (smul_left_injective ℂ (b.ne_zero i)) hh
  exact ⟨b, ell, hVisible, hCoordinate, hAction, hSum, hLeft, hRight, hEll,
    prescribedFourierProjectorNorm d hd PrescribedComplexState J hJ⟩

end ForsytheCG

#print axioms ForsytheCG.prescribedWeightedSpectralProjectors
