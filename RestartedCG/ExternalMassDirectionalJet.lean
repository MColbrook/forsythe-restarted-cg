module

public import RestartedCG.ExternalMassDirectionalJetStatement
public import Mathlib.Analysis.Calculus.Deriv.Comp

@[expose] public section


namespace RestartedCG

theorem externalMassDirectionalJet : ExternalMassDirectionalJet := by
  intro F d e hF hBasis
  let DF := fderiv ℝ F 0
  let b (j h : Fin 2) : ℝ := if h = j then 1 else 0
  have hF' : HasFDerivAt F DF 0 := hF.hasFDerivAt
  have hLine (v : Fin 2 → ℝ) : HasDerivAt (fun t : ℝ ↦ t • v) v 0 :=
    (ContinuousLinearMap.toSpanSingleton ℝ v).hasFDerivAt
  have hJet (v : Fin 2 → ℝ) : HasDerivAt (fun t : ℝ ↦ F (t • v)) (DF v) 0 := by
    have h₀ : (0 : ℝ) • v = 0 := zero_smul ℝ v
    exact (h₀.symm ▸ hF').comp_hasDerivAt 0 (hLine v)
  have hDf (j : Fin 2) : DF (b j) = d j := by
    apply HasDerivAt.unique _ (hBasis j)
    have hFun : (fun t : ℝ ↦ F (t • b j)) = fun t ↦ F (fun h ↦ if h = j then t else 0) := by
      funext t
      congr 1
      funext h
      by_cases hEq : h = j <;> simp [b,hEq]
    rw [← hFun]
    exact hJet (b j)
  have he : e = ∑ j, e j • b j := by
    funext h
    simp [b,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_ite]
  have hSum : DF e = ∑ j, e j * d j := by
    conv_lhs => rw [he]
    simp only [map_sum,map_smul,smul_eq_mul,hDf]
  have hh := hJet e
  rw [hSum] at hh
  exact hh

end RestartedCG
