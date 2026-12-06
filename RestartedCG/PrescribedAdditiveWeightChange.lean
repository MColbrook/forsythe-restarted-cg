module

public import RestartedCG.PrescribedAdditiveWeightChangeStatement
public import RestartedCG.PrescribedMassDifferential
public import RestartedCG.QuarticExampleConcreteWeightSpectralNorms

@[expose] public section


namespace ForsytheCG

open ProofProject

set_option maxHeartbeats 4000000 in
theorem prescribedAdditiveWeightChange : PrescribedAdditiveWeightChange := by
  intro hb d hd q hq L M e hRows hKer
  obtain ⟨hA,hN,hE⟩ := hRows
  have hI : Function.Injective M := by
    intro x y hxy
    let w := x-y
    have hW : M w = 0 := by simp only [w,map_sub,hxy,sub_self]
    have hA' : w 0 = 0 := by exact (hA w).symm.trans (congrFun hW 0)
    have hE' (i : Fin 2) : w (Fin.natAdd 5 i) = 0 := by rw [← hE w i,hW]; rfl
    have hB : prescribedKwt d q (d.alpha q) (fun i : Fin 4 ↦ w (i.succ.castAdd 2)) = 0 := by
      funext j
      have h := hN w j
      rw [hW,hA',zero_mul,add_zero] at h
      exact h.symm
    have hB' := hKer _ hB
    have hZero : w = 0 := by
      funext i
      fin_cases i
      · exact hA'
      · exact congrFun hB' (0:Fin 4)
      · exact congrFun hB' (1:Fin 4)
      · exact congrFun hB' (2:Fin 4)
      · exact congrFun hB' (3:Fin 4)
      · exact hE' 0
      · exact hE' 1
    exact sub_eq_zero.mp hZero
  have hAmp := (hd.2.2.2.2.2.1 q hq).2.2.2.2.2.2.2.2.2.2
  have h₀ : d.amplitude q 0 ≠ 0 := (lt_trans (by positivity) hAmp.1).ne'
  have h₁ : d.amplitude q 1 ≠ 0 := (lt_trans (by norm_num) hAmp.2.1).ne'
  have hInv := prescribedMassDifferential_exact.2.2.1 (d.amplitude q) h₀ h₁
  have hL : L = M*prescribedMassDifferential (d.amplitude q) := by
    change L = (L*prescribedMassDifferential (fun i ↦ (d.amplitude q i)⁻¹))*
      prescribedMassDifferential (d.amplitude q)
    rw [mul_assoc,hInv,mul_one]
  refine ⟨?_,?_⟩
  · intro x y hxy
    rw [hL] at hxy
    have hh := hI hxy
    have hx := congrArg (prescribedMassDifferential (fun i ↦ (d.amplitude q i)⁻¹)) hh
    change ((prescribedMassDifferential (fun i ↦ (d.amplitude q i)⁻¹))*
      prescribedMassDifferential (d.amplitude q)) x =
      ((prescribedMassDifferential (fun i ↦ (d.amplitude q i)⁻¹))*
      prescribedMassDifferential (d.amplitude q)) y at hx
    simpa only [hInv,ContinuousLinearMap.one_apply] using hx
  · let Le := e.toContinuousLinearMap.comp (M.comp e.symm.toContinuousLinearMap)
    have hNorm := (prescribedConcreteWeightSpectralNorms hb hd q hq).2.2 Le
      (fun x ↦ hA (e.symm x)) (fun x j ↦ hN (e.symm x) j) (fun x i ↦ hE (e.symm x) i)
    intro x
    exact Le.le_of_opNorm_le hNorm.le x

end ForsytheCG
