module

public import RestartedCG.PrescribedLiteralOperatorBundleStatement
public import RestartedCG.PrescribedPeriodicProfiles
public import RestartedCG.PrescribedActualFourierInverse
public import RestartedCG.PrescribedFourierModeAlgebra
public import RestartedCG.QuarticExampleLiteralLinearization

@[expose] public section


open MeasureTheory

namespace ForsytheCG

set_option maxHeartbeats 2600000 in
set_option synthInstance.maxHeartbeats 150000 in
theorem prescribedLiteralOperatorBundle : PrescribedLiteralOperatorBundle := by
  intro n C F c a Z X Y G z J J' hConj ha hJConj hJ hJ' hDer hJ0 hSize hJSize
  let normalizedSpace : NormedSpace ℝ ↥X := Submodule.normedSpace X
  let Ω := c.d.omegaStar
  let decoded := fun h : X ↦ periodicDecodedCoefficient periodicH1Weight (h.val.val)
  obtain ⟨profiles,E₀,E,E',ψ,ψ',hE₀,hE',hProfile,hMode,hModeBound,hψRep,hψ'Rep,
      hErep,hE'rep,hψ,hψ',hE,hE'Coeff⟩ := prescribedPeriodicProfiles n C F c a hConj
  let D := @prescribedHopfLinearization (↥X) Z inferInstance normalizedSpace
    inferInstance inferInstance E E' ψ ψ' (J 0) J' Ω
  obtain ⟨_,hZero,hD⟩ := @prescribedLiteralHopfLinearization (↥X) Z inferInstance normalizedSpace
    inferInstance inferInstance inferInstance G z c.d.qStar Ω profiles
    E E' ψ ψ' J J' hψRep hψ'Rep hErep hE'rep hDer hJ0
  obtain ⟨_,hAdd,hSmul,hOp⟩ := prescribedVectorFourierAction n C F
  have hSub (f g : Y) (k : ℤ) : F.coefficient (f-g) k = F.coefficient f k-F.coefficient g k := by
    have hNeg : F.coefficient (-g) k = -F.coefficient g k := by
      simpa only [neg_one_smul] using hSmul (-1) g k
    simp only [sub_eq_add_neg,hAdd,hNeg]
  have hZ (k : ℤ) : F.coefficient (0 : Y) k = 0 := by
    simpa only [zero_smul] using hSmul 0 ψ k
  obtain ⟨hEig,hAlgebra⟩ := prescribedFourierModeAlgebra (PeriodicComplexVector n) c hJConj
  have hAction (x : X × ℝ × ℝ) (k : ℤ) :
      F.coefficient (D x) k = augmentedFourierApply c (decoded x.1) x.2.1 x.2.2 k := by
    change F.coefficient
      (Ω • E' x.1 - prescribedL2Operator (J 0) (E x.1) - x.2.1 • prescribedL2Operator J' ψ +
        x.2.2 • ψ') k = _
    rw [hAdd,hSub,hSub,hSmul,hSmul,hSmul,hOp (J 0) c.J hJ,hOp J' c.Jprime hJ',
      hE,hE'Coeff,hψ,hψ']
    exact hAlgebra (decoded x.1) x.2.1 x.2.2 k
  obtain ⟨D₀,hDmatch,hNorm⟩ :=
    prescribedActualFourierInverse n C F c a D hConj ha hSize hJSize hAction
  have hActualZero : prescribedHopfOperator G z c.d.qStar Ω profiles 0 0 = 0 := by
    apply F.injective
    funext k
    rw [hZero,hSub,hSmul,hOp (J 0) c.J hJ,hψ',hψ,hZ,hEig k,sub_self]
  refine ⟨profiles,E₀,E,E',ψ,ψ',D₀,hE₀,hE',hProfile,hMode,hModeBound,hψRep,hψ'Rep,
    hErep,hE'rep,hψ,hψ',hE,hE'Coeff,hNorm,?_,hActualZero⟩
  rw [hDmatch]
  exact hD

end ForsytheCG

#print axioms ForsytheCG.prescribedLiteralOperatorBundle
