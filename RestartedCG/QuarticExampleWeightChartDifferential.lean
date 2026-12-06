module

public import RestartedCG.QuarticExampleWeightChartDifferentialStatement

@[expose] public section


namespace ForsytheCG

theorem prescribedWeightChartDifferential : PrescribedWeightChartDifferential := by
  intro X Y Z _ _ _ _ _ _ _ _ _ K a n e K' N hN hK
  let A := ContinuousLinearMap.fst ℝ ℝ (X × Z)
  let S := ContinuousLinearMap.snd ℝ ℝ (X × Z)
  let B := (ContinuousLinearMap.fst ℝ X Z).comp S
  let C := (ContinuousLinearMap.snd ℝ X Z).comp S
  let v := K' n
  let M := (K a).comp B + A.smulRight v
  let D := A.prod (M.prod C)
  have hD (p : ℝ × X × Z) : D p = (p.1, K a p.2.1 + p.1 • v, p.2.2) := rfl
  have hKfun : ⇑(K a) = ⇑N :=
    congrArg (fun L : X →L[ℝ] Y ↦ (L : X → Y)) hN.symm
  have hDeriv : HasFDerivAt (fun p : ℝ × X × Z ↦ (p.1, K p.1 p.2.1, p.2.2))
      D (a, n, e) := by
    have hKA : HasDerivAt K K' (A (a, n, e)) := hK
    have hKcomp := hKA.hasFDerivAt.comp (a, n, e) A.hasFDerivAt
    have hMid := hKcomp.clm_apply (B.hasFDerivAt (x := (a, n, e)))
    have hProd := (A.hasFDerivAt (x := (a, n, e))).prodMk
      (hMid.prodMk (C.hasFDerivAt (x := (a, n, e))))
    have hMidEq :
        ((K ∘ ⇑A) (a, n, e)).comp B +
          ((ContinuousLinearMap.toSpanSingleton ℝ K').comp A).flip (B (a, n, e)) = M := by
      apply ContinuousLinearMap.ext
      intro p
      rfl
    rw [hMidEq] at hProd
    exact hProd
  let inv (p : ℝ × Y × Z) : ℝ × X × Z :=
    (p.1, N.symm (p.2.1 - p.1 • v), p.2.2)
  have hLeft : Function.LeftInverse inv D := by
    intro p
    rw [hD]
    simp [inv, hKfun]
  have hRight : Function.RightInverse inv D := by
    intro p
    rw [hD]
    simp [inv, hKfun]
  let L := ContinuousLinearEquiv.ofBijective D
    (LinearMap.ker_eq_bot.mpr hLeft.injective) (LinearMap.range_eq_top.mpr hRight.surjective)
  refine ⟨L, hDeriv, fun da dn de ↦ hD (da, dn, de), ?_⟩
  intro da dv de
  apply L.injective
  exact (L.apply_symm_apply _).trans (hRight _).symm

end ForsytheCG

#print axioms ForsytheCG.prescribedWeightChartDifferential
