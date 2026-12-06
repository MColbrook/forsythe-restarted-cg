module

public import ProofProject.SixNodeSignedEndpointMovingNormalRegularJets

@[expose] public section


/-!
# Pure opposite-normal derivatives of the nested collision packs

The canonical lower and upper nested coordinate permutations send their
last active input direction to the corresponding pure opposite-normal
direction in the moving-normal target chart.
-/

namespace ProofProject

noncomputable section

/-- The lower nested coordinate permutation is globally smooth. -/
theorem contDiff_sixNodeSignedEndpointLowerNestedPack :
    ContDiff ℝ ⊤ sixNodeSignedEndpointLowerNestedPack := by
  have hamp : ContDiff ℝ ⊤
      (fun p : SixNodeSignedEndpointNestedCollisionPoint ↦
        (p.1.1.1.1, p.1.1.2)) := by
    fun_prop
  have henergy : ContDiff ℝ ⊤
      (fun p : SixNodeSignedEndpointNestedCollisionPoint ↦
        p.1.1.1.2) := by
    fun_prop
  let n₀ : SixNodeSignedEndpointNestedCollisionPoint →
      (Fin 2 → ℝ) := fun p ↦ Pi.single 0 p.2
  let n₁ : SixNodeSignedEndpointNestedCollisionPoint →
      (Fin 2 → ℝ) := fun p ↦ Pi.single 1 p.1.2
  have hn₀ : ContDiff ℝ ⊤ n₀ := by
    exact (ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
      (by fun_prop)
  have hn₁ : ContDiff ℝ ⊤ n₁ := by
    exact (ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
      (by fun_prop)
  have hnormal : ContDiff ℝ ⊤
      (fun p : SixNodeSignedEndpointNestedCollisionPoint ↦
        ![p.2, p.1.2]) := by
    have heq : (fun p : SixNodeSignedEndpointNestedCollisionPoint ↦
        ![p.2, p.1.2]) = n₀ + n₁ := by
      funext p i
      fin_cases i <;> simp [n₀, n₁, Pi.single_apply]
    rw [heq]
    exact hn₀.add hn₁
  exact hamp.prodMk (henergy.prodMk hnormal)

/-- The reflected upper nested coordinate permutation is globally smooth. -/
theorem contDiff_sixNodeSignedEndpointUpperNestedPack :
    ContDiff ℝ ⊤ sixNodeSignedEndpointUpperNestedPack := by
  have hamp : ContDiff ℝ ⊤
      (fun p : SixNodeSignedEndpointNestedCollisionPoint ↦
        (p.1.1.2, p.1.1.1.1)) := by
    fun_prop
  have henergy : ContDiff ℝ ⊤
      (fun p : SixNodeSignedEndpointNestedCollisionPoint ↦
        p.1.1.1.2) := by
    fun_prop
  let n₀ : SixNodeSignedEndpointNestedCollisionPoint →
      (Fin 2 → ℝ) := fun p ↦ Pi.single 0 p.1.2
  let n₁ : SixNodeSignedEndpointNestedCollisionPoint →
      (Fin 2 → ℝ) := fun p ↦ Pi.single 1 p.2
  have hn₀ : ContDiff ℝ ⊤ n₀ := by
    exact (ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 0).contDiff.comp
      (by fun_prop)
  have hn₁ : ContDiff ℝ ⊤ n₁ := by
    exact (ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 1).contDiff.comp
      (by fun_prop)
  have hnormal : ContDiff ℝ ⊤
      (fun p : SixNodeSignedEndpointNestedCollisionPoint ↦
        ![p.1.2, p.2]) := by
    have heq : (fun p : SixNodeSignedEndpointNestedCollisionPoint ↦
        ![p.1.2, p.2]) = n₀ + n₁ := by
      funext p i
      fin_cases i <;> simp [n₀, n₁, Pi.single_apply]
    rw [heq]
    exact hn₀.add hn₁
  exact hamp.prodMk (henergy.prodMk hnormal)

/-- The last nested coordinate is the lower primary normal. -/
theorem fderiv_sixNodeSignedEndpointLowerNestedPack_apply_primary
    (p : SixNodeSignedEndpointNestedCollisionPoint) :
    (fderiv ℝ sixNodeSignedEndpointLowerNestedPack p) (0, 1) =
      (((0, 0), (0, ![1, 0])) :
        SixNodeSignedEndpointParameterizedTarget) := by
  have hp1 : HasFDerivAt
      (fun q : SixNodeSignedEndpointNestedCollisionPoint ↦ q.1) _ p :=
    hasFDerivAt_fst (𝕜 := ℝ)
  have hp11 := hp1.fst
  have hp111 := hp11.fst
  have hx := hp111.fst
  have hH := hp111.snd
  have hy := hp11.snd
  have hs := hp1.snd
  have hz : HasFDerivAt
      (fun q : SixNodeSignedEndpointNestedCollisionPoint ↦ q.2) _ p :=
    hasFDerivAt_snd (𝕜 := ℝ)
  let singleZero := ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 0
  let singleOne := ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 1
  have hn0 : HasFDerivAt
      (fun q : SixNodeSignedEndpointNestedCollisionPoint ↦
        Pi.single 0 q.2)
        (_ : SixNodeSignedEndpointNestedCollisionPoint →L[ℝ]
          (Fin 2 → ℝ)) p := singleZero.hasFDerivAt.comp p hz
  have hn1 : HasFDerivAt
      (fun q : SixNodeSignedEndpointNestedCollisionPoint ↦
        Pi.single 1 q.1.2)
        (_ : SixNodeSignedEndpointNestedCollisionPoint →L[ℝ]
          (Fin 2 → ℝ)) p := singleOne.hasFDerivAt.comp p hs
  have hn : HasFDerivAt
      (fun q : SixNodeSignedEndpointNestedCollisionPoint ↦
        ![q.2, q.1.2])
      ((singleZero.comp (ContinuousLinearMap.snd ℝ
          ((SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ) ℝ)) +
        (singleOne.comp
          ((ContinuousLinearMap.snd ℝ
            (SixNodeSignedEndpointNestedRemainder × ℝ) ℝ).comp
            (ContinuousLinearMap.fst ℝ
              ((SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ) ℝ)))) p := by
    have hfun : (fun q : SixNodeSignedEndpointNestedCollisionPoint ↦
        ![q.2, q.1.2]) =
        (fun q ↦ Pi.single 0 q.2) +
          (fun q ↦ Pi.single 1 q.1.2) := by
      funext q i
      fin_cases i <;> simp [Pi.single_apply]
    rw [hfun]
    exact hn0.add hn1
  have hall := (hx.prodMk hy).prodMk (hH.prodMk hn)
  have heq : sixNodeSignedEndpointLowerNestedPack =
      fun q ↦ ((q.1.1.1.1, q.1.1.2),
        (q.1.1.1.2, ![q.2, q.1.2])) := by rfl
  rw [heq, hall.fderiv]
  simp [singleZero, singleOne]
  funext i
  fin_cases i <;> simp

/-- The reflected upper last coordinate is the upper primary normal. -/
theorem fderiv_sixNodeSignedEndpointUpperNestedPack_apply_primary
    (p : SixNodeSignedEndpointNestedCollisionPoint) :
    (fderiv ℝ sixNodeSignedEndpointUpperNestedPack p) (0, 1) =
      (((0, 0), (0, ![0, 1])) :
        SixNodeSignedEndpointParameterizedTarget) := by
  have hp1 : HasFDerivAt
      (fun q : SixNodeSignedEndpointNestedCollisionPoint ↦ q.1) _ p :=
    hasFDerivAt_fst (𝕜 := ℝ)
  have hp11 := hp1.fst
  have hp111 := hp11.fst
  have hx := hp111.fst
  have hH := hp111.snd
  have hy := hp11.snd
  have hs := hp1.snd
  have hz : HasFDerivAt
      (fun q : SixNodeSignedEndpointNestedCollisionPoint ↦ q.2) _ p :=
    hasFDerivAt_snd (𝕜 := ℝ)
  let singleZero := ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 0
  let singleOne := ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 1
  have hn0 : HasFDerivAt
      (fun q : SixNodeSignedEndpointNestedCollisionPoint ↦
        Pi.single 0 q.1.2)
        (_ : SixNodeSignedEndpointNestedCollisionPoint →L[ℝ]
          (Fin 2 → ℝ)) p := singleZero.hasFDerivAt.comp p hs
  have hn1 : HasFDerivAt
      (fun q : SixNodeSignedEndpointNestedCollisionPoint ↦
        Pi.single 1 q.2)
        (_ : SixNodeSignedEndpointNestedCollisionPoint →L[ℝ]
          (Fin 2 → ℝ)) p := singleOne.hasFDerivAt.comp p hz
  have hn : HasFDerivAt
      (fun q : SixNodeSignedEndpointNestedCollisionPoint ↦
        ![q.1.2, q.2])
      ((singleZero.comp
          ((ContinuousLinearMap.snd ℝ
            (SixNodeSignedEndpointNestedRemainder × ℝ) ℝ).comp
            (ContinuousLinearMap.fst ℝ
              ((SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ) ℝ))) +
        (singleOne.comp (ContinuousLinearMap.snd ℝ
          ((SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ) ℝ))) p := by
    have hfun : (fun q : SixNodeSignedEndpointNestedCollisionPoint ↦
        ![q.1.2, q.2]) =
        (fun q ↦ Pi.single 0 q.1.2) +
          (fun q ↦ Pi.single 1 q.2) := by
      funext q i
      fin_cases i <;> simp [Pi.single_apply]
    rw [hfun]
    exact hn0.add hn1
  have hall := (hy.prodMk hx).prodMk (hH.prodMk hn)
  have heq : sixNodeSignedEndpointUpperNestedPack =
      fun q ↦ ((q.1.1.2, q.1.1.1.1),
        (q.1.1.1.2, ![q.1.2, q.2])) := by rfl
  rw [heq, hall.fderiv]
  simp [singleZero, singleOne]
  funext i
  fin_cases i <;> simp

/-- Chain-rule form identifying the lower collision principal with the
target-chart pure lower-normal derivative. -/
theorem fderiv_comp_sixNodeSignedEndpointLowerNestedPack_apply_primary
    (q : SixNodeSignedEndpointParameterizedTarget → ℝ)
    (p : SixNodeSignedEndpointNestedCollisionPoint)
    (hq : DifferentiableAt ℝ q
      (sixNodeSignedEndpointLowerNestedPack p)) :
    (fderiv ℝ (fun r ↦ q (sixNodeSignedEndpointLowerNestedPack r)) p)
        (0, 1) =
      (fderiv ℝ q (sixNodeSignedEndpointLowerNestedPack p))
        (((0, 0), (0, ![1, 0])) :
          SixNodeSignedEndpointParameterizedTarget) := by
  change (fderiv ℝ (q ∘ sixNodeSignedEndpointLowerNestedPack) p)
      (0, 1) = _
  rw [fderiv_comp p hq
    (contDiff_sixNodeSignedEndpointLowerNestedPack.contDiffAt.differentiableAt
      (by simp))]
  change (fderiv ℝ q (sixNodeSignedEndpointLowerNestedPack p))
      ((fderiv ℝ sixNodeSignedEndpointLowerNestedPack p) (0, 1)) = _
  rw [fderiv_sixNodeSignedEndpointLowerNestedPack_apply_primary]

/-- Reflected upper chain-rule form. -/
theorem fderiv_comp_sixNodeSignedEndpointUpperNestedPack_apply_primary
    (q : SixNodeSignedEndpointParameterizedTarget → ℝ)
    (p : SixNodeSignedEndpointNestedCollisionPoint)
    (hq : DifferentiableAt ℝ q
      (sixNodeSignedEndpointUpperNestedPack p)) :
    (fderiv ℝ (fun r ↦ q (sixNodeSignedEndpointUpperNestedPack r)) p)
        (0, 1) =
      (fderiv ℝ q (sixNodeSignedEndpointUpperNestedPack p))
        (((0, 0), (0, ![0, 1])) :
          SixNodeSignedEndpointParameterizedTarget) := by
  change (fderiv ℝ (q ∘ sixNodeSignedEndpointUpperNestedPack) p)
      (0, 1) = _
  rw [fderiv_comp p hq
    (contDiff_sixNodeSignedEndpointUpperNestedPack.contDiffAt.differentiableAt
      (by simp))]
  change (fderiv ℝ q (sixNodeSignedEndpointUpperNestedPack p))
      ((fderiv ℝ sixNodeSignedEndpointUpperNestedPack p) (0, 1)) = _
  rw [fderiv_sixNodeSignedEndpointUpperNestedPack_apply_primary]

/-- The lower nested pack sends its opposite-normal direction to target
normal direction `![0,1]`. -/
theorem fderiv_sixNodeSignedEndpointLowerNestedPack_resetPrimary_apply_opposite
    (p : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ) :
    (fderiv ℝ
      (fun q : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
        sixNodeSignedEndpointLowerNestedPack (q, 0)) p) (0, 1) =
      (((0, 0), (0, ![0, 1])) :
        SixNodeSignedEndpointParameterizedTarget) := by
  have hp1 : HasFDerivAt (fun q :
      (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ q.1) _ p :=
    (hasFDerivAt_fst (𝕜 := ℝ))
  have hp11 : HasFDerivAt (fun q :
      (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ q.1.1) _ p :=
    hp1.fst
  have hx : HasFDerivAt (fun q :
      (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ q.1.1.1) _ p :=
    hp11.fst
  have hH : HasFDerivAt (fun q :
      (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ q.1.1.2) _ p :=
    hp11.snd
  have hy : HasFDerivAt (fun q :
      (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ q.1.2) _ p :=
    hp1.snd
  have hs : HasFDerivAt (fun q :
      (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ q.2) _ p :=
    (hasFDerivAt_snd (𝕜 := ℝ))
  let singleOne := ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 1
  have hn : HasFDerivAt (fun q :
      (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ ![0, q.2])
      (singleOne.comp (ContinuousLinearMap.snd ℝ
        (SixNodeSignedEndpointNestedRemainder × ℝ) ℝ)) p := by
    have h := singleOne.hasFDerivAt.comp p hs
    have hfun : (fun q :
        (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ ![0, q.2]) =
        singleOne ∘ (fun q ↦ q.2) := by
      funext q i
      fin_cases i <;> simp [singleOne]
    rw [hfun]
    exact h
  have hall := (hx.prodMk hy).prodMk (hH.prodMk hn)
  have heq : (fun q :
      (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
        sixNodeSignedEndpointLowerNestedPack (q, 0)) =
      fun q ↦ ((q.1.1.1, q.1.2), (q.1.1.2, ![0, q.2])) := by
    rfl
  rw [heq, hall.fderiv]
  simp [singleOne]
  funext i
  fin_cases i <;> simp

/-- The reflected upper nested pack sends its opposite-normal direction to
target normal direction `![1,0]`. -/
theorem fderiv_sixNodeSignedEndpointUpperNestedPack_resetPrimary_apply_opposite
    (p : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ) :
    (fderiv ℝ
      (fun q : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
        sixNodeSignedEndpointUpperNestedPack (q, 0)) p) (0, 1) =
      (((0, 0), (0, ![1, 0])) :
        SixNodeSignedEndpointParameterizedTarget) := by
  have hp1 : HasFDerivAt (fun q :
      (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ q.1) _ p :=
    (hasFDerivAt_fst (𝕜 := ℝ))
  have hp11 : HasFDerivAt (fun q :
      (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ q.1.1) _ p :=
    hp1.fst
  have hx : HasFDerivAt (fun q :
      (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ q.1.1.1) _ p :=
    hp11.fst
  have hH : HasFDerivAt (fun q :
      (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ q.1.1.2) _ p :=
    hp11.snd
  have hy : HasFDerivAt (fun q :
      (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ q.1.2) _ p :=
    hp1.snd
  have hs : HasFDerivAt (fun q :
      (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ q.2) _ p :=
    (hasFDerivAt_snd (𝕜 := ℝ))
  let singleZero := ContinuousLinearMap.single ℝ (fun _ : Fin 2 ↦ ℝ) 0
  have hn : HasFDerivAt (fun q :
      (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ ![q.2, 0])
      (singleZero.comp (ContinuousLinearMap.snd ℝ
        (SixNodeSignedEndpointNestedRemainder × ℝ) ℝ)) p := by
    have h := singleZero.hasFDerivAt.comp p hs
    have hfun : (fun q :
        (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ ![q.2, 0]) =
        singleZero ∘ (fun q ↦ q.2) := by
      funext q i
      fin_cases i <;> simp [singleZero]
    rw [hfun]
    exact h
  have hall := (hy.prodMk hx).prodMk (hH.prodMk hn)
  have heq : (fun q :
      (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
        sixNodeSignedEndpointUpperNestedPack (q, 0)) =
      fun q ↦ ((q.1.2, q.1.1.1), (q.1.1.2, ![q.2, 0])) := by
    rfl
  rw [heq, hall.fderiv]
  simp [singleZero]
  funext i
  fin_cases i <;> simp

/-- Chain-rule form of the lower pure opposite-normal calculation. -/
theorem fderiv_comp_sixNodeSignedEndpointLowerNestedPack_resetPrimary_apply_opposite
    (delta : SixNodeSignedEndpointParameterizedTarget → ℝ)
    (p : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ)
    (hdelta : DifferentiableAt ℝ delta
      (sixNodeSignedEndpointLowerNestedPack (p, 0))) :
    (fderiv ℝ
      (fun q : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
        delta (sixNodeSignedEndpointLowerNestedPack (q, 0))) p) (0, 1) =
      (fderiv ℝ delta
        (sixNodeSignedEndpointLowerNestedPack (p, 0)))
          (((0, 0), (0, ![0, 1])) :
            SixNodeSignedEndpointParameterizedTarget) := by
  have hpack : DifferentiableAt ℝ
      (fun q : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
        sixNodeSignedEndpointLowerNestedPack (q, 0)) p := by
    dsimp only [sixNodeSignedEndpointLowerNestedPack]
    have hn : DifferentiableAt ℝ (fun q :
        (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ ![0, q.2]) p := by
      let singleOne := ContinuousLinearMap.single ℝ
        (fun _ : Fin 2 ↦ ℝ) 1
      have hs : HasFDerivAt (fun q :
          (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ q.2) _ p :=
        (hasFDerivAt_snd (𝕜 := ℝ))
      have h := singleOne.hasFDerivAt.comp p hs
      have hfun : (fun q :
          (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ ![0, q.2]) =
          singleOne ∘ (fun q ↦ q.2) := by
        funext q i
        fin_cases i <;> simp [singleOne]
      rw [hfun]
      exact h.differentiableAt
    have hx : DifferentiableAt ℝ (fun q :
        (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ q.1.1.1) p := by
      fun_prop
    have hy : DifferentiableAt ℝ (fun q :
        (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ q.1.2) p := by
      fun_prop
    have hH : DifferentiableAt ℝ (fun q :
        (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ q.1.1.2) p := by
      fun_prop
    exact (hx.prodMk hy).prodMk (hH.prodMk hn)
  change ((fderiv ℝ (delta ∘
    (fun q : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
      sixNodeSignedEndpointLowerNestedPack (q, 0))) p) (0, 1)) = _
  rw [fderiv_comp p hdelta hpack]
  change (fderiv ℝ delta
      (sixNodeSignedEndpointLowerNestedPack (p, 0)))
        ((fderiv ℝ
          (fun q : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
            sixNodeSignedEndpointLowerNestedPack (q, 0)) p) (0, 1)) = _
  rw [fderiv_sixNodeSignedEndpointLowerNestedPack_resetPrimary_apply_opposite]

/-- Chain-rule form of the reflected upper calculation. -/
theorem fderiv_comp_sixNodeSignedEndpointUpperNestedPack_resetPrimary_apply_opposite
    (delta : SixNodeSignedEndpointParameterizedTarget → ℝ)
    (p : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ)
    (hdelta : DifferentiableAt ℝ delta
      (sixNodeSignedEndpointUpperNestedPack (p, 0))) :
    (fderiv ℝ
      (fun q : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
        delta (sixNodeSignedEndpointUpperNestedPack (q, 0))) p) (0, 1) =
      (fderiv ℝ delta
        (sixNodeSignedEndpointUpperNestedPack (p, 0)))
          (((0, 0), (0, ![1, 0])) :
            SixNodeSignedEndpointParameterizedTarget) := by
  have hpack : DifferentiableAt ℝ
      (fun q : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
        sixNodeSignedEndpointUpperNestedPack (q, 0)) p := by
    dsimp only [sixNodeSignedEndpointUpperNestedPack]
    have hn : DifferentiableAt ℝ (fun q :
        (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ ![q.2, 0]) p := by
      let singleZero := ContinuousLinearMap.single ℝ
        (fun _ : Fin 2 ↦ ℝ) 0
      have hs : HasFDerivAt (fun q :
          (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ q.2) _ p :=
        (hasFDerivAt_snd (𝕜 := ℝ))
      have h := singleZero.hasFDerivAt.comp p hs
      have hfun : (fun q :
          (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ ![q.2, 0]) =
          singleZero ∘ (fun q ↦ q.2) := by
        funext q i
        fin_cases i <;> simp [singleZero]
      rw [hfun]
      exact h.differentiableAt
    have hx : DifferentiableAt ℝ (fun q :
        (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ q.1.1.1) p := by
      fun_prop
    have hy : DifferentiableAt ℝ (fun q :
        (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ q.1.2) p := by
      fun_prop
    have hH : DifferentiableAt ℝ (fun q :
        (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦ q.1.1.2) p := by
      fun_prop
    exact (hy.prodMk hx).prodMk (hH.prodMk hn)
  change ((fderiv ℝ (delta ∘
    (fun q : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
      sixNodeSignedEndpointUpperNestedPack (q, 0))) p) (0, 1)) = _
  rw [fderiv_comp p hdelta hpack]
  change (fderiv ℝ delta
      (sixNodeSignedEndpointUpperNestedPack (p, 0)))
        ((fderiv ℝ
          (fun q : (SixNodeSignedEndpointNestedRemainder × ℝ) × ℝ ↦
            sixNodeSignedEndpointUpperNestedPack (q, 0)) p) (0, 1)) = _
  rw [fderiv_sixNodeSignedEndpointUpperNestedPack_resetPrimary_apply_opposite]

end

end ProofProject
