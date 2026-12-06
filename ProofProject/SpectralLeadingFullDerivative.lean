module

public import ProofProject.SpectralLeadingCharacteristicBridge

@[expose] public section


/-!
# Full source leading derivative in block coordinates

This module identifies the retained full Hopf linearization with the
explicit block Jacobian after the exact coordinate permutation from
the flattened scalar state.
-/

namespace ProofProject

noncomputable section

open Filter Matrix

set_option maxHeartbeats 5000000

/-- Translate the retained centered parameter back to the source parameter:
the retained matrix is the state derivative of the explicit scalar
leading field along its equilibrium curve. -/
theorem spectralHopfLinearizationInParameter_eventuallyEq_stateFDeriv
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (fun q ↦ ((source.hopfCharacteristic.linearization
        (q - source.parameter)).toLin').toContinuousLinearMap) =ᶠ[
      nhds source.parameter]
      fun q ↦ fderiv ℝ
        (fun z : Fin (r + 3) → ℝ ↦
          scalarHopfLeadingField source.restart_ge_two source.P source.Q
            source.C0 source.germ (q, z))
        (source.germ.equilibrium source.restart_ge_two q) := by
  have htranslate : Tendsto (fun q : ℝ ↦ q - source.parameter)
      (nhds source.parameter) (nhds 0) := by
    have hcontinuous : ContinuousAt
        (fun q : ℝ ↦ q - source.parameter) source.parameter :=
      continuousAt_id.sub continuousAt_const
    simpa using hcontinuous.tendsto
  have hretained := htranslate.eventually
    source.hopfCharacteristic.stateDerivative_eventuallyEq
  filter_upwards [hretained] with q hretained
  rw [← hretained]
  simp only [parameterizedStateFDeriv, centeredAnalyticHopfField,
    source.hopf_parameter, source.hopf_field_eq,
    source.hopf_equilibrium_eq]
  have hq : source.parameter + (q - source.parameter) = q := by ring
  rw [hq]
  let f : (Fin (r + 3) → ℝ) → (Fin (r + 3) → ℝ) :=
    fun z ↦ scalarHopfLeadingField source.restart_ge_two source.P source.Q
      source.C0 source.germ (q, z)
  change fderiv ℝ
      (fun x ↦ f (source.germ.equilibrium source.restart_ge_two q + x)) 0 =
    fderiv ℝ f (source.germ.equilibrium source.restart_ge_two q)
  rw [fderiv_comp_add_left]
  simp

/-- Reindex a flattened scalar matrix into the source order
`(a,B;u,phi)` without changing its characteristic polynomial. -/
def spectralBlockReindexMatrix
    {r : ℕ} (hr : 1 ≤ r)
    (M : Matrix (Fin (r + 3)) (Fin (r + 3)) ℝ) :
    Matrix ((Fin 1 ⊕ Fin (r - 1)) ⊕ Fin 3)
      ((Fin 1 ⊕ Fin (r - 1)) ⊕ Fin 3) ℝ :=
  Matrix.reindex (spectralBlockStateEquiv hr).symm
    (spectralBlockStateEquiv hr).symm M

theorem spectralBlockReindexMatrix_charpoly
    {r : ℕ} (hr : 1 ≤ r)
    (M : Matrix (Fin (r + 3)) (Fin (r + 3)) ℝ) :
    (spectralBlockReindexMatrix hr M).charpoly = M.charpoly := by
  exact Matrix.charpoly_reindex (spectralBlockStateEquiv hr).symm M

/-- Flatten a vector written in block coordinates into the source's
scalar-state order. -/
def spectralBlockFlatten
    {r : ℕ} (hr : 1 ≤ r)
    (x : ((Fin 1 ⊕ Fin (r - 1)) ⊕ Fin 3) → ℝ) :
    Fin (r + 3) → ℝ :=
  fun i ↦ x ((spectralBlockStateEquiv hr).symm i)

/-- Read a flattened scalar vector in block coordinates. -/
def spectralBlockUnflatten
    {r : ℕ} (hr : 1 ≤ r)
    (x : Fin (r + 3) → ℝ) :
    ((Fin 1 ⊕ Fin (r - 1)) ⊕ Fin 3) → ℝ :=
  fun i ↦ x (spectralBlockStateEquiv hr i)

/-- Pack `(a,B;u,phi)` directly as a function on the block index. -/
def spectralBlockPack {r : ℕ}
    (a : ℝ) (B : Fin (r - 1) → ℝ) (u : ℝ) (phi : Fin 2 → ℝ) :
    ((Fin 1 ⊕ Fin (r - 1)) ⊕ Fin 3) → ℝ
  | Sum.inl (Sum.inl _) => a
  | Sum.inl (Sum.inr j) => B j
  | Sum.inr i => ![u, phi 0, phi 1] i

@[simp] theorem spectralBlockUnflatten_stateJoin
    {r : ℕ} (hr : 2 ≤ r) (a u : ℝ) (B : Fin (r - 1) → ℝ)
    (phi : Fin 2 → ℝ) :
    spectralBlockUnflatten
        (Nat.le_trans (by omega : 1 ≤ 2) hr)
        (scalarHopfStateJoin hr a u B phi) =
      spectralBlockPack a B u phi := by
  funext i
  rcases i with (i | i) | i
  · fin_cases i
    change (scalarHopfStateJoin hr a u B phi)
      (spectralBlockStateEquiv _ (Sum.inl (Sum.inl 0))) = a
    rw [spectralBlockStateEquiv_recovery]
    exact scalarHopfStateA_stateJoin hr a u B phi
  · change (scalarHopfStateJoin hr a u B phi)
      (spectralBlockStateEquiv _ (Sum.inl (Sum.inr i))) = B i
    rw [spectralBlockStateEquiv_factor]
    exact congrFun (scalarHopfStateB_stateJoin hr a u B phi) i
  · fin_cases i
    · change (scalarHopfStateJoin hr a u B phi)
        (spectralBlockStateEquiv _ (Sum.inr (0 : Fin 3))) = u
      rw [spectralBlockStateEquiv_intrinsic]
      exact scalarHopfStateU_stateJoin hr a u B phi
    · change (scalarHopfStateJoin hr a u B phi)
        (spectralBlockStateEquiv _
          (Sum.inr (spectralCriticalAmplitudeIndex 0))) = phi 0
      rw [show spectralCriticalAmplitudeIndex (0 : Fin 2) =
        Fin.cast (by omega) (0 : Fin 2).succ by rfl]
      rw [spectralBlockStateEquiv_external]
      exact congrFun (scalarHopfStatePhi_stateJoin hr a u B phi) 0
    · change (scalarHopfStateJoin hr a u B phi)
        (spectralBlockStateEquiv _
          (Sum.inr (spectralCriticalAmplitudeIndex 1))) = phi 1
      rw [show spectralCriticalAmplitudeIndex (1 : Fin 2) =
        Fin.cast (by omega) (1 : Fin 2).succ by rfl]
      rw [spectralBlockStateEquiv_external]
      exact congrFun (scalarHopfStatePhi_stateJoin hr a u B phi) 1

@[simp] theorem spectralBlockUnflatten_flatten
    {r : ℕ} (hr : 1 ≤ r)
    (x : ((Fin 1 ⊕ Fin (r - 1)) ⊕ Fin 3) → ℝ) :
    spectralBlockUnflatten hr (spectralBlockFlatten hr x) = x := by
  funext i
  simp [spectralBlockUnflatten, spectralBlockFlatten]

@[simp] theorem spectralBlockFlatten_single
    {r : ℕ} (hr : 1 ≤ r)
    (j : ((Fin 1 ⊕ Fin (r - 1)) ⊕ Fin 3)) :
    spectralBlockFlatten hr (Pi.single j 1) =
      Pi.single (spectralBlockStateEquiv hr j) 1 := by
  funext i
  simp [spectralBlockFlatten, Pi.single_apply,
    Equiv.symm_apply_eq]

@[simp] theorem scalarHopfStateA_blockFlatten
    {r : ℕ} (hr : 2 ≤ r)
    (x : ((Fin 1 ⊕ Fin (r - 1)) ⊕ Fin 3) → ℝ) :
    scalarHopfStateA (spectralBlockFlatten (by omega : 1 ≤ r) x) =
      x (Sum.inl (Sum.inl (0 : Fin 1))) := by
  change x ((spectralBlockStateEquiv (by omega : 1 ≤ r)).symm 0) = _
  apply congrArg x
  apply (spectralBlockStateEquiv (by omega : 1 ≤ r)).injective
  simp

@[simp] theorem scalarHopfStateU_blockFlatten
    {r : ℕ} (hr : 2 ≤ r)
    (x : ((Fin 1 ⊕ Fin (r - 1)) ⊕ Fin 3) → ℝ) :
    scalarHopfStateU (spectralBlockFlatten (by omega : 1 ≤ r) x) =
      x (Sum.inr (0 : Fin 3)) := by
  change x ((spectralBlockStateEquiv (by omega : 1 ≤ r)).symm 1) = _
  apply congrArg x
  apply (spectralBlockStateEquiv (by omega : 1 ≤ r)).injective
  simp

@[simp] theorem scalarHopfStateB_blockFlatten
    {r : ℕ} (hr : 2 ≤ r)
    (x : ((Fin 1 ⊕ Fin (r - 1)) ⊕ Fin 3) → ℝ) :
    scalarHopfStateB (spectralBlockFlatten (by omega : 1 ≤ r) x) =
      fun j ↦ x (Sum.inl (Sum.inr j)) := by
  funext j
  change x ((spectralBlockStateEquiv (by omega : 1 ≤ r)).symm
      ⟨(j : ℕ) + 2, by omega⟩) = _
  apply congrArg x
  apply (spectralBlockStateEquiv (by omega : 1 ≤ r)).injective
  simp

@[simp] theorem scalarHopfStatePhi_blockFlatten
    {r : ℕ} (hr : 2 ≤ r)
    (x : ((Fin 1 ⊕ Fin (r - 1)) ⊕ Fin 3) → ℝ) :
    scalarHopfStatePhi (spectralBlockFlatten (by omega : 1 ≤ r) x) =
      fun g ↦ x (Sum.inr (Fin.cast (by omega) g.succ)) := by
  funext g
  change x ((spectralBlockStateEquiv (by omega : 1 ≤ r)).symm
      ⟨r + 1 + (g : ℕ), by omega⟩) = _
  rw [← spectralBlockStateEquiv_external (by omega : 1 ≤ r) g]
  simp

/-- The explicit source leading field with its family parameter fixed. -/
def spectralLeadingStateMap
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (z : Fin (r + 3) → ℝ) : Fin (r + 3) → ℝ :=
  scalarHopfLeadingField source.restart_ge_two source.P source.Q source.C0
    source.germ (q, z)

/-- The explicit source state map is differentiable along the retained
equilibrium curve throughout a parameter neighbourhood. -/
theorem spectralLeadingStateMap_equilibrium_eventually_differentiable
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    ∀ᶠ q in nhds source.parameter,
      DifferentiableAt ℝ (spectralLeadingStateMap source q)
        (source.germ.equilibrium source.restart_ge_two q) := by
  have hequilibrium : AnalyticAt ℝ
      (source.germ.equilibrium source.restart_ge_two) source.parameter := by
    simpa [source.hopf_parameter, source.hopf_equilibrium_eq] using
      source.hopfFamily.equilibrium_analyticAt
  have hfield : AnalyticAt ℝ
      (scalarHopfLeadingField source.restart_ge_two source.P source.Q source.C0
        source.germ)
      (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter) := by
    simpa [source.hopf_parameter, source.hopf_field_eq,
      source.hopf_equilibrium_eq] using source.hopfFamily.field_analyticAt
  have hgraph : Tendsto
      (fun q ↦ (q, source.germ.equilibrium source.restart_ge_two q))
      (nhds source.parameter)
      (nhds (source.parameter,
        source.germ.equilibrium source.restart_ge_two source.parameter)) :=
    tendsto_id.prodMk_nhds hequilibrium.continuousAt
  have hnear := hgraph.eventually hfield.eventually_analyticAt
  filter_upwards [hnear] with q hq
  have hinsert : AnalyticAt ℝ
      (fun z : Fin (r + 3) → ℝ ↦ (q, z))
      (source.germ.equilibrium source.restart_ge_two q) :=
    analyticAt_const.prod analyticAt_id
  change DifferentiableAt ℝ
    ((scalarHopfLeadingField source.restart_ge_two source.P source.Q source.C0
      source.germ) ∘ fun z : Fin (r + 3) → ℝ ↦ (q, z)) _
  exact (hq.comp hinsert).differentiableAt

/-- The factor-normal recovery derivative is the `q`-column of the block matrix. -/
theorem spectralLeadingTangentSum_hasDerivAt_Q
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (j : Fin (r - 1))
    (htangent : ∀ g : Fin 2,
      DifferentiableAt ℝ (fun a ↦ source.germ.tangent q a g j)
        (source.germ.recovery q)) :
    HasDerivAt
      (fun t ↦ ∑ g : Fin 2, source.germ.amplitude q g *
        source.germ.tangent q (source.germ.recovery q + t) g j)
      (spectralLeadingQ source q j) 0 := by
  unfold spectralLeadingQ
  have hsum := HasDerivAt.sum
    (u := (Finset.univ : Finset (Fin 2))) fun g hg ↦ by
      have harg : DifferentiableAt ℝ
          (fun t : ℝ ↦ source.germ.recovery q + t) 0 := by fun_prop
      have hout : DifferentiableAt ℝ
          (fun a ↦ source.germ.tangent q a g j)
          (source.germ.recovery q + 0) := by
        simpa using htangent g
      have hcomp := hout.comp 0 harg
      change DifferentiableAt ℝ
        (fun t : ℝ ↦ source.germ.tangent q
          (source.germ.recovery q + t) g j) 0 at hcomp
      exact hcomp.hasDerivAt.const_mul (source.germ.amplitude q g)
  change HasDerivAt
    (fun t ↦ ∑ g : Fin 2, source.germ.amplitude q g *
      source.germ.tangent q (source.germ.recovery q + t) g j)
    (∑ g : Fin 2, source.germ.amplitude q g *
      deriv (fun t ↦ source.germ.tangent q
        (source.germ.recovery q + t) g j) 0) 0 at hsum
  exact hsum

private theorem fderiv_apply_eq_of_hasDerivAt_add_smul
    {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x v : E} {w : F}
    (hf : DifferentiableAt ℝ f x)
    (hline : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) w 0) :
    fderiv ℝ f x v = w := by
  have hstate : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add x
  have hcanonical : HasDerivAt (fun t : ℝ ↦ f (x + t • v))
      (fderiv ℝ f x v) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hstate (by simp)
  exact hcanonical.unique hline

/-- Recovery-coordinate column of the full source state derivative. -/
theorem spectralLeadingStateFDeriv_recoveryColumn
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ)
    (hfield : DifferentiableAt ℝ (spectralLeadingStateMap source q)
      (source.germ.equilibrium source.restart_ge_two q))
    (htangent : ∀ g : Fin 2, ∀ j : Fin (r - 1),
      DifferentiableAt ℝ (fun a ↦ source.germ.tangent q a g j)
        (source.germ.recovery q)) :
    fderiv ℝ (spectralLeadingStateMap source q)
        (source.germ.equilibrium source.restart_ge_two q)
        (spectralBlockFlatten
          (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
          (Pi.single (Sum.inl (Sum.inl (0 : Fin 1))) 1)) =
      scalarHopfStateJoin source.restart_ge_two 0
        (spectralLeadingP source q)
        (spectralLeadingQ source q) 0 := by
  let F := spectralLeadingStateMap source q
  let x := source.germ.equilibrium source.restart_ge_two q
  let v := spectralBlockFlatten
    (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
    (Pi.single (Sum.inl (Sum.inl (0 : Fin 1))) 1)
  let w := scalarHopfStateJoin source.restart_ge_two 0
    (spectralLeadingP source q)
    (spectralLeadingQ source q) 0
  let line : ℝ → (Fin (r + 3) → ℝ) := fun t ↦ x + t • v
  let tuple : ℝ →
      ((ℝ × ℝ) × ((Fin (r - 1) → ℝ) × (Fin 2 → ℝ))) := fun t ↦
    ((0, spectralLeadingNormalBalance source q
      (source.germ.recovery q + t)),
    ((fun j ↦ source.germ.criticalB q j +
      ∑ g : Fin 2, source.germ.amplitude q g *
        source.germ.tangent q (source.germ.recovery q + t) g j),
    (fun h ↦ 2 + scalarHopfDApply source.restart_ge_two
      source.germ.coreRoot source.germ.externalRoot source.C0 q h
        (source.germ.criticalB q))))
  let rhs : ℝ → (Fin (r + 3) → ℝ) := fun t ↦
    scalarHopfStateJoinCLM source.restart_ge_two (tuple t)
  have hstate : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add x
  have hcomp : HasDerivAt (F ∘ line)
      (fderiv ℝ F x v) 0 := by
    exact hfield.hasFDerivAt.comp_hasDerivAt_of_eq 0 hstate (by
      simp [line, x])
  have hxA : scalarHopfStateA x = source.germ.recovery q := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxU : scalarHopfStateU x = 0 := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxB : scalarHopfStateB x = source.germ.criticalB q := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxPhi : scalarHopfStatePhi x = 0 := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hvA : scalarHopfStateA v = 1 := by
    change scalarHopfStateA (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
      (Pi.single (Sum.inl (Sum.inl (0 : Fin 1))) 1)) = 1
    rw [scalarHopfStateA_blockFlatten source.restart_ge_two]
    simp
  have hvU : scalarHopfStateU v = 0 := by
    change scalarHopfStateU (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
      (Pi.single (Sum.inl (Sum.inl (0 : Fin 1))) 1)) = 0
    rw [scalarHopfStateU_blockFlatten source.restart_ge_two]
    simp
  have hvB : scalarHopfStateB v = 0 := by
    change scalarHopfStateB (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
      (Pi.single (Sum.inl (Sum.inl (0 : Fin 1))) 1)) = 0
    rw [scalarHopfStateB_blockFlatten source.restart_ge_two]
    funext j
    simp
  have hvPhi : scalarHopfStatePhi v = 0 := by
    change scalarHopfStatePhi (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
      (Pi.single (Sum.inl (Sum.inl (0 : Fin 1))) 1)) = 0
    rw [scalarHopfStatePhi_blockFlatten source.restart_ge_two]
    funext g
    fin_cases g <;> simp
  have hlineA (t : ℝ) : scalarHopfStateA (line t) =
      source.germ.recovery q + t := by
    change scalarHopfStateA x + t * scalarHopfStateA v = _
    rw [hxA, hvA]
    ring
  have hlineU (t : ℝ) : scalarHopfStateU (line t) = 0 := by
    change scalarHopfStateU x + t * scalarHopfStateU v = 0
    rw [hxU, hvU]
    ring
  have hlineB (t : ℝ) : scalarHopfStateB (line t) =
      source.germ.criticalB q := by
    funext j
    change scalarHopfStateB x j + t * scalarHopfStateB v j = _
    rw [hxB, hvB]
    simp
  have hlinePhi (t : ℝ) : scalarHopfStatePhi (line t) = 0 := by
    funext g
    change scalarHopfStatePhi x g + t * scalarHopfStatePhi v g = 0
    rw [hxPhi, hvPhi]
    simp
  have hformula : F ∘ line = rhs := by
    funext t
    simp only [F, Function.comp_apply, spectralLeadingStateMap,
      scalarHopfLeadingField]
    rw [hlineA, hlineU, hlineB, hlinePhi]
    simp [rhs, tuple, spectralLeadingNormalBalance, Fin.sum_univ_two]
  rw [hformula] at hcomp
  have hnormalDiff : DifferentiableAt ℝ
      (fun t ↦ spectralLeadingNormalBalance source q
        (source.germ.recovery q + t)) 0 := by
    have hu := (hasDerivAt_pi.1 hcomp (1 : Fin (r + 3))).differentiableAt
    change DifferentiableAt ℝ (fun t ↦ scalarHopfStateU (rhs t)) 0 at hu
    simpa [rhs, tuple] using hu
  have hnormal : HasDerivAt
      (fun t ↦ spectralLeadingNormalBalance source q
        (source.germ.recovery q + t))
      (spectralLeadingP source q) 0 := by
    simpa [spectralLeadingP] using hnormalDiff.hasDerivAt
  have hB : HasDerivAt
      (fun t ↦ fun j : Fin (r - 1) ↦ source.germ.criticalB q j +
        ∑ g : Fin 2, source.germ.amplitude q g *
          source.germ.tangent q (source.germ.recovery q + t) g j)
      (spectralLeadingQ source q) 0 := by
    apply hasDerivAt_pi.2
    intro j
    simpa using
      (spectralLeadingTangentSum_hasDerivAt_Q source q j
        (fun g ↦ htangent g j)).const_add (source.germ.criticalB q j)
  have hphi : HasDerivAt
      (fun _t : ℝ ↦ fun h : Fin 2 ↦ 2 +
        scalarHopfDApply source.restart_ge_two source.germ.coreRoot
          source.germ.externalRoot source.C0 q h
            (source.germ.criticalB q)) 0 0 :=
    hasDerivAt_const (x := (0 : ℝ)) _
  have htuple : HasDerivAt tuple
      (((0 : ℝ), spectralLeadingP source q),
        (spectralLeadingQ source q, 0)) 0 := by
    change HasDerivAt
      (fun t ↦ (((0 : ℝ), spectralLeadingNormalBalance source q
          (source.germ.recovery q + t)),
        ((fun j : Fin (r - 1) ↦ source.germ.criticalB q j +
          ∑ g : Fin 2, source.germ.amplitude q g *
            source.germ.tangent q (source.germ.recovery q + t) g j),
          (fun h : Fin 2 ↦ 2 + scalarHopfDApply
            source.restart_ge_two source.germ.coreRoot
              source.germ.externalRoot source.C0 q h
                (source.germ.criticalB q)))))
      (((0 : ℝ), spectralLeadingP source q),
        (spectralLeadingQ source q, 0)) 0
    exact (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))).prodMk hnormal
      |>.prodMk (hB.prodMk hphi)
  have htarget : HasDerivAt rhs w 0 := by
    have hjoin := (scalarHopfStateJoinCLM source.restart_ge_two).hasFDerivAt
      |>.comp_hasDerivAt 0 htuple
    simpa [rhs, Function.comp_def, w] using hjoin
  exact hcomp.unique htarget

/-- A factor-normal coordinate column of the full source state derivative. -/
theorem spectralLeadingStateFDeriv_factorColumn
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (j : Fin (r - 1))
    (hfield : DifferentiableAt ℝ (spectralLeadingStateMap source q)
      (source.germ.equilibrium source.restart_ge_two q)) :
    fderiv ℝ (spectralLeadingStateMap source q)
        (source.germ.equilibrium source.restart_ge_two q)
        (spectralBlockFlatten
          (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
          (Pi.single (Sum.inl (Sum.inr j)) 1)) =
      scalarHopfStateJoin source.restart_ge_two 0 0 (Pi.single j 1)
        (fun h ↦ spectralLeadingD source q h j) := by
  let F := spectralLeadingStateMap source q
  let x := source.germ.equilibrium source.restart_ge_two q
  let e : Fin (r - 1) → ℝ := Pi.single j 1
  let v := spectralBlockFlatten
    (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
    (Pi.single (Sum.inl (Sum.inr j)) 1)
  let w := scalarHopfStateJoin source.restart_ge_two 0 0 e
    (fun h ↦ spectralLeadingD source q h j)
  let line : ℝ → (Fin (r + 3) → ℝ) := fun t ↦ x + t • v
  have hxA : scalarHopfStateA x = source.germ.recovery q := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxU : scalarHopfStateU x = 0 := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxB : scalarHopfStateB x = source.germ.criticalB q := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxPhi : scalarHopfStatePhi x = 0 := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hvA : scalarHopfStateA v = 0 := by
    change scalarHopfStateA (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
      (Pi.single (Sum.inl (Sum.inr j)) 1)) = 0
    rw [scalarHopfStateA_blockFlatten source.restart_ge_two]
    simp
  have hvU : scalarHopfStateU v = 0 := by
    change scalarHopfStateU (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
      (Pi.single (Sum.inl (Sum.inr j)) 1)) = 0
    rw [scalarHopfStateU_blockFlatten source.restart_ge_two]
    simp
  have hvB : scalarHopfStateB v = e := by
    change scalarHopfStateB (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
      (Pi.single (Sum.inl (Sum.inr j)) 1)) = e
    rw [scalarHopfStateB_blockFlatten source.restart_ge_two]
    funext k
    simp [e, Pi.single_apply]
  have hvPhi : scalarHopfStatePhi v = 0 := by
    change scalarHopfStatePhi (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
      (Pi.single (Sum.inl (Sum.inr j)) 1)) = 0
    rw [scalarHopfStatePhi_blockFlatten source.restart_ge_two]
    funext g
    fin_cases g <;> simp
  have hlineA (t : ℝ) : scalarHopfStateA (line t) =
      source.germ.recovery q := by
    change scalarHopfStateA x + t * scalarHopfStateA v = _
    rw [hxA, hvA]
    ring
  have hlineU (t : ℝ) : scalarHopfStateU (line t) = 0 := by
    change scalarHopfStateU x + t * scalarHopfStateU v = 0
    rw [hxU, hvU]
    ring
  have hlineB (t : ℝ) : scalarHopfStateB (line t) =
      source.germ.criticalB q + t • e := by
    funext k
    change scalarHopfStateB x k + t * scalarHopfStateB v k = _
    rw [hxB, hvB]
    simp
  have hlinePhi (t : ℝ) : scalarHopfStatePhi (line t) = 0 := by
    funext g
    change scalarHopfStatePhi x g + t * scalarHopfStatePhi v g = 0
    rw [hxPhi, hvPhi]
    simp
  let tuple : ℝ →
      ((ℝ × ℝ) × ((Fin (r - 1) → ℝ) × (Fin 2 → ℝ))) := fun t ↦
    ((0, spectralLeadingNormalBalance source q
      (source.germ.recovery q)),
    ((source.germ.criticalB q + t • e +
      fun k ↦ ∑ g : Fin 2, source.germ.amplitude q g *
        source.germ.tangent q (source.germ.recovery q) g k),
    (fun h ↦ 2 + scalarHopfDApply source.restart_ge_two
      source.germ.coreRoot source.germ.externalRoot source.C0 q h
        (source.germ.criticalB q + t • e))))
  have hformula : (fun t : ℝ ↦ F (line t)) =
      fun t ↦ scalarHopfStateJoinCLM source.restart_ge_two (tuple t) := by
    funext t
    simp only [F, spectralLeadingStateMap, scalarHopfLeadingField]
    rw [hlineA, hlineU, hlineB, hlinePhi]
    simp [tuple, spectralLeadingNormalBalance, Fin.sum_univ_two]
    congr 1
  have he : HasDerivAt (fun t : ℝ ↦ source.germ.criticalB q + t • e) e 0 := by
    simpa using ((hasDerivAt_id (x := (0 : ℝ))).smul_const e).const_add
      (source.germ.criticalB q)
  have hBout : HasDerivAt
      (fun t : ℝ ↦ source.germ.criticalB q + t • e +
        fun k ↦ ∑ g : Fin 2, source.germ.amplitude q g *
          source.germ.tangent q (source.germ.recovery q) g k) e 0 :=
    he.add_const _
  have hphi : HasDerivAt
      (fun t : ℝ ↦ fun h : Fin 2 ↦ 2 + scalarHopfDApply
        source.restart_ge_two source.germ.coreRoot source.germ.externalRoot
          source.C0 q h (source.germ.criticalB q + t • e))
      (fun h ↦ spectralLeadingD source q h j) 0 := by
    apply hasDerivAt_pi.2
    intro h
    let Dmap := scalarHopfDApplyLinearMap source.restart_ge_two
      source.germ.coreRoot source.germ.externalRoot source.C0 q h
    have hD := Dmap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 he
    have hD' := hD.const_add 2
    change HasDerivAt
      (fun t : ℝ ↦ 2 + scalarHopfDApply source.restart_ge_two
        source.germ.coreRoot source.germ.externalRoot source.C0 q h
          (source.germ.criticalB q + t • e))
      (scalarHopfDApply source.restart_ge_two source.germ.coreRoot
        source.germ.externalRoot source.C0 q h e) 0 at hD'
    simpa [e, spectralLeadingD] using hD'
  have htuple : HasDerivAt tuple
      ((0, 0), (e, fun h ↦ spectralLeadingD source q h j)) 0 := by
    dsimp only [tuple]
    exact ((hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))).prodMk
      (hasDerivAt_const (x := (0 : ℝ))
        (c := spectralLeadingNormalBalance source q
          (source.germ.recovery q)))).prodMk (hBout.prodMk hphi)
  have hjoined := (scalarHopfStateJoinCLM source.restart_ge_two).hasFDerivAt
    |>.comp_hasDerivAt 0 htuple
  have htarget : HasDerivAt (fun t : ℝ ↦ F (line t)) w 0 := by
    rw [hformula]
    change HasDerivAt
      ((scalarHopfStateJoinCLM source.restart_ge_two) ∘ tuple) w 0
    simpa [w, e] using hjoined
  simpa [F, x, v, w, e, line] using
    (fderiv_apply_eq_of_hasDerivAt_add_smul hfield htarget)

/-- Intrinsic-normal coordinate column of the full source state derivative. -/
theorem spectralLeadingStateFDeriv_intrinsicColumn
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ)
    (hfield : DifferentiableAt ℝ (spectralLeadingStateMap source q)
      (source.germ.equilibrium source.restart_ge_two q)) :
    fderiv ℝ (spectralLeadingStateMap source q)
        (source.germ.equilibrium source.restart_ge_two q)
        (spectralBlockFlatten
          (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
          (Pi.single (Sum.inr (0 : Fin 3)) 1)) =
      scalarHopfStateJoin source.restart_ge_two
        (spectralLeadingKappa source q) 1 0
        (spectralLeadingEll source q) := by
  let F := spectralLeadingStateMap source q
  let x := source.germ.equilibrium source.restart_ge_two q
  let v := spectralBlockFlatten
    (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
    (Pi.single (Sum.inr (0 : Fin 3)) 1)
  let w := scalarHopfStateJoin source.restart_ge_two
    (spectralLeadingKappa source q) 1 0
    (spectralLeadingEll source q)
  let line : ℝ → (Fin (r + 3) → ℝ) := fun t ↦ x + t • v
  have hxA : scalarHopfStateA x = source.germ.recovery q := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxU : scalarHopfStateU x = 0 := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxB : scalarHopfStateB x = source.germ.criticalB q := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxPhi : scalarHopfStatePhi x = 0 := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hvA : scalarHopfStateA v = 0 := by
    change scalarHopfStateA (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
      (Pi.single (Sum.inr (0 : Fin 3)) 1)) = 0
    rw [scalarHopfStateA_blockFlatten source.restart_ge_two]
    simp
  have hvU : scalarHopfStateU v = 1 := by
    change scalarHopfStateU (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
      (Pi.single (Sum.inr (0 : Fin 3)) 1)) = 1
    rw [scalarHopfStateU_blockFlatten source.restart_ge_two]
    simp
  have hvB : scalarHopfStateB v = 0 := by
    change scalarHopfStateB (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
      (Pi.single (Sum.inr (0 : Fin 3)) 1)) = 0
    rw [scalarHopfStateB_blockFlatten source.restart_ge_two]
    funext j
    simp
  have hvPhi : scalarHopfStatePhi v = 0 := by
    change scalarHopfStatePhi (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
      (Pi.single (Sum.inr (0 : Fin 3)) 1)) = 0
    rw [scalarHopfStatePhi_blockFlatten source.restart_ge_two]
    funext g
    fin_cases g <;> simp
  have hlineA (t : ℝ) : scalarHopfStateA (line t) =
      source.germ.recovery q := by
    change scalarHopfStateA x + t * scalarHopfStateA v = _
    rw [hxA, hvA]
    ring
  have hlineU (t : ℝ) : scalarHopfStateU (line t) = t := by
    change scalarHopfStateU x + t * scalarHopfStateU v = t
    rw [hxU, hvU]
    ring
  have hlineB (t : ℝ) : scalarHopfStateB (line t) =
      source.germ.criticalB q := by
    funext j
    change scalarHopfStateB x j + t * scalarHopfStateB v j = _
    rw [hxB, hvB]
    simp
  have hlinePhi (t : ℝ) : scalarHopfStatePhi (line t) = 0 := by
    funext g
    change scalarHopfStatePhi x g + t * scalarHopfStatePhi v g = 0
    rw [hxPhi, hvPhi]
    simp
  let tuple : ℝ →
      ((ℝ × ℝ) × ((Fin (r - 1) → ℝ) × (Fin 2 → ℝ))) := fun t ↦
    ((spectralLeadingKappa source q * t,
      t + source.germ.beta (q, source.germ.recovery q) * t ^ 2 +
        spectralLeadingNormalBalance source q
          (source.germ.recovery q)),
    ((fun j ↦ source.germ.criticalB q j +
      source.germ.qTwo (q, source.germ.recovery q) j * t ^ 2 +
      ∑ g : Fin 2, source.germ.amplitude q g *
        source.germ.tangent q (source.germ.recovery q) g j),
    (fun h ↦ 2 + spectralLeadingEll source q h * t +
      scalarHopfDApply source.restart_ge_two source.germ.coreRoot
        source.germ.externalRoot source.C0 q h
          (source.germ.criticalB q))))
  have hformula : (fun t : ℝ ↦ F (line t)) =
      fun t ↦ scalarHopfStateJoinCLM source.restart_ge_two (tuple t) := by
    funext t
    simp only [F, spectralLeadingStateMap, scalarHopfLeadingField]
    rw [hlineA, hlineU, hlineB, hlinePhi]
    simp [tuple, spectralLeadingKappa, spectralLeadingEll,
      spectralLeadingNormalBalance, Fin.sum_univ_two]
  have ht : HasDerivAt (fun t : ℝ ↦ t) 1 0 :=
    hasDerivAt_id (x := (0 : ℝ))
  have hkappa : HasDerivAt
      (fun t : ℝ ↦ spectralLeadingKappa source q * t)
      (spectralLeadingKappa source q) 0 := by
    simpa using ht.const_mul (spectralLeadingKappa source q)
  have hu : HasDerivAt
      (fun t : ℝ ↦ t + source.germ.beta
        (q, source.germ.recovery q) * t ^ 2 +
          spectralLeadingNormalBalance source q
            (source.germ.recovery q)) 1 0 := by
    have hsq := ht.pow 2
    have hbeta := hsq.const_mul
      (source.germ.beta (q, source.germ.recovery q))
    simpa using (ht.add hbeta).add_const
      (spectralLeadingNormalBalance source q
        (source.germ.recovery q))
  have hB : HasDerivAt
      (fun t : ℝ ↦ fun j : Fin (r - 1) ↦ source.germ.criticalB q j +
        source.germ.qTwo (q, source.germ.recovery q) j * t ^ 2 +
        ∑ g : Fin 2, source.germ.amplitude q g *
          source.germ.tangent q (source.germ.recovery q) g j) 0 0 := by
    apply hasDerivAt_pi.2
    intro j
    have hsq := ht.pow 2
    have hquad := hsq.const_mul
      (source.germ.qTwo (q, source.germ.recovery q) j)
    simpa using hquad.const_add (source.germ.criticalB q j) |>.add_const
      (∑ g : Fin 2, source.germ.amplitude q g *
        source.germ.tangent q (source.germ.recovery q) g j)
  have hphi : HasDerivAt
      (fun t : ℝ ↦ fun h : Fin 2 ↦
        2 + spectralLeadingEll source q h * t +
          scalarHopfDApply source.restart_ge_two source.germ.coreRoot
            source.germ.externalRoot source.C0 q h
              (source.germ.criticalB q))
      (spectralLeadingEll source q) 0 := by
    apply hasDerivAt_pi.2
    intro h
    simpa using (ht.const_mul (spectralLeadingEll source q h)).const_add 2
      |>.add_const (scalarHopfDApply source.restart_ge_two
        source.germ.coreRoot source.germ.externalRoot source.C0 q h
          (source.germ.criticalB q))
  have htuple : HasDerivAt tuple
      ((spectralLeadingKappa source q, 1),
        (0, spectralLeadingEll source q)) 0 := by
    dsimp only [tuple]
    exact (hkappa.prodMk hu).prodMk (hB.prodMk hphi)
  have hjoined := (scalarHopfStateJoinCLM source.restart_ge_two).hasFDerivAt
    |>.comp_hasDerivAt 0 htuple
  have htarget : HasDerivAt (fun t : ℝ ↦ F (line t)) w 0 := by
    rw [hformula]
    change HasDerivAt
      ((scalarHopfStateJoinCLM source.restart_ge_two) ∘ tuple) w 0
    simpa [w] using hjoined
  simpa [F, x, v, w, line] using
    (fderiv_apply_eq_of_hasDerivAt_add_smul hfield htarget)

private theorem hasDerivAt_finTwo_sum_mul_exp_single
    (a : Fin 2 → ℝ) (g : Fin 2) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ h : Fin 2,
        a h * Real.exp
          (t * ((Pi.single g (1 : ℝ) : Fin 2 → ℝ) h)))
      (a g) 0 := by
  fin_cases g
  · have h := (Real.hasDerivAt_exp (0 : ℝ)).const_mul (a 0)
    have h' := h.add_const (a 1)
    simpa [Fin.sum_univ_two, Pi.single_apply] using h'
  · have h := (Real.hasDerivAt_exp (0 : ℝ)).const_mul (a 1)
    have h' := h.const_add (a 0)
    simpa [Fin.sum_univ_two, Pi.single_apply] using h'

/-- A logarithmic external-amplitude coordinate column of the full source
state derivative. -/
theorem spectralLeadingStateFDeriv_externalColumn
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) (g : Fin 2)
    (hfield : DifferentiableAt ℝ (spectralLeadingStateMap source q)
      (source.germ.equilibrium source.restart_ge_two q)) :
    fderiv ℝ (spectralLeadingStateMap source q)
        (source.germ.equilibrium source.restart_ge_two q)
        (spectralBlockFlatten
          (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
          (Pi.single (Sum.inr (spectralCriticalAmplitudeIndex g)) 1)) =
      scalarHopfStateJoin source.restart_ge_two 0
        (spectralLeadingWeightedNormal source q g)
        (fun j ↦ spectralLeadingWeightedTangent source q j g) 0 := by
  let F := spectralLeadingStateMap source q
  let x := source.germ.equilibrium source.restart_ge_two q
  let e : Fin 2 → ℝ := Pi.single g 1
  let v := spectralBlockFlatten
    (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
    (Pi.single (Sum.inr (spectralCriticalAmplitudeIndex g)) 1)
  let w := scalarHopfStateJoin source.restart_ge_two 0
    (spectralLeadingWeightedNormal source q g)
    (fun j ↦ spectralLeadingWeightedTangent source q j g) 0
  let line : ℝ → (Fin (r + 3) → ℝ) := fun t ↦ x + t • v
  have hxA : scalarHopfStateA x = source.germ.recovery q := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxU : scalarHopfStateU x = 0 := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxB : scalarHopfStateB x = source.germ.criticalB q := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxPhi : scalarHopfStatePhi x = 0 := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hvA : scalarHopfStateA v = 0 := by
    change scalarHopfStateA (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
      (Pi.single (Sum.inr (spectralCriticalAmplitudeIndex g)) 1)) = 0
    rw [scalarHopfStateA_blockFlatten source.restart_ge_two]
    simp
  have hvU : scalarHopfStateU v = 0 := by
    change scalarHopfStateU (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
      (Pi.single (Sum.inr (spectralCriticalAmplitudeIndex g)) 1)) = 0
    rw [scalarHopfStateU_blockFlatten source.restart_ge_two]
    fin_cases g <;> simp [spectralCriticalAmplitudeIndex]
  have hvB : scalarHopfStateB v = 0 := by
    change scalarHopfStateB (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
      (Pi.single (Sum.inr (spectralCriticalAmplitudeIndex g)) 1)) = 0
    rw [scalarHopfStateB_blockFlatten source.restart_ge_two]
    funext j
    simp
  have hvPhi : scalarHopfStatePhi v = e := by
    change scalarHopfStatePhi (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
      (Pi.single (Sum.inr (spectralCriticalAmplitudeIndex g)) 1)) = e
    rw [scalarHopfStatePhi_blockFlatten source.restart_ge_two]
    funext h
    fin_cases g <;> fin_cases h <;>
      simp [e, spectralCriticalAmplitudeIndex]
  have hlineA (t : ℝ) : scalarHopfStateA (line t) =
      source.germ.recovery q := by
    change scalarHopfStateA x + t * scalarHopfStateA v = _
    rw [hxA, hvA]
    ring
  have hlineU (t : ℝ) : scalarHopfStateU (line t) = 0 := by
    change scalarHopfStateU x + t * scalarHopfStateU v = 0
    rw [hxU, hvU]
    ring
  have hlineB (t : ℝ) : scalarHopfStateB (line t) =
      source.germ.criticalB q := by
    funext j
    change scalarHopfStateB x j + t * scalarHopfStateB v j = _
    rw [hxB, hvB]
    simp
  have hlinePhi (t : ℝ) : scalarHopfStatePhi (line t) = t • e := by
    funext h
    change scalarHopfStatePhi x h + t * scalarHopfStatePhi v h = _
    rw [hxPhi, hvPhi]
    simp
  let tuple : ℝ →
      ((ℝ × ℝ) × ((Fin (r - 1) → ℝ) × (Fin 2 → ℝ))) := fun t ↦
    ((0, ∑ h : Fin 2,
      (source.germ.amplitude q h * scalarHopfNormalCoeff source.P source.Q
        source.germ.externalRoot q (source.germ.recovery q) h) *
          Real.exp (t * e h)),
    ((fun j ↦ source.germ.criticalB q j + ∑ h : Fin 2,
      (source.germ.amplitude q h *
        source.germ.tangent q (source.germ.recovery q) h j) *
          Real.exp (t * e h)),
    (fun h ↦ 2 + scalarHopfDApply source.restart_ge_two
      source.germ.coreRoot source.germ.externalRoot source.C0 q h
        (source.germ.criticalB q))))
  have hformula : (fun t : ℝ ↦ F (line t)) =
      fun t ↦ scalarHopfStateJoinCLM source.restart_ge_two (tuple t) := by
    funext t
    simp only [F, spectralLeadingStateMap, scalarHopfLeadingField]
    rw [hlineA, hlineU, hlineB, hlinePhi]
    simp [tuple, Fin.sum_univ_two]
    congr 1
    · ring
    · funext j
      ring
  have hnormal : HasDerivAt
      (fun t : ℝ ↦ ∑ h : Fin 2,
        (source.germ.amplitude q h * scalarHopfNormalCoeff source.P source.Q
          source.germ.externalRoot q (source.germ.recovery q) h) *
            Real.exp (t * e h))
      (spectralLeadingWeightedNormal source q g) 0 := by
    simpa [e, spectralLeadingWeightedNormal] using
      hasDerivAt_finTwo_sum_mul_exp_single
        (fun h ↦ source.germ.amplitude q h *
          scalarHopfNormalCoeff source.P source.Q source.germ.externalRoot q
            (source.germ.recovery q) h) g
  have hB : HasDerivAt
      (fun t : ℝ ↦ fun j : Fin (r - 1) ↦ source.germ.criticalB q j +
        ∑ h : Fin 2, (source.germ.amplitude q h *
          source.germ.tangent q (source.germ.recovery q) h j) *
            Real.exp (t * e h))
      (fun j ↦ spectralLeadingWeightedTangent source q j g) 0 := by
    apply hasDerivAt_pi.2
    intro j
    have hsum := hasDerivAt_finTwo_sum_mul_exp_single
      (fun h ↦ source.germ.amplitude q h *
        source.germ.tangent q (source.germ.recovery q) h j) g
    simpa [e, spectralLeadingWeightedTangent] using
      hsum.const_add (source.germ.criticalB q j)
  have htuple : HasDerivAt tuple
      ((0, spectralLeadingWeightedNormal source q g),
        ((fun j ↦ spectralLeadingWeightedTangent source q j g), 0)) 0 := by
    dsimp only [tuple]
    exact ((hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))).prodMk
      hnormal).prodMk (hB.prodMk (hasDerivAt_const (x := (0 : ℝ)) _))
  have hjoined := (scalarHopfStateJoinCLM source.restart_ge_two).hasFDerivAt
    |>.comp_hasDerivAt 0 htuple
  have htarget : HasDerivAt (fun t : ℝ ↦ F (line t)) w 0 := by
    rw [hformula]
    change HasDerivAt
      ((scalarHopfStateJoinCLM source.restart_ge_two) ∘ tuple) w 0
    simpa [w] using hjoined
  simpa [F, x, v, w, line] using
    (fderiv_apply_eq_of_hasDerivAt_add_smul hfield htarget)

/-- Matrix of the explicit source state derivative in flattened scalar
coordinates. -/
def spectralLeadingStateDerivativeMatrix
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ) : Matrix (Fin (r + 3)) (Fin (r + 3)) ℝ :=
  LinearMap.toMatrix'
    (fderiv ℝ (spectralLeadingStateMap source q)
      (source.germ.equilibrium source.restart_ge_two q)).toLinearMap

/-- The full explicit source derivative, after the exact coordinate
permutation, is the generic block Jacobian. -/
theorem spectralBlockReindex_stateDerivative_eq_leading
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r)
    (q : ℝ)
    (hfield : DifferentiableAt ℝ (spectralLeadingStateMap source q)
      (source.germ.equilibrium source.restart_ge_two q))
    (htangent : ∀ g : Fin 2, ∀ j : Fin (r - 1),
      DifferentiableAt ℝ (fun a ↦ source.germ.tangent q a g j)
        (source.germ.recovery q)) :
    spectralBlockReindexMatrix
        (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
        (spectralLeadingStateDerivativeMatrix source q) =
      spectralLeadingBlockJacobian source q := by
  let hr1 : 1 ≤ r :=
    Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two
  let L := fderiv ℝ (spectralLeadingStateMap source q)
    (source.germ.equilibrium source.restart_ge_two q)
  ext i j
  simp only [spectralBlockReindexMatrix, Matrix.reindex_apply,
    Matrix.submatrix_apply, spectralLeadingStateDerivativeMatrix,
    LinearMap.toMatrix'_apply]
  simp only [Equiv.symm_symm]
  rw [← spectralBlockFlatten_single hr1 j]
  change spectralBlockUnflatten hr1
      (L (spectralBlockFlatten hr1 (Pi.single j 1))) i = _
  rcases j with (j | j) | j
  · fin_cases j
    have hcolumn := spectralLeadingStateFDeriv_recoveryColumn
      source q hfield htangent
    change spectralBlockUnflatten hr1
      (L (spectralBlockFlatten hr1
        (Pi.single (Sum.inl (Sum.inl (0 : Fin 1))) 1))) i = _
    rw [show L (spectralBlockFlatten hr1
        (Pi.single (Sum.inl (Sum.inl (0 : Fin 1))) 1)) =
      scalarHopfStateJoin source.restart_ge_two 0
        (spectralLeadingP source q)
        (spectralLeadingQ source q) 0 by simpa [L, hr1] using hcolumn]
    rw [spectralBlockUnflatten_stateJoin]
    rcases i with (i | i) | i
    · fin_cases i
      simp [spectralBlockPack, spectralLeadingBlockJacobian,
        spectralGenericBlockJacobian, spectralGenericJ11]
    · simp [spectralBlockPack, spectralLeadingBlockJacobian,
        spectralGenericBlockJacobian, spectralGenericJ11]
    · fin_cases i <;>
        simp [spectralBlockPack, spectralLeadingBlockJacobian,
          spectralGenericBlockJacobian, spectralGenericJ21]
  · have hcolumn := spectralLeadingStateFDeriv_factorColumn
      source q j hfield
    change spectralBlockUnflatten hr1
      (L (spectralBlockFlatten hr1
        (Pi.single (Sum.inl (Sum.inr j)) 1))) i = _
    rw [show L (spectralBlockFlatten hr1
        (Pi.single (Sum.inl (Sum.inr j)) 1)) =
      scalarHopfStateJoin source.restart_ge_two 0 0 (Pi.single j 1)
        (fun h ↦ spectralLeadingD source q h j) by
          simpa [L, hr1] using hcolumn]
    rw [spectralBlockUnflatten_stateJoin]
    rcases i with (i | i) | i
    · fin_cases i
      simp [spectralBlockPack, spectralLeadingBlockJacobian,
        spectralGenericBlockJacobian, spectralGenericJ11]
    · simp [spectralBlockPack, spectralLeadingBlockJacobian,
        spectralGenericBlockJacobian, spectralGenericJ11,
        Pi.single_apply]
    · fin_cases i <;>
        simp [spectralBlockPack, spectralLeadingBlockJacobian,
          spectralGenericBlockJacobian, spectralGenericJ21]
  · fin_cases j
    · have hcolumn := spectralLeadingStateFDeriv_intrinsicColumn
        source q hfield
      change spectralBlockUnflatten hr1
        (L (spectralBlockFlatten hr1
          (Pi.single (Sum.inr (0 : Fin 3)) 1))) i = _
      rw [show L (spectralBlockFlatten hr1
          (Pi.single (Sum.inr (0 : Fin 3)) 1)) =
        scalarHopfStateJoin source.restart_ge_two
          (spectralLeadingKappa source q) 1 0
          (spectralLeadingEll source q) by
            simpa [L, hr1] using hcolumn]
      rw [spectralBlockUnflatten_stateJoin]
      rcases i with (i | i) | i
      · fin_cases i
        simp [spectralBlockPack, spectralLeadingBlockJacobian,
          spectralGenericBlockJacobian, spectralGenericJ12]
      · simp [spectralBlockPack, spectralLeadingBlockJacobian,
          spectralGenericBlockJacobian, spectralGenericJ12]
      · fin_cases i <;>
          rfl
    · have hcolumn := spectralLeadingStateFDeriv_externalColumn
        source q 0 hfield
      change spectralBlockUnflatten hr1
        (L (spectralBlockFlatten hr1
          (Pi.single (Sum.inr (spectralCriticalAmplitudeIndex 0)) 1))) i = _
      rw [show L (spectralBlockFlatten hr1
          (Pi.single (Sum.inr (spectralCriticalAmplitudeIndex 0)) 1)) =
        scalarHopfStateJoin source.restart_ge_two 0
          (spectralLeadingWeightedNormal source q 0)
          (fun k ↦ spectralLeadingWeightedTangent source q k 0) 0 by
            simpa [L, hr1] using hcolumn]
      rw [spectralBlockUnflatten_stateJoin]
      rcases i with (i | i) | i
      · fin_cases i
        simp [spectralBlockPack, spectralLeadingBlockJacobian,
          spectralGenericBlockJacobian, spectralGenericJ12]
      · simp [spectralBlockPack, spectralLeadingBlockJacobian,
          spectralGenericBlockJacobian, spectralGenericJ12]
      · fin_cases i <;>
          rfl
    · have hcolumn := spectralLeadingStateFDeriv_externalColumn
        source q 1 hfield
      change spectralBlockUnflatten hr1
        (L (spectralBlockFlatten hr1
          (Pi.single (Sum.inr (spectralCriticalAmplitudeIndex 1)) 1))) i = _
      rw [show L (spectralBlockFlatten hr1
          (Pi.single (Sum.inr (spectralCriticalAmplitudeIndex 1)) 1)) =
        scalarHopfStateJoin source.restart_ge_two 0
          (spectralLeadingWeightedNormal source q 1)
          (fun k ↦ spectralLeadingWeightedTangent source q k 1) 0 by
            simpa [L, hr1] using hcolumn]
      rw [spectralBlockUnflatten_stateJoin]
      rcases i with (i | i) | i
      · fin_cases i
        simp [spectralBlockPack, spectralLeadingBlockJacobian,
          spectralGenericBlockJacobian, spectralGenericJ12]
      · simp [spectralBlockPack, spectralLeadingBlockJacobian,
          spectralGenericBlockJacobian, spectralGenericJ12]
      · fin_cases i <;>
          rfl

private theorem spectralMatrixToLin_single_one_apply
    {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    M.toLin' (Pi.single j 1) i = M i j := by
  change M.mulVec (Pi.single j 1) i = M i j
  exact congrFun (Matrix.mulVec_single_one M j) i

/-- In the source parameter, the retained full linearization matrix is
eventually the matrix of the explicit leading-field state derivative. -/
theorem spectralHopfLinearizationInParameter_eventuallyEq_stateDerivativeMatrix
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (fun q ↦ source.hopfCharacteristic.linearization
      (q - source.parameter)) =ᶠ[nhds source.parameter]
        spectralLeadingStateDerivativeMatrix source := by
  have hlinear :=
    spectralHopfLinearizationInParameter_eventuallyEq_stateFDeriv source
  filter_upwards [hlinear] with q hlinear
  ext i j
  have hentry := congrArg
    (fun L : (Fin (r + 3) → ℝ) →L[ℝ] (Fin (r + 3) → ℝ) ↦
      L (Pi.single j 1) i) hlinear
  change source.hopfCharacteristic.linearization
      (q - source.parameter) i j = _
  rw [← spectralMatrixToLin_single_one_apply
    (source.hopfCharacteristic.linearization (q - source.parameter)) i j]
  change (source.hopfCharacteristic.linearization
      (q - source.parameter)).toLin' (Pi.single j 1) i =
    (fderiv ℝ (spectralLeadingStateMap source q)
      (source.germ.equilibrium source.restart_ge_two q))
        (Pi.single j 1) i
  change (source.hopfCharacteristic.linearization
      (q - source.parameter)).toLin' (Pi.single j 1) i =
    (fderiv ℝ (spectralLeadingStateMap source q)
      (source.germ.equilibrium source.restart_ge_two q))
        (Pi.single j 1) i at hentry
  exact hentry

/-- Along the source critical branch, the retained full Hopf
linearization is eventually exactly the explicit block Jacobian after
the fixed state-coordinate permutation. -/
theorem spectralBlockReindex_hopfLinearization_eventuallyEq_leading
    {r : ℕ} (source : SpectralElevatableHopfConfiguration r) :
    (fun q ↦ spectralBlockReindexMatrix
      (Nat.le_trans (by omega : 1 ≤ 2) source.restart_ge_two)
      (source.hopfCharacteristic.linearization
        (q - source.parameter))) =ᶠ[nhds source.parameter]
        spectralLeadingBlockJacobian source := by
  have hlinear :=
    spectralHopfLinearizationInParameter_eventuallyEq_stateDerivativeMatrix
      source
  have hfield :=
    spectralLeadingStateMap_equilibrium_eventually_differentiable source
  have htangent :=
    spectralLeadingTangent_slice_eventually_differentiable source
  filter_upwards [hlinear, hfield, htangent] with q hlinear hfield htangent
  rw [hlinear]
  exact spectralBlockReindex_stateDerivative_eq_leading
    source q hfield htangent

end

end ProofProject
