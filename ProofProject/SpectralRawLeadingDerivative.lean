module

public import ProofProject.SpectralLeadingFullDerivative

@[expose] public section


/-!
# Derivative of the scalar Hopf field before reduction
-/

namespace ProofProject

noncomputable section

open Filter Matrix Polynomial

set_option maxHeartbeats 5000000

/-- The minimal data on which the state derivative of depends. -/
structure SpectralRawLeadingData (r : ℕ) where
  restart_ge_two : 2 ≤ r
  P : ℝ → ℝ[X]
  Q : ℝ → ℝ[X]
  C0 : ℝ
  germ : ScalarHopfLeadingGerm r

namespace SpectralRawLeadingData

def stateMap {r : ℕ} (data : SpectralRawLeadingData r)
    (q : ℝ) (z : Fin (r + 3) → ℝ) : Fin (r + 3) → ℝ :=
  scalarHopfLeadingField data.restart_ge_two data.P data.Q data.C0 data.germ
    (q, z)

def kappa {r : ℕ} (data : SpectralRawLeadingData r) (q : ℝ) : ℝ :=
  2 * (scalarHopfDelta data.germ.coreRoot q).eval
      (data.germ.recovery q) / data.C0

def normalBalance {r : ℕ} (data : SpectralRawLeadingData r)
    (q a : ℝ) : ℝ :=
  ∑ g : Fin 2, data.germ.amplitude q g *
    scalarHopfNormalCoeff data.P data.Q data.germ.externalRoot q a g

def pLinear {r : ℕ} (data : SpectralRawLeadingData r) (q : ℝ) : ℝ :=
  deriv (fun t ↦ data.normalBalance q (data.germ.recovery q + t)) 0

def qLinear {r : ℕ} (data : SpectralRawLeadingData r) (q : ℝ)
    (j : Fin (r - 1)) : ℝ :=
  ∑ g : Fin 2, data.germ.amplitude q g *
    deriv (fun t ↦ data.germ.tangent q
      (data.germ.recovery q + t) g j) 0

def weightedNormal {r : ℕ} (data : SpectralRawLeadingData r)
    (q : ℝ) (g : Fin 2) : ℝ :=
  data.germ.amplitude q g *
    scalarHopfNormalCoeff data.P data.Q data.germ.externalRoot q
      (data.germ.recovery q) g

def weightedTangent {r : ℕ} (data : SpectralRawLeadingData r)
    (q : ℝ) (j : Fin (r - 1)) (g : Fin 2) : ℝ :=
  data.germ.amplitude q g *
    data.germ.tangent q (data.germ.recovery q) g j

def ell {r : ℕ} (data : SpectralRawLeadingData r)
    (q : ℝ) (h : Fin 2) : ℝ :=
  scalarHopfEll data.germ.coreRoot data.germ.externalRoot data.C0 q
    (data.germ.recovery q) h

def dLinear {r : ℕ} (data : SpectralRawLeadingData r)
    (q : ℝ) (h : Fin 2) (j : Fin (r - 1)) : ℝ :=
  scalarHopfDApply data.restart_ge_two data.germ.coreRoot
    data.germ.externalRoot data.C0 q h (Pi.single j 1)

def blockJacobian {r : ℕ} (data : SpectralRawLeadingData r)
    (q : ℝ) :
    Matrix ((Fin 1 ⊕ Fin (r - 1)) ⊕ Fin 3)
      ((Fin 1 ⊕ Fin (r - 1)) ⊕ Fin 3) ℝ :=
  spectralGenericBlockJacobian
    (data.kappa q) (data.pLinear q) (data.qLinear q)
    (data.weightedNormal q) (data.weightedTangent q)
    (data.ell q) (data.dLinear q)

def stateDerivativeMatrix {r : ℕ}
    (data : SpectralRawLeadingData r) (q : ℝ) :
    Matrix (Fin (r + 3)) (Fin (r + 3)) ℝ :=
  LinearMap.toMatrix'
    (fderiv ℝ (data.stateMap q)
      (data.germ.equilibrium data.restart_ge_two q)).toLinearMap

@[simp] theorem stateDerivativeMatrix_toLin {r : ℕ}
    (data : SpectralRawLeadingData r) (q : ℝ) :
    (data.stateDerivativeMatrix q).toLin' =
      (fderiv ℝ (data.stateMap q)
        (data.germ.equilibrium data.restart_ge_two q)).toLinearMap := by
  simp [stateDerivativeMatrix]

/-- The actual derivative matrix germ in the centered parameter. -/
def centeredStateDerivativeMatrix {r : ℕ}
    (data : SpectralRawLeadingData r) (parameter mu : ℝ) :
    Matrix (Fin (r + 3)) (Fin (r + 3)) ℝ :=
  data.stateDerivativeMatrix (parameter + mu)

/-- Centering the state variable converts back from the actual derivative
matrix without any auxiliary family or characteristic assumption. -/
theorem parameterizedStateFDeriv_centered_eq_matrix {r : ℕ}
    (data : SpectralRawLeadingData r) (parameter mu : ℝ) :
    parameterizedStateFDeriv
        (fun mux ↦ data.stateMap (parameter + mux.1)
          (data.germ.equilibrium data.restart_ge_two
              (parameter + mux.1) + mux.2)) mu =
      (((data.centeredStateDerivativeMatrix parameter mu).toLin'
        ).toContinuousLinearMap) := by
  unfold parameterizedStateFDeriv centeredStateDerivativeMatrix
  change fderiv ℝ
      (fun x ↦ data.stateMap (parameter + mu)
        (data.germ.equilibrium data.restart_ge_two (parameter + mu) + x)) 0 = _
  rw [fderiv_comp_add_left]
  simp only [add_zero]
  rw [stateDerivativeMatrix_toLin]
  ext x
  rfl

/-- Joint analyticity yields differentiability of every nearby fixed-
parameter state slice along the analytic equilibrium graph. -/
theorem stateMap_equilibrium_eventually_differentiable {r : ℕ}
    (data : SpectralRawLeadingData r) (parameter : ℝ)
    (hfield : AnalyticAt ℝ (fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
      data.stateMap qz.1 qz.2)
      (parameter, data.germ.equilibrium data.restart_ge_two parameter))
    (hequilibrium : AnalyticAt ℝ
      (data.germ.equilibrium data.restart_ge_two) parameter) :
    ∀ᶠ q in nhds parameter,
      DifferentiableAt ℝ (data.stateMap q)
        (data.germ.equilibrium data.restart_ge_two q) := by
  have hgraph : Tendsto
      (fun q ↦ (q, data.germ.equilibrium data.restart_ge_two q))
      (nhds parameter)
      (nhds (parameter,
        data.germ.equilibrium data.restart_ge_two parameter)) :=
    tendsto_id.prodMk_nhds hequilibrium.continuousAt
  have hnear := hgraph.eventually hfield.eventually_analyticAt
  filter_upwards [hnear] with q hq
  have hinsert : AnalyticAt ℝ
      (fun z : Fin (r + 3) → ℝ ↦ (q, z))
      (data.germ.equilibrium data.restart_ge_two q) :=
    analyticAt_const.prod analyticAt_id
  change DifferentiableAt ℝ
    ((fun qz : ℝ × (Fin (r + 3) → ℝ) ↦
      data.stateMap qz.1 qz.2) ∘ fun z ↦ (q, z)) _
  exact (hq.comp hinsert).differentiableAt

/-- The recovery derivative of the weighted tangent sum. -/
theorem tangentSum_hasDerivAt_qLinear {r : ℕ}
    (data : SpectralRawLeadingData r) (q : ℝ)
    (j : Fin (r - 1))
    (htangent : ∀ g : Fin 2,
      DifferentiableAt ℝ (fun a ↦ data.germ.tangent q a g j)
        (data.germ.recovery q)) :
    HasDerivAt
      (fun t ↦ ∑ g : Fin 2, data.germ.amplitude q g *
        data.germ.tangent q (data.germ.recovery q + t) g j)
      (data.qLinear q j) 0 := by
  unfold qLinear
  have hsum := HasDerivAt.sum
    (u := (Finset.univ : Finset (Fin 2))) fun g _ ↦ by
      have harg : DifferentiableAt ℝ
          (fun t : ℝ ↦ data.germ.recovery q + t) 0 := by fun_prop
      have hout : DifferentiableAt ℝ
          (fun a ↦ data.germ.tangent q a g j)
          (data.germ.recovery q + 0) := by
        simpa using htangent g
      have hcomp := hout.comp 0 harg
      change DifferentiableAt ℝ
        (fun t : ℝ ↦ data.germ.tangent q
          (data.germ.recovery q + t) g j) 0 at hcomp
      exact hcomp.hasDerivAt.const_mul (data.germ.amplitude q g)
  change HasDerivAt
    (fun t ↦ ∑ g : Fin 2, data.germ.amplitude q g *
      data.germ.tangent q (data.germ.recovery q + t) g j)
    (∑ g : Fin 2, data.germ.amplitude q g *
      deriv (fun t ↦ data.germ.tangent q
        (data.germ.recovery q + t) g j) 0) 0 at hsum
  exact hsum

private theorem fderiv_apply_eq_of_hasDerivAt_add_smul_raw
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

/-- Recovery-coordinate column of the raw leading-field derivative. -/
theorem stateFDeriv_recoveryColumn {r : ℕ}
    (data : SpectralRawLeadingData r) (q : ℝ)
    (hfield : DifferentiableAt ℝ (data.stateMap q)
      (data.germ.equilibrium data.restart_ge_two q))
    (htangent : ∀ g : Fin 2, ∀ j : Fin (r - 1),
      DifferentiableAt ℝ (fun a ↦ data.germ.tangent q a g j)
        (data.germ.recovery q)) :
    fderiv ℝ (data.stateMap q)
        (data.germ.equilibrium data.restart_ge_two q)
        (spectralBlockFlatten
          (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
          (Pi.single (Sum.inl (Sum.inl (0 : Fin 1))) 1)) =
      scalarHopfStateJoin data.restart_ge_two 0
        (data.pLinear q) (data.qLinear q) 0 := by
  let F := data.stateMap q
  let x := data.germ.equilibrium data.restart_ge_two q
  let v := spectralBlockFlatten
    (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
    (Pi.single (Sum.inl (Sum.inl (0 : Fin 1))) 1)
  let w := scalarHopfStateJoin data.restart_ge_two 0
    (data.pLinear q) (data.qLinear q) 0
  let line : ℝ → (Fin (r + 3) → ℝ) := fun t ↦ x + t • v
  let tuple : ℝ →
      ((ℝ × ℝ) × ((Fin (r - 1) → ℝ) × (Fin 2 → ℝ))) := fun t ↦
    ((0, data.normalBalance q (data.germ.recovery q + t)),
    ((fun j ↦ data.germ.criticalB q j +
      ∑ g : Fin 2, data.germ.amplitude q g *
        data.germ.tangent q (data.germ.recovery q + t) g j),
    (fun h ↦ 2 + scalarHopfDApply data.restart_ge_two
      data.germ.coreRoot data.germ.externalRoot data.C0 q h
        (data.germ.criticalB q))))
  let rhs : ℝ → (Fin (r + 3) → ℝ) := fun t ↦
    scalarHopfStateJoinCLM data.restart_ge_two (tuple t)
  have hstate : HasDerivAt line v 0 := by
    simpa [line] using
      ((hasDerivAt_id (x := (0 : ℝ))).smul_const v).const_add x
  have hcomp : HasDerivAt (F ∘ line) (fderiv ℝ F x v) 0 :=
    hfield.hasFDerivAt.comp_hasDerivAt_of_eq 0 hstate (by simp [line, x])
  have hxA : scalarHopfStateA x = data.germ.recovery q := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxU : scalarHopfStateU x = 0 := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxB : scalarHopfStateB x = data.germ.criticalB q := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxPhi : scalarHopfStatePhi x = 0 := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hvA : scalarHopfStateA v = 1 := by
    change scalarHopfStateA (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
      (Pi.single (Sum.inl (Sum.inl (0 : Fin 1))) 1)) = 1
    rw [scalarHopfStateA_blockFlatten data.restart_ge_two]
    simp
  have hvU : scalarHopfStateU v = 0 := by
    change scalarHopfStateU (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
      (Pi.single (Sum.inl (Sum.inl (0 : Fin 1))) 1)) = 0
    rw [scalarHopfStateU_blockFlatten data.restart_ge_two]
    simp
  have hvB : scalarHopfStateB v = 0 := by
    change scalarHopfStateB (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
      (Pi.single (Sum.inl (Sum.inl (0 : Fin 1))) 1)) = 0
    rw [scalarHopfStateB_blockFlatten data.restart_ge_two]
    funext j
    simp
  have hvPhi : scalarHopfStatePhi v = 0 := by
    change scalarHopfStatePhi (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
      (Pi.single (Sum.inl (Sum.inl (0 : Fin 1))) 1)) = 0
    rw [scalarHopfStatePhi_blockFlatten data.restart_ge_two]
    funext g
    fin_cases g <;> simp
  have hlineA (t : ℝ) : scalarHopfStateA (line t) =
      data.germ.recovery q + t := by
    change scalarHopfStateA x + t * scalarHopfStateA v = _
    rw [hxA, hvA]
    ring
  have hlineU (t : ℝ) : scalarHopfStateU (line t) = 0 := by
    change scalarHopfStateU x + t * scalarHopfStateU v = 0
    rw [hxU, hvU]
    ring
  have hlineB (t : ℝ) : scalarHopfStateB (line t) =
      data.germ.criticalB q := by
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
    simp only [F, Function.comp_apply, stateMap, scalarHopfLeadingField]
    rw [hlineA, hlineU, hlineB, hlinePhi]
    simp [rhs, tuple, normalBalance, Fin.sum_univ_two]
  rw [hformula] at hcomp
  have hnormalDiff : DifferentiableAt ℝ
      (fun t ↦ data.normalBalance q (data.germ.recovery q + t)) 0 := by
    have hu := (hasDerivAt_pi.1 hcomp (1 : Fin (r + 3))).differentiableAt
    change DifferentiableAt ℝ (fun t ↦ scalarHopfStateU (rhs t)) 0 at hu
    simpa [rhs, tuple] using hu
  have hnormal : HasDerivAt
      (fun t ↦ data.normalBalance q (data.germ.recovery q + t))
      (data.pLinear q) 0 := by
    simpa [pLinear] using hnormalDiff.hasDerivAt
  have hB : HasDerivAt
      (fun t ↦ fun j : Fin (r - 1) ↦ data.germ.criticalB q j +
        ∑ g : Fin 2, data.germ.amplitude q g *
          data.germ.tangent q (data.germ.recovery q + t) g j)
      (data.qLinear q) 0 := by
    apply hasDerivAt_pi.2
    intro j
    simpa using
      (data.tangentSum_hasDerivAt_qLinear q j (fun g ↦ htangent g j)).const_add
        (data.germ.criticalB q j)
  have hphi : HasDerivAt
      (fun _t : ℝ ↦ fun h : Fin 2 ↦ 2 +
        scalarHopfDApply data.restart_ge_two data.germ.coreRoot
          data.germ.externalRoot data.C0 q h (data.germ.criticalB q)) 0 0 :=
    hasDerivAt_const (x := (0 : ℝ)) _
  have htuple : HasDerivAt tuple
      (((0 : ℝ), data.pLinear q), (data.qLinear q, 0)) 0 := by
    dsimp only [tuple]
    exact (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))).prodMk
      hnormal |>.prodMk (hB.prodMk hphi)
  have hjoined := (scalarHopfStateJoinCLM data.restart_ge_two).hasFDerivAt
    |>.comp_hasDerivAt 0 htuple
  have htarget : HasDerivAt rhs w 0 := by
    change HasDerivAt ((scalarHopfStateJoinCLM data.restart_ge_two) ∘ tuple) w 0
    simpa [w] using hjoined
  exact hcomp.unique htarget

/-- A factor-normal column of the raw leading-field derivative. -/
theorem stateFDeriv_factorColumn {r : ℕ}
    (data : SpectralRawLeadingData r) (q : ℝ)
    (j : Fin (r - 1))
    (hfield : DifferentiableAt ℝ (data.stateMap q)
      (data.germ.equilibrium data.restart_ge_two q)) :
    fderiv ℝ (data.stateMap q)
        (data.germ.equilibrium data.restart_ge_two q)
        (spectralBlockFlatten
          (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
          (Pi.single (Sum.inl (Sum.inr j)) 1)) =
      scalarHopfStateJoin data.restart_ge_two 0 0 (Pi.single j 1)
        (fun h ↦ data.dLinear q h j) := by
  let F := data.stateMap q
  let x := data.germ.equilibrium data.restart_ge_two q
  let e : Fin (r - 1) → ℝ := Pi.single j 1
  let v := spectralBlockFlatten
    (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
    (Pi.single (Sum.inl (Sum.inr j)) 1)
  let w := scalarHopfStateJoin data.restart_ge_two 0 0 e
    (fun h ↦ data.dLinear q h j)
  let line : ℝ → (Fin (r + 3) → ℝ) := fun t ↦ x + t • v
  have hxA : scalarHopfStateA x = data.germ.recovery q := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxU : scalarHopfStateU x = 0 := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxB : scalarHopfStateB x = data.germ.criticalB q := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxPhi : scalarHopfStatePhi x = 0 := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hvA : scalarHopfStateA v = 0 := by
    change scalarHopfStateA (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
      (Pi.single (Sum.inl (Sum.inr j)) 1)) = 0
    rw [scalarHopfStateA_blockFlatten data.restart_ge_two]
    simp
  have hvU : scalarHopfStateU v = 0 := by
    change scalarHopfStateU (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
      (Pi.single (Sum.inl (Sum.inr j)) 1)) = 0
    rw [scalarHopfStateU_blockFlatten data.restart_ge_two]
    simp
  have hvB : scalarHopfStateB v = e := by
    change scalarHopfStateB (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
      (Pi.single (Sum.inl (Sum.inr j)) 1)) = e
    rw [scalarHopfStateB_blockFlatten data.restart_ge_two]
    funext k
    simp [e, Pi.single_apply]
  have hvPhi : scalarHopfStatePhi v = 0 := by
    change scalarHopfStatePhi (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
      (Pi.single (Sum.inl (Sum.inr j)) 1)) = 0
    rw [scalarHopfStatePhi_blockFlatten data.restart_ge_two]
    funext g
    fin_cases g <;> simp
  have hlineA (t : ℝ) : scalarHopfStateA (line t) =
      data.germ.recovery q := by
    change scalarHopfStateA x + t * scalarHopfStateA v = _
    rw [hxA, hvA]
    ring
  have hlineU (t : ℝ) : scalarHopfStateU (line t) = 0 := by
    change scalarHopfStateU x + t * scalarHopfStateU v = 0
    rw [hxU, hvU]
    ring
  have hlineB (t : ℝ) : scalarHopfStateB (line t) =
      data.germ.criticalB q + t • e := by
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
    ((0, data.normalBalance q (data.germ.recovery q)),
    ((data.germ.criticalB q + t • e +
      fun k ↦ ∑ g : Fin 2, data.germ.amplitude q g *
        data.germ.tangent q (data.germ.recovery q) g k),
    (fun h ↦ 2 + scalarHopfDApply data.restart_ge_two
      data.germ.coreRoot data.germ.externalRoot data.C0 q h
        (data.germ.criticalB q + t • e))))
  have hformula : (fun t : ℝ ↦ F (line t)) =
      fun t ↦ scalarHopfStateJoinCLM data.restart_ge_two (tuple t) := by
    funext t
    simp only [F, stateMap, scalarHopfLeadingField]
    rw [hlineA, hlineU, hlineB, hlinePhi]
    simp [tuple, normalBalance, Fin.sum_univ_two]
    congr 1
  have he : HasDerivAt (fun t : ℝ ↦ data.germ.criticalB q + t • e)
      e 0 := by
    simpa using ((hasDerivAt_id (x := (0 : ℝ))).smul_const e).const_add
      (data.germ.criticalB q)
  have hBout : HasDerivAt
      (fun t : ℝ ↦ data.germ.criticalB q + t • e +
        fun k ↦ ∑ g : Fin 2, data.germ.amplitude q g *
          data.germ.tangent q (data.germ.recovery q) g k) e 0 :=
    he.add_const _
  have hphi : HasDerivAt
      (fun t : ℝ ↦ fun h : Fin 2 ↦ 2 + scalarHopfDApply
        data.restart_ge_two data.germ.coreRoot data.germ.externalRoot data.C0
          q h (data.germ.criticalB q + t • e))
      (fun h ↦ data.dLinear q h j) 0 := by
    apply hasDerivAt_pi.2
    intro h
    let Dmap := scalarHopfDApplyLinearMap data.restart_ge_two
      data.germ.coreRoot data.germ.externalRoot data.C0 q h
    have hD := Dmap.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 he
    have hD' := hD.const_add 2
    change HasDerivAt
      (fun t : ℝ ↦ 2 + scalarHopfDApply data.restart_ge_two
        data.germ.coreRoot data.germ.externalRoot data.C0 q h
          (data.germ.criticalB q + t • e))
      (scalarHopfDApply data.restart_ge_two data.germ.coreRoot
        data.germ.externalRoot data.C0 q h e) 0 at hD'
    simpa [e, dLinear] using hD'
  have htuple : HasDerivAt tuple
      ((0, 0), (e, fun h ↦ data.dLinear q h j)) 0 := by
    dsimp only [tuple]
    exact ((hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))).prodMk
      (hasDerivAt_const (x := (0 : ℝ))
        (c := data.normalBalance q (data.germ.recovery q)))).prodMk
          (hBout.prodMk hphi)
  have hjoined := (scalarHopfStateJoinCLM data.restart_ge_two).hasFDerivAt
    |>.comp_hasDerivAt 0 htuple
  have htarget : HasDerivAt (fun t : ℝ ↦ F (line t)) w 0 := by
    rw [hformula]
    change HasDerivAt ((scalarHopfStateJoinCLM data.restart_ge_two) ∘ tuple) w 0
    simpa [w, e] using hjoined
  simpa [F, x, v, w, e, line] using
    (fderiv_apply_eq_of_hasDerivAt_add_smul_raw hfield htarget)

/-- Intrinsic-normal column of the raw leading-field derivative. -/
theorem stateFDeriv_intrinsicColumn {r : ℕ}
    (data : SpectralRawLeadingData r) (q : ℝ)
    (hfield : DifferentiableAt ℝ (data.stateMap q)
      (data.germ.equilibrium data.restart_ge_two q)) :
    fderiv ℝ (data.stateMap q)
        (data.germ.equilibrium data.restart_ge_two q)
        (spectralBlockFlatten
          (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
          (Pi.single (Sum.inr (0 : Fin 3)) 1)) =
      scalarHopfStateJoin data.restart_ge_two
        (data.kappa q) 1 0 (data.ell q) := by
  let F := data.stateMap q
  let x := data.germ.equilibrium data.restart_ge_two q
  let v := spectralBlockFlatten
    (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
    (Pi.single (Sum.inr (0 : Fin 3)) 1)
  let w := scalarHopfStateJoin data.restart_ge_two
    (data.kappa q) 1 0 (data.ell q)
  let line : ℝ → (Fin (r + 3) → ℝ) := fun t ↦ x + t • v
  have hxA : scalarHopfStateA x = data.germ.recovery q := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxU : scalarHopfStateU x = 0 := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxB : scalarHopfStateB x = data.germ.criticalB q := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxPhi : scalarHopfStatePhi x = 0 := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hvA : scalarHopfStateA v = 0 := by
    change scalarHopfStateA (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
      (Pi.single (Sum.inr (0 : Fin 3)) 1)) = 0
    rw [scalarHopfStateA_blockFlatten data.restart_ge_two]
    simp
  have hvU : scalarHopfStateU v = 1 := by
    change scalarHopfStateU (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
      (Pi.single (Sum.inr (0 : Fin 3)) 1)) = 1
    rw [scalarHopfStateU_blockFlatten data.restart_ge_two]
    simp
  have hvB : scalarHopfStateB v = 0 := by
    change scalarHopfStateB (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
      (Pi.single (Sum.inr (0 : Fin 3)) 1)) = 0
    rw [scalarHopfStateB_blockFlatten data.restart_ge_two]
    funext j
    simp
  have hvPhi : scalarHopfStatePhi v = 0 := by
    change scalarHopfStatePhi (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
      (Pi.single (Sum.inr (0 : Fin 3)) 1)) = 0
    rw [scalarHopfStatePhi_blockFlatten data.restart_ge_two]
    funext g
    fin_cases g <;> simp
  have hlineA (t : ℝ) : scalarHopfStateA (line t) =
      data.germ.recovery q := by
    change scalarHopfStateA x + t * scalarHopfStateA v = _
    rw [hxA, hvA]
    ring
  have hlineU (t : ℝ) : scalarHopfStateU (line t) = t := by
    change scalarHopfStateU x + t * scalarHopfStateU v = t
    rw [hxU, hvU]
    ring
  have hlineB (t : ℝ) : scalarHopfStateB (line t) =
      data.germ.criticalB q := by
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
    ((data.kappa q * t,
      t + data.germ.beta (q, data.germ.recovery q) * t ^ 2 +
        data.normalBalance q (data.germ.recovery q)),
    ((fun j ↦ data.germ.criticalB q j +
      data.germ.qTwo (q, data.germ.recovery q) j * t ^ 2 +
      ∑ g : Fin 2, data.germ.amplitude q g *
        data.germ.tangent q (data.germ.recovery q) g j),
    (fun h ↦ 2 + data.ell q h * t +
      scalarHopfDApply data.restart_ge_two data.germ.coreRoot
        data.germ.externalRoot data.C0 q h (data.germ.criticalB q))))
  have hformula : (fun t : ℝ ↦ F (line t)) =
      fun t ↦ scalarHopfStateJoinCLM data.restart_ge_two (tuple t) := by
    funext t
    simp only [F, stateMap, scalarHopfLeadingField]
    rw [hlineA, hlineU, hlineB, hlinePhi]
    simp [tuple, kappa, ell, normalBalance, Fin.sum_univ_two]
  have ht : HasDerivAt (fun t : ℝ ↦ t) 1 0 :=
    hasDerivAt_id (x := (0 : ℝ))
  have hkappa : HasDerivAt (fun t : ℝ ↦ data.kappa q * t)
      (data.kappa q) 0 := by
    simpa using ht.const_mul (data.kappa q)
  have hu : HasDerivAt
      (fun t : ℝ ↦ t + data.germ.beta
        (q, data.germ.recovery q) * t ^ 2 +
          data.normalBalance q (data.germ.recovery q)) 1 0 := by
    have hsq := ht.pow 2
    have hbeta := hsq.const_mul
      (data.germ.beta (q, data.germ.recovery q))
    simpa using (ht.add hbeta).add_const
      (data.normalBalance q (data.germ.recovery q))
  have hB : HasDerivAt
      (fun t : ℝ ↦ fun j : Fin (r - 1) ↦ data.germ.criticalB q j +
        data.germ.qTwo (q, data.germ.recovery q) j * t ^ 2 +
        ∑ g : Fin 2, data.germ.amplitude q g *
          data.germ.tangent q (data.germ.recovery q) g j) 0 0 := by
    apply hasDerivAt_pi.2
    intro j
    have hsq := ht.pow 2
    have hquad := hsq.const_mul
      (data.germ.qTwo (q, data.germ.recovery q) j)
    simpa using hquad.const_add (data.germ.criticalB q j) |>.add_const
      (∑ g : Fin 2, data.germ.amplitude q g *
        data.germ.tangent q (data.germ.recovery q) g j)
  have hphi : HasDerivAt
      (fun t : ℝ ↦ fun h : Fin 2 ↦ 2 + data.ell q h * t +
        scalarHopfDApply data.restart_ge_two data.germ.coreRoot
          data.germ.externalRoot data.C0 q h (data.germ.criticalB q))
      (data.ell q) 0 := by
    apply hasDerivAt_pi.2
    intro h
    simpa using (ht.const_mul (data.ell q h)).const_add 2 |>.add_const
      (scalarHopfDApply data.restart_ge_two data.germ.coreRoot
        data.germ.externalRoot data.C0 q h (data.germ.criticalB q))
  have htuple : HasDerivAt tuple
      ((data.kappa q, 1), (0, data.ell q)) 0 := by
    dsimp only [tuple]
    exact (hkappa.prodMk hu).prodMk (hB.prodMk hphi)
  have hjoined := (scalarHopfStateJoinCLM data.restart_ge_two).hasFDerivAt
    |>.comp_hasDerivAt 0 htuple
  have htarget : HasDerivAt (fun t : ℝ ↦ F (line t)) w 0 := by
    rw [hformula]
    change HasDerivAt ((scalarHopfStateJoinCLM data.restart_ge_two) ∘ tuple) w 0
    simpa [w] using hjoined
  simpa [F, x, v, w, line] using
    (fderiv_apply_eq_of_hasDerivAt_add_smul_raw hfield htarget)

private theorem hasDerivAt_finTwo_sum_mul_exp_single_raw
    (a : Fin 2 → ℝ) (g : Fin 2) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ h : Fin 2,
        a h * Real.exp (t * ((Pi.single g (1 : ℝ) : Fin 2 → ℝ) h)))
      (a g) 0 := by
  fin_cases g
  · have h := (Real.hasDerivAt_exp (0 : ℝ)).const_mul (a 0)
    have h' := h.add_const (a 1)
    simpa [Fin.sum_univ_two, Pi.single_apply] using h'
  · have h := (Real.hasDerivAt_exp (0 : ℝ)).const_mul (a 1)
    have h' := h.const_add (a 0)
    simpa [Fin.sum_univ_two, Pi.single_apply] using h'

/-- An external logarithmic-amplitude column of the raw derivative. -/
theorem stateFDeriv_externalColumn {r : ℕ}
    (data : SpectralRawLeadingData r) (q : ℝ) (g : Fin 2)
    (hfield : DifferentiableAt ℝ (data.stateMap q)
      (data.germ.equilibrium data.restart_ge_two q)) :
    fderiv ℝ (data.stateMap q)
        (data.germ.equilibrium data.restart_ge_two q)
        (spectralBlockFlatten
          (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
          (Pi.single (Sum.inr (spectralCriticalAmplitudeIndex g)) 1)) =
      scalarHopfStateJoin data.restart_ge_two 0
        (data.weightedNormal q g)
        (fun j ↦ data.weightedTangent q j g) 0 := by
  let F := data.stateMap q
  let x := data.germ.equilibrium data.restart_ge_two q
  let e : Fin 2 → ℝ := Pi.single g 1
  let v := spectralBlockFlatten
    (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
    (Pi.single (Sum.inr (spectralCriticalAmplitudeIndex g)) 1)
  let w := scalarHopfStateJoin data.restart_ge_two 0
    (data.weightedNormal q g) (fun j ↦ data.weightedTangent q j g) 0
  let line : ℝ → (Fin (r + 3) → ℝ) := fun t ↦ x + t • v
  have hxA : scalarHopfStateA x = data.germ.recovery q := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxU : scalarHopfStateU x = 0 := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxB : scalarHopfStateB x = data.germ.criticalB q := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hxPhi : scalarHopfStatePhi x = 0 := by
    simp [x, ScalarHopfLeadingGerm.equilibrium]
  have hvA : scalarHopfStateA v = 0 := by
    change scalarHopfStateA (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
      (Pi.single (Sum.inr (spectralCriticalAmplitudeIndex g)) 1)) = 0
    rw [scalarHopfStateA_blockFlatten data.restart_ge_two]
    simp
  have hvU : scalarHopfStateU v = 0 := by
    change scalarHopfStateU (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
      (Pi.single (Sum.inr (spectralCriticalAmplitudeIndex g)) 1)) = 0
    rw [scalarHopfStateU_blockFlatten data.restart_ge_two]
    fin_cases g <;> simp [spectralCriticalAmplitudeIndex]
  have hvB : scalarHopfStateB v = 0 := by
    change scalarHopfStateB (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
      (Pi.single (Sum.inr (spectralCriticalAmplitudeIndex g)) 1)) = 0
    rw [scalarHopfStateB_blockFlatten data.restart_ge_two]
    funext j
    simp
  have hvPhi : scalarHopfStatePhi v = e := by
    change scalarHopfStatePhi (spectralBlockFlatten
      (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
      (Pi.single (Sum.inr (spectralCriticalAmplitudeIndex g)) 1)) = e
    rw [scalarHopfStatePhi_blockFlatten data.restart_ge_two]
    funext h
    fin_cases g <;> fin_cases h <;>
      simp [e, spectralCriticalAmplitudeIndex]
  have hlineA (t : ℝ) : scalarHopfStateA (line t) =
      data.germ.recovery q := by
    change scalarHopfStateA x + t * scalarHopfStateA v = _
    rw [hxA, hvA]
    ring
  have hlineU (t : ℝ) : scalarHopfStateU (line t) = 0 := by
    change scalarHopfStateU x + t * scalarHopfStateU v = 0
    rw [hxU, hvU]
    ring
  have hlineB (t : ℝ) : scalarHopfStateB (line t) =
      data.germ.criticalB q := by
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
      (data.germ.amplitude q h * scalarHopfNormalCoeff data.P data.Q
        data.germ.externalRoot q (data.germ.recovery q) h) *
          Real.exp (t * e h)),
    ((fun j ↦ data.germ.criticalB q j + ∑ h : Fin 2,
      (data.germ.amplitude q h *
        data.germ.tangent q (data.germ.recovery q) h j) *
          Real.exp (t * e h)),
    (fun h ↦ 2 + scalarHopfDApply data.restart_ge_two
      data.germ.coreRoot data.germ.externalRoot data.C0 q h
        (data.germ.criticalB q))))
  have hformula : (fun t : ℝ ↦ F (line t)) =
      fun t ↦ scalarHopfStateJoinCLM data.restart_ge_two (tuple t) := by
    funext t
    simp only [F, stateMap, scalarHopfLeadingField]
    rw [hlineA, hlineU, hlineB, hlinePhi]
    simp [tuple, Fin.sum_univ_two]
    congr 1
    · ring
    · funext j
      ring
  have hnormal : HasDerivAt
      (fun t : ℝ ↦ ∑ h : Fin 2,
        (data.germ.amplitude q h * scalarHopfNormalCoeff data.P data.Q
          data.germ.externalRoot q (data.germ.recovery q) h) *
            Real.exp (t * e h))
      (data.weightedNormal q g) 0 := by
    simpa [e, weightedNormal] using
      hasDerivAt_finTwo_sum_mul_exp_single_raw
        (fun h ↦ data.germ.amplitude q h *
          scalarHopfNormalCoeff data.P data.Q data.germ.externalRoot q
            (data.germ.recovery q) h) g
  have hB : HasDerivAt
      (fun t : ℝ ↦ fun j : Fin (r - 1) ↦ data.germ.criticalB q j +
        ∑ h : Fin 2, (data.germ.amplitude q h *
          data.germ.tangent q (data.germ.recovery q) h j) *
            Real.exp (t * e h))
      (fun j ↦ data.weightedTangent q j g) 0 := by
    apply hasDerivAt_pi.2
    intro j
    have hsum := hasDerivAt_finTwo_sum_mul_exp_single_raw
      (fun h ↦ data.germ.amplitude q h *
        data.germ.tangent q (data.germ.recovery q) h j) g
    simpa [e, weightedTangent] using
      hsum.const_add (data.germ.criticalB q j)
  have htuple : HasDerivAt tuple
      ((0, data.weightedNormal q g),
        ((fun j ↦ data.weightedTangent q j g), 0)) 0 := by
    dsimp only [tuple]
    exact ((hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ))).prodMk
      hnormal).prodMk
        (hB.prodMk (hasDerivAt_const (x := (0 : ℝ)) _))
  have hjoined := (scalarHopfStateJoinCLM data.restart_ge_two).hasFDerivAt
    |>.comp_hasDerivAt 0 htuple
  have htarget : HasDerivAt (fun t : ℝ ↦ F (line t)) w 0 := by
    rw [hformula]
    change HasDerivAt ((scalarHopfStateJoinCLM data.restart_ge_two) ∘ tuple) w 0
    simpa [w] using hjoined
  simpa [F, x, v, w, line] using
    (fderiv_apply_eq_of_hasDerivAt_add_smul_raw hfield htarget)

/-- The raw derivative, after the exact flattened-to-coordinate
permutation, is the generic block Jacobian. -/
theorem blockReindex_stateDerivative_eq_blockJacobian {r : ℕ}
    (data : SpectralRawLeadingData r) (q : ℝ)
    (hfield : DifferentiableAt ℝ (data.stateMap q)
      (data.germ.equilibrium data.restart_ge_two q))
    (htangent : ∀ g : Fin 2, ∀ j : Fin (r - 1),
      DifferentiableAt ℝ (fun a ↦ data.germ.tangent q a g j)
        (data.germ.recovery q)) :
    spectralBlockReindexMatrix
        (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
        (data.stateDerivativeMatrix q) = data.blockJacobian q := by
  let hr1 : 1 ≤ r :=
    Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two
  let L := fderiv ℝ (data.stateMap q)
    (data.germ.equilibrium data.restart_ge_two q)
  ext i j
  simp only [spectralBlockReindexMatrix, Matrix.reindex_apply,
    Matrix.submatrix_apply, stateDerivativeMatrix,
    LinearMap.toMatrix'_apply, Equiv.symm_symm]
  rw [← spectralBlockFlatten_single hr1 j]
  change spectralBlockUnflatten hr1
      (L (spectralBlockFlatten hr1 (Pi.single j 1))) i = _
  rcases j with (j | j) | j
  · fin_cases j
    have hcolumn := data.stateFDeriv_recoveryColumn q hfield htangent
    change spectralBlockUnflatten hr1
      (L (spectralBlockFlatten hr1
        (Pi.single (Sum.inl (Sum.inl (0 : Fin 1))) 1))) i = _
    rw [show L (spectralBlockFlatten hr1
        (Pi.single (Sum.inl (Sum.inl (0 : Fin 1))) 1)) =
      scalarHopfStateJoin data.restart_ge_two 0
        (data.pLinear q) (data.qLinear q) 0 by
          simpa [L, hr1] using hcolumn]
    rw [spectralBlockUnflatten_stateJoin]
    rcases i with (i | i) | i
    · fin_cases i
      simp [spectralBlockPack, blockJacobian,
        spectralGenericBlockJacobian, spectralGenericJ11]
    · simp [spectralBlockPack, blockJacobian,
        spectralGenericBlockJacobian, spectralGenericJ11]
    · fin_cases i <;>
        simp [spectralBlockPack, blockJacobian,
          spectralGenericBlockJacobian, spectralGenericJ21]
  · have hcolumn := data.stateFDeriv_factorColumn q j hfield
    change spectralBlockUnflatten hr1
      (L (spectralBlockFlatten hr1
        (Pi.single (Sum.inl (Sum.inr j)) 1))) i = _
    rw [show L (spectralBlockFlatten hr1
        (Pi.single (Sum.inl (Sum.inr j)) 1)) =
      scalarHopfStateJoin data.restart_ge_two 0 0 (Pi.single j 1)
        (fun h ↦ data.dLinear q h j) by
          simpa [L, hr1] using hcolumn]
    rw [spectralBlockUnflatten_stateJoin]
    rcases i with (i | i) | i
    · fin_cases i
      simp [spectralBlockPack, blockJacobian,
        spectralGenericBlockJacobian, spectralGenericJ11]
    · simp [spectralBlockPack, blockJacobian,
        spectralGenericBlockJacobian, spectralGenericJ11,
        Pi.single_apply]
    · fin_cases i <;>
        simp [spectralBlockPack, blockJacobian,
          spectralGenericBlockJacobian, spectralGenericJ21]
  · fin_cases j
    · have hcolumn := data.stateFDeriv_intrinsicColumn q hfield
      change spectralBlockUnflatten hr1
        (L (spectralBlockFlatten hr1
          (Pi.single (Sum.inr (0 : Fin 3)) 1))) i = _
      rw [show L (spectralBlockFlatten hr1
          (Pi.single (Sum.inr (0 : Fin 3)) 1)) =
        scalarHopfStateJoin data.restart_ge_two
          (data.kappa q) 1 0 (data.ell q) by
            simpa [L, hr1] using hcolumn]
      rw [spectralBlockUnflatten_stateJoin]
      rcases i with (i | i) | i
      · fin_cases i
        simp [spectralBlockPack, blockJacobian,
          spectralGenericBlockJacobian, spectralGenericJ12]
      · simp [spectralBlockPack, blockJacobian,
          spectralGenericBlockJacobian, spectralGenericJ12]
      · fin_cases i <;> rfl
    · have hcolumn := data.stateFDeriv_externalColumn q 0 hfield
      change spectralBlockUnflatten hr1
        (L (spectralBlockFlatten hr1
          (Pi.single (Sum.inr (spectralCriticalAmplitudeIndex 0)) 1))) i = _
      rw [show L (spectralBlockFlatten hr1
          (Pi.single (Sum.inr (spectralCriticalAmplitudeIndex 0)) 1)) =
        scalarHopfStateJoin data.restart_ge_two 0
          (data.weightedNormal q 0)
          (fun k ↦ data.weightedTangent q k 0) 0 by
            simpa [L, hr1] using hcolumn]
      rw [spectralBlockUnflatten_stateJoin]
      rcases i with (i | i) | i
      · fin_cases i
        simp [spectralBlockPack, blockJacobian,
          spectralGenericBlockJacobian, spectralGenericJ12]
      · simp [spectralBlockPack, blockJacobian,
          spectralGenericBlockJacobian, spectralGenericJ12]
      · fin_cases i <;> rfl
    · have hcolumn := data.stateFDeriv_externalColumn q 1 hfield
      change spectralBlockUnflatten hr1
        (L (spectralBlockFlatten hr1
          (Pi.single (Sum.inr (spectralCriticalAmplitudeIndex 1)) 1))) i = _
      rw [show L (spectralBlockFlatten hr1
          (Pi.single (Sum.inr (spectralCriticalAmplitudeIndex 1)) 1)) =
        scalarHopfStateJoin data.restart_ge_two 0
          (data.weightedNormal q 1)
          (fun k ↦ data.weightedTangent q k 1) 0 by
            simpa [L, hr1] using hcolumn]
      rw [spectralBlockUnflatten_stateJoin]
      rcases i with (i | i) | i
      · fin_cases i
        simp [spectralBlockPack, blockJacobian,
          spectralGenericBlockJacobian, spectralGenericJ12]
      · simp [spectralBlockPack, blockJacobian,
          spectralGenericBlockJacobian, spectralGenericJ12]
      · fin_cases i <;> rfl

/-- Neighbourhood form consumed by the characteristic-germ package. -/
theorem blockReindex_stateDerivative_eventuallyEq_blockJacobian {r : ℕ}
    (data : SpectralRawLeadingData r) (parameter : ℝ)
    (hfield : ∀ᶠ q in nhds parameter,
      DifferentiableAt ℝ (data.stateMap q)
        (data.germ.equilibrium data.restart_ge_two q))
    (htangent : ∀ᶠ q in nhds parameter, ∀ g : Fin 2,
      ∀ j : Fin (r - 1),
        DifferentiableAt ℝ (fun a ↦ data.germ.tangent q a g j)
          (data.germ.recovery q)) :
    (fun q ↦ spectralBlockReindexMatrix
      (Nat.le_trans (by omega : 1 ≤ 2) data.restart_ge_two)
      (data.stateDerivativeMatrix q)) =ᶠ[nhds parameter]
        data.blockJacobian := by
  filter_upwards [hfield, htangent] with q hfieldQ htangentQ
  exact data.blockReindex_stateDerivative_eq_blockJacobian
    q hfieldQ htangentQ

end SpectralRawLeadingData

end

end ProofProject
