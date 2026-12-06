module

public import ProofProject.TwoStepDynamics

@[expose] public section


/-!
# Compression of repeated spectral values

A polynomial in a Hermitian matrix acts by one
scalar on each eigenspace.  Consequently, after fixing the direction of the
initial projection in every eigenspace, the whole signed residual orbit has
one scalar coordinate for each distinct eigenvalue.  The lemmas below make
that reduction independent of the restart length.
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter Set

variable {ι : Type*} [Fintype ι]

/-- The finite type of distinct values attained by a spectral list. -/
abbrev SpectralNode (lam : ι → ℝ) := Set.range lam

/-- The real value represented by a distinct spectral node. -/
def spectralNodeValue {lam : ι → ℝ} (t : SpectralNode lam) : ℝ := t.1

/-- The spectral node containing an original coordinate. -/
def spectralNodeOf (lam : ι → ℝ) (i : ι) : SpectralNode lam :=
  ⟨lam i, Set.mem_range_self i⟩

@[simp]
theorem spectralNodeValue_nodeOf (lam : ι → ℝ) (i : ι) :
    spectralNodeValue (spectralNodeOf lam i) = lam i := rfl

theorem spectralNodeValue_injective (lam : ι → ℝ) :
    Function.Injective (fun t : SpectralNode lam ↦ spectralNodeValue t) :=
  Subtype.val_injective

theorem spectralNodeValue_pos {lam : ι → ℝ} (hlam : ∀ i, 0 < lam i) :
    ∀ t : SpectralNode lam, 0 < spectralNodeValue t := by
  rintro ⟨t, i, rfl⟩
  exact hlam i

/-- Sum an original-coordinate quantity over one repeated-eigenvalue fiber. -/
def spectralFiberSum (lam : ι → ℝ) (f : ι → ℝ)
    (t : SpectralNode lam) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ spectralNodeOf lam i = t), f i

theorem sum_spectralFiberSum (lam : ι → ℝ) (f : ι → ℝ) :
    ∑ t, spectralFiberSum lam f t = ∑ i, f i := by
  classical
  simpa [spectralFiberSum] using
    (Finset.sum_fiberwise (s := Finset.univ) (g := spectralNodeOf lam) f)

/-- Aggregate weights at equal spectral values. -/
def aggregateSpectralWeight (lam w : ι → ℝ) : SpectralNode lam → ℝ :=
  spectralFiberSum lam w

theorem sum_aggregateSpectralWeight_mul (lam w : ι → ℝ) (g : ℝ → ℝ) :
    ∑ t, aggregateSpectralWeight lam w t * g (spectralNodeValue t) =
      ∑ i, w i * g (lam i) := by
  classical
  calc
    ∑ t, aggregateSpectralWeight lam w t * g (spectralNodeValue t) =
        ∑ t, spectralFiberSum lam (fun i ↦ w i * g (lam i)) t := by
      apply Finset.sum_congr rfl
      intro t _
      rw [aggregateSpectralWeight, spectralFiberSum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      have hnode : spectralNodeOf lam i = t := (Finset.mem_filter.mp hi).2
      have hval : lam i = spectralNodeValue t := by
        exact congrArg Subtype.val hnode
      change w i * g (spectralNodeValue t) = w i * g (lam i)
      rw [hval]
    _ = ∑ i, w i * g (lam i) := sum_spectralFiberSum _ _

theorem sum_aggregateSpectralWeight (lam w : ι → ℝ) :
    ∑ t, aggregateSpectralWeight lam w t = ∑ i, w i := by
  simpa using sum_aggregateSpectralWeight_mul lam w (fun _ ↦ 1)

theorem aggregateSpectralWeight_mul_value (lam w : ι → ℝ) (g : ℝ → ℝ)
    (t : SpectralNode lam) :
    aggregateSpectralWeight lam (fun i ↦ w i * g (lam i)) t =
      aggregateSpectralWeight lam w t * g (spectralNodeValue t) := by
  classical
  rw [aggregateSpectralWeight, aggregateSpectralWeight, spectralFiberSum,
    spectralFiberSum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hnode : spectralNodeOf lam i = t := (Finset.mem_filter.mp hi).2
  have hval : lam i = spectralNodeValue t := congrArg Subtype.val hnode
  rw [hval]

theorem aggregateSpectralWeight_nonneg
    {lam w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) :
    ∀ t, 0 ≤ aggregateSpectralWeight lam w t := by
  intro t
  unfold aggregateSpectralWeight spectralFiberSum
  exact Finset.sum_nonneg fun i _ ↦ hw i

/-- Multiplicative weight updates commute with repeated-node aggregation.
This is the restart-length-independent interface used by both the quadratic
and cubic dynamics. -/
theorem aggregateSpectralWeight_update
    {lam w w' : ι → ℝ} (p : ℝ → ℝ) (H : ℝ)
    (hupdate : ∀ i, w' i = w i * p (lam i) ^ 2 / H) :
    ∀ t, aggregateSpectralWeight lam w' t =
      aggregateSpectralWeight lam w t * p (spectralNodeValue t) ^ 2 / H := by
  intro t
  have hw' : w' = fun i ↦ w i * (p (lam i) ^ 2 / H) := by
    funext i
    rw [hupdate]
    ring
  rw [hw', aggregateSpectralWeight_mul_value lam w (fun x ↦ p x ^ 2 / H)]
  ring

theorem spectralMoment_aggregateSpectralWeight (lam w : ι → ℝ) (j : ℕ) :
    spectralMoment spectralNodeValue (aggregateSpectralWeight lam w) j =
      spectralMoment lam w j := by
  exact sum_aggregateSpectralWeight_mul lam w (fun t ↦ t ^ j)

/-- Squared norm of the initial vector in one repeated-eigenvalue fiber. -/
def spectralFiberSqMass (lam y : ι → ℝ) (t : SpectralNode lam) : ℝ :=
  spectralFiberSum lam (fun i ↦ y i ^ 2) t

theorem spectralFiberSqMass_nonneg (lam y : ι → ℝ) (t : SpectralNode lam) :
    0 ≤ spectralFiberSqMass lam y t := by
  unfold spectralFiberSqMass spectralFiberSum
  positivity

/-- Norm of the initial projection onto one repeated eigenspace. -/
def compressedSpectralAmplitude (lam y : ι → ℝ)
    (t : SpectralNode lam) : ℝ :=
  Real.sqrt (spectralFiberSqMass lam y t)

theorem compressedSpectralAmplitude_nonneg (lam y : ι → ℝ)
    (t : SpectralNode lam) : 0 ≤ compressedSpectralAmplitude lam y t :=
  Real.sqrt_nonneg _

theorem compressedSpectralAmplitude_sq (lam y : ι → ℝ)
    (t : SpectralNode lam) :
    compressedSpectralAmplitude lam y t ^ 2 = spectralFiberSqMass lam y t := by
  exact Real.sq_sqrt (spectralFiberSqMass_nonneg lam y t)

theorem coordinate_eq_zero_of_fiberSqMass_eq_zero
    {lam y : ι → ℝ} {i : ι}
    (hzero : spectralFiberSqMass lam y (spectralNodeOf lam i) = 0) :
    y i = 0 := by
  classical
  have hle : y i ^ 2 ≤ spectralFiberSqMass lam y (spectralNodeOf lam i) := by
    unfold spectralFiberSqMass spectralFiberSum
    exact Finset.single_le_sum
      (fun j _ ↦ sq_nonneg (y j)) (by simp [spectralNodeOf])
  have hsquare : y i ^ 2 = 0 := by
    nlinarith [sq_nonneg (y i)]
  exact sq_eq_zero_iff.mp hsquare

/-- Unit direction selected by the initial projection in each active fiber.
It is zero on an initially inactive fiber. -/
def spectralFiberDirection (lam y : ι → ℝ) (i : ι) : ℝ :=
  y i / compressedSpectralAmplitude lam y (spectralNodeOf lam i)

/-- Lift one signed scalar per distinct spectral value to the original
coordinate list using fixed fiber directions. -/
def liftSpectralFibers (lam direction : ι → ℝ)
    (z : SpectralNode lam → ℝ) : ι → ℝ :=
  fun i ↦ z (spectralNodeOf lam i) * direction i

theorem liftSpectralFibers_mul (lam direction : ι → ℝ)
    (z : SpectralNode lam → ℝ) (g : ℝ → ℝ) (i : ι) :
    liftSpectralFibers lam direction
        (fun t ↦ g (spectralNodeValue t) * z t) i =
      g (lam i) * liftSpectralFibers lam direction z i := by
  unfold liftSpectralFibers
  simp
  ring

theorem lift_compressedSpectralAmplitude (lam y : ι → ℝ) :
    liftSpectralFibers lam (spectralFiberDirection lam y)
      (compressedSpectralAmplitude lam y) = y := by
  funext i
  let a := compressedSpectralAmplitude lam y (spectralNodeOf lam i)
  by_cases ha : a = 0
  · have hmass : spectralFiberSqMass lam y (spectralNodeOf lam i) = 0 := by
      rw [← compressedSpectralAmplitude_sq]
      simp [a, ha]
    have hy : y i = 0 := coordinate_eq_zero_of_fiberSqMass_eq_zero hmass
    simp [liftSpectralFibers, spectralFiberDirection, a, ha, hy]
  · unfold liftSpectralFibers spectralFiberDirection
    change a * (y i / a) = y i
    field_simp

theorem spectralFiberSqMass_direction_eq_one
    {lam y : ι → ℝ} {t : SpectralNode lam}
    (hactive : compressedSpectralAmplitude lam y t ≠ 0) :
    spectralFiberSqMass lam (spectralFiberDirection lam y) t = 1 := by
  classical
  unfold spectralFiberSqMass spectralFiberSum
  calc
    ∑ i ∈ Finset.univ.filter (fun i ↦ spectralNodeOf lam i = t),
        spectralFiberDirection lam y i ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i ↦ spectralNodeOf lam i = t),
          y i ^ 2 / compressedSpectralAmplitude lam y t ^ 2 := by
      apply Finset.sum_congr rfl
      intro i hi
      have hnode : spectralNodeOf lam i = t := (Finset.mem_filter.mp hi).2
      simp [spectralFiberDirection, hnode, div_pow]
    _ = spectralFiberSqMass lam y t /
        compressedSpectralAmplitude lam y t ^ 2 := by
      change
        (∑ i ∈ Finset.univ.filter (fun i ↦ spectralNodeOf lam i = t),
          y i ^ 2 / compressedSpectralAmplitude lam y t ^ 2) =
        (∑ i ∈ Finset.univ.filter (fun i ↦ spectralNodeOf lam i = t),
          y i ^ 2) / compressedSpectralAmplitude lam y t ^ 2
      rw [Finset.sum_div]
    _ = 1 := by
      rw [← compressedSpectralAmplitude_sq]
      exact div_self (pow_ne_zero 2 hactive)

/-- A compressed state uses no fiber absent from the initial vector. -/
def SupportedOnInitialSpectralFibers (lam y : ι → ℝ)
    (z : SpectralNode lam → ℝ) : Prop :=
  ∀ t, compressedSpectralAmplitude lam y t = 0 → z t = 0

theorem compressedSpectralAmplitude_supported (lam y : ι → ℝ) :
    SupportedOnInitialSpectralFibers lam y (compressedSpectralAmplitude lam y) := by
  intro t ht
  exact ht

theorem SupportedOnInitialSpectralFibers.tendsto
    {lam y : ι → ℝ} {z : ℕ → SpectralNode lam → ℝ}
    {zStar : SpectralNode lam → ℝ}
    (hsupport : ∀ k, SupportedOnInitialSpectralFibers lam y (z k))
    (hz : Tendsto z atTop (nhds zStar)) :
    SupportedOnInitialSpectralFibers lam y zStar := by
  intro t ht
  have hcoord : Tendsto (fun k ↦ z k t) atTop (nhds (zStar t)) :=
    (continuous_apply t).continuousAt.tendsto.comp hz
  have hzero : (fun k ↦ z k t) = fun _ ↦ 0 := by
    funext k
    exact hsupport k t ht
  rw [hzero] at hcoord
  exact tendsto_nhds_unique hcoord tendsto_const_nhds

theorem aggregateSpectralWeight_lift
    {lam y : ι → ℝ} {z : SpectralNode lam → ℝ}
    (hz : SupportedOnInitialSpectralFibers lam y z) :
    aggregateSpectralWeight lam
        (spectralWeight (liftSpectralFibers lam (spectralFiberDirection lam y) z)) =
      spectralWeight z := by
  classical
  funext t
  unfold aggregateSpectralWeight spectralFiberSum spectralWeight
  have hfactor :
      (∑ i ∈ Finset.univ.filter (fun i ↦ spectralNodeOf lam i = t),
          (liftSpectralFibers lam (spectralFiberDirection lam y) z i) ^ 2) =
        z t ^ 2 * spectralFiberSqMass lam (spectralFiberDirection lam y) t := by
    unfold spectralFiberSqMass spectralFiberSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hnode : spectralNodeOf lam i = t := (Finset.mem_filter.mp hi).2
    simp [liftSpectralFibers, hnode]
    ring
  rw [hfactor]
  by_cases hactive : compressedSpectralAmplitude lam y t = 0
  · rw [hz t hactive]
    ring
  · rw [spectralFiberSqMass_direction_eq_one hactive]
    ring

theorem sum_sq_liftSpectralFibers
    {lam y : ι → ℝ} {z : SpectralNode lam → ℝ}
    (hz : SupportedOnInitialSpectralFibers lam y z) :
    (∑ i, liftSpectralFibers lam (spectralFiberDirection lam y) z i ^ 2) =
      ∑ t, z t ^ 2 := by
  calc
    (∑ i, liftSpectralFibers lam (spectralFiberDirection lam y) z i ^ 2) =
        ∑ t, aggregateSpectralWeight lam
          (spectralWeight (liftSpectralFibers lam
            (spectralFiberDirection lam y) z)) t := by
      symm
      simpa [spectralWeight] using
        sum_aggregateSpectralWeight lam
          (spectralWeight (liftSpectralFibers lam
            (spectralFiberDirection lam y) z))
    _ = ∑ t, spectralWeight z t := by
      rw [aggregateSpectralWeight_lift hz]
    _ = ∑ t, z t ^ 2 := by rfl

theorem spectralMoment_liftSpectralFibers
    {lam y : ι → ℝ} {z : SpectralNode lam → ℝ}
    (hz : SupportedOnInitialSpectralFibers lam y z) (j : ℕ) :
    spectralMoment lam
        (spectralWeight (liftSpectralFibers lam (spectralFiberDirection lam y) z)) j =
      spectralMoment spectralNodeValue (spectralWeight z) j := by
  rw [← spectralMoment_aggregateSpectralWeight]
  rw [aggregateSpectralWeight_lift hz]

theorem twoMomentDet_liftSpectralFibers
    {lam y : ι → ℝ} {z : SpectralNode lam → ℝ}
    (hz : SupportedOnInitialSpectralFibers lam y z) :
    twoMomentDet lam
        (spectralWeight (liftSpectralFibers lam (spectralFiberDirection lam y) z)) =
      twoMomentDet spectralNodeValue (spectralWeight z) := by
  unfold twoMomentDet
  rw [spectralMoment_liftSpectralFibers hz 0,
    spectralMoment_liftSpectralFibers hz 1,
    spectralMoment_liftSpectralFibers hz 2]

theorem twoMonicLinearCoeff_liftSpectralFibers
    {lam y : ι → ℝ} {z : SpectralNode lam → ℝ}
    (hz : SupportedOnInitialSpectralFibers lam y z) :
    twoMonicLinearCoeff lam
        (spectralWeight (liftSpectralFibers lam (spectralFiberDirection lam y) z)) =
      twoMonicLinearCoeff spectralNodeValue (spectralWeight z) := by
  unfold twoMonicLinearCoeff
  rw [spectralMoment_liftSpectralFibers hz 0,
    spectralMoment_liftSpectralFibers hz 1,
    spectralMoment_liftSpectralFibers hz 2,
    spectralMoment_liftSpectralFibers hz 3,
    twoMomentDet_liftSpectralFibers hz]

theorem twoMonicConstantCoeff_liftSpectralFibers
    {lam y : ι → ℝ} {z : SpectralNode lam → ℝ}
    (hz : SupportedOnInitialSpectralFibers lam y z) :
    twoMonicConstantCoeff lam
        (spectralWeight (liftSpectralFibers lam (spectralFiberDirection lam y) z)) =
      twoMonicConstantCoeff spectralNodeValue (spectralWeight z) := by
  unfold twoMonicConstantCoeff
  rw [spectralMoment_liftSpectralFibers hz 1,
    spectralMoment_liftSpectralFibers hz 2,
    spectralMoment_liftSpectralFibers hz 3,
    twoMomentDet_liftSpectralFibers hz]

theorem twoMonicEval_liftSpectralFibers
    {lam y : ι → ℝ} {z : SpectralNode lam → ℝ}
    (hz : SupportedOnInitialSpectralFibers lam y z) (t : ℝ) :
    twoMonicEval lam
        (spectralWeight (liftSpectralFibers lam (spectralFiberDirection lam y) z)) t =
      twoMonicEval spectralNodeValue (spectralWeight z) t := by
  unfold twoMonicEval
  rw [twoMonicLinearCoeff_liftSpectralFibers hz,
    twoMonicConstantCoeff_liftSpectralFibers hz]

theorem twoMonicEnergy_liftSpectralFibers
    {lam y : ι → ℝ} {z : SpectralNode lam → ℝ}
    (hz : SupportedOnInitialSpectralFibers lam y z) :
    twoMonicEnergy lam
        (spectralWeight (liftSpectralFibers lam (spectralFiberDirection lam y) z)) =
      twoMonicEnergy spectralNodeValue (spectralWeight z) := by
  let Y := liftSpectralFibers lam (spectralFiberDirection lam y) z
  let wY := spectralWeight Y
  let wz := spectralWeight z
  calc
    twoMonicEnergy lam wY =
        ∑ i, wY i * twoMonicEval spectralNodeValue wz (lam i) ^ 2 := by
      unfold twoMonicEnergy
      apply Finset.sum_congr rfl
      intro i _
      rw [show twoMonicEval lam wY (lam i) =
          twoMonicEval spectralNodeValue wz (lam i) by
        dsimp [wY, wz, Y]
        exact twoMonicEval_liftSpectralFibers hz (lam i)]
    _ = ∑ t, aggregateSpectralWeight lam wY t *
        twoMonicEval spectralNodeValue wz (spectralNodeValue t) ^ 2 := by
      symm
      exact sum_aggregateSpectralWeight_mul lam wY
        (fun x ↦ twoMonicEval spectralNodeValue wz x ^ 2)
    _ = ∑ t, wz t *
        twoMonicEval spectralNodeValue wz (spectralNodeValue t) ^ 2 := by
      have hagg : aggregateSpectralWeight lam wY = wz := by
        dsimp [wY, wz, Y]
        exact aggregateSpectralWeight_lift hz
      rw [hagg]
    _ = twoMonicEnergy spectralNodeValue wz := by
      rfl

/-- A state lies on the fixed initial line in every repeated eigenspace. -/
def IsFiberwiseMultiple (lam y₀ y : ι → ℝ) : Prop :=
  ∃ m : SpectralNode lam → ℝ,
    ∀ i, y i = m (spectralNodeOf lam i) * y₀ i

theorem isFiberwiseMultiple_self (lam y : ι → ℝ) :
    IsFiberwiseMultiple lam y y := by
  refine ⟨fun _ ↦ 1, ?_⟩
  intro i
  simp

theorem IsFiberwiseMultiple.mul
    {lam y₀ y : ι → ℝ} (hy : IsFiberwiseMultiple lam y₀ y)
    (g : SpectralNode lam → ℝ) :
    IsFiberwiseMultiple lam y₀
      (fun i ↦ g (spectralNodeOf lam i) * y i) := by
  obtain ⟨m, hm⟩ := hy
  refine ⟨fun t ↦ g t * m t, ?_⟩
  intro i
  change g (spectralNodeOf lam i) * y i =
    (g (spectralNodeOf lam i) * m (spectralNodeOf lam i)) * y₀ i
  rw [hm]
  ring

/-- Signed compression against the fixed initial fiber directions. -/
def compressSignedSpectral (lam y₀ y : ι → ℝ) : SpectralNode lam → ℝ :=
  spectralFiberSum lam (fun i ↦ spectralFiberDirection lam y₀ i * y i)

theorem compressSignedSpectral_eq_mul_amplitude
    {lam y₀ y : ι → ℝ} (hy : IsFiberwiseMultiple lam y₀ y) :
    ∃ m : SpectralNode lam → ℝ,
      (∀ i, y i = m (spectralNodeOf lam i) * y₀ i) ∧
      ∀ t, compressSignedSpectral lam y₀ y t =
        m t * compressedSpectralAmplitude lam y₀ t := by
  classical
  obtain ⟨m, hm⟩ := hy
  refine ⟨m, hm, ?_⟩
  intro t
  let a := compressedSpectralAmplitude lam y₀ t
  by_cases ha : a = 0
  · have hmass : spectralFiberSqMass lam y₀ t = 0 := by
      rw [← compressedSpectralAmplitude_sq]
      simp [a, ha]
    have hsum : compressSignedSpectral lam y₀ y t = 0 := by
      unfold compressSignedSpectral spectralFiberSum
      apply Finset.sum_eq_zero
      intro i hi
      have hnode : spectralNodeOf lam i = t := (Finset.mem_filter.mp hi).2
      have hy₀i : y₀ i = 0 := by
        apply coordinate_eq_zero_of_fiberSqMass_eq_zero
        rw [hnode]
        exact hmass
      rw [hm i, hy₀i]
      simp [spectralFiberDirection]
    rw [hsum, show compressedSpectralAmplitude lam y₀ t = 0 by exact ha]
    ring
  · unfold compressSignedSpectral spectralFiberSum
    calc
      ∑ i ∈ Finset.univ.filter (fun i ↦ spectralNodeOf lam i = t),
          spectralFiberDirection lam y₀ i * y i =
          ∑ i ∈ Finset.univ.filter (fun i ↦ spectralNodeOf lam i = t),
            (m t / a) * y₀ i ^ 2 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hnode : spectralNodeOf lam i = t := (Finset.mem_filter.mp hi).2
        rw [hm i]
        simp [spectralFiberDirection, hnode, a]
        ring
      _ = (m t / a) * spectralFiberSqMass lam y₀ t := by
        change
          (∑ i ∈ Finset.univ.filter (fun i ↦ spectralNodeOf lam i = t),
            (m t / a) * y₀ i ^ 2) =
          (m t / a) *
            ∑ i ∈ Finset.univ.filter (fun i ↦ spectralNodeOf lam i = t), y₀ i ^ 2
        rw [Finset.mul_sum]
      _ = m t * compressedSpectralAmplitude lam y₀ t := by
        rw [← compressedSpectralAmplitude_sq]
        change (m t / a) * a ^ 2 = m t * a
        field_simp

theorem compressSignedSpectral_supported
    {lam y₀ y : ι → ℝ} (hy : IsFiberwiseMultiple lam y₀ y) :
    SupportedOnInitialSpectralFibers lam y₀ (compressSignedSpectral lam y₀ y) := by
  obtain ⟨m, -, hm⟩ := compressSignedSpectral_eq_mul_amplitude hy
  intro t ht
  rw [hm t, ht, mul_zero]

theorem lift_compressSignedSpectral
    {lam y₀ y : ι → ℝ} (hy : IsFiberwiseMultiple lam y₀ y) :
    liftSpectralFibers lam (spectralFiberDirection lam y₀)
      (compressSignedSpectral lam y₀ y) = y := by
  obtain ⟨m, hm, hcomp⟩ := compressSignedSpectral_eq_mul_amplitude hy
  funext i
  let a := compressedSpectralAmplitude lam y₀ (spectralNodeOf lam i)
  by_cases ha : a = 0
  · have hmass : spectralFiberSqMass lam y₀ (spectralNodeOf lam i) = 0 := by
      rw [← compressedSpectralAmplitude_sq]
      simp [a, ha]
    have hy₀i : y₀ i = 0 := coordinate_eq_zero_of_fiberSqMass_eq_zero hmass
    rw [hm i, hy₀i]
    simp [liftSpectralFibers, spectralFiberDirection, hcomp, a, ha]
  · rw [hm i]
    unfold liftSpectralFibers spectralFiberDirection
    rw [hcomp]
    change (m (spectralNodeOf lam i) * a) * (y₀ i / a) =
      m (spectralNodeOf lam i) * y₀ i
    field_simp

theorem compressSignedSpectral_mul
    {lam y₀ y y' : ι → ℝ} (hy : IsFiberwiseMultiple lam y₀ y)
    (g : SpectralNode lam → ℝ)
    (hy' : ∀ i, y' i = g (spectralNodeOf lam i) * y i) :
    IsFiberwiseMultiple lam y₀ y' ∧
      ∀ t, compressSignedSpectral lam y₀ y' t =
        g t * compressSignedSpectral lam y₀ y t := by
  have hyMul := hy.mul g
  have heq : y' = fun i ↦ g (spectralNodeOf lam i) * y i := by
    funext i
    exact hy' i
  rw [heq]
  refine ⟨hyMul, ?_⟩
  intro t
  unfold compressSignedSpectral spectralFiberSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hnode : spectralNodeOf lam i = t := (Finset.mem_filter.mp hi).2
  change spectralFiberDirection lam y₀ i *
      (g (spectralNodeOf lam i) * y i) =
    g t * (spectralFiberDirection lam y₀ i * y i)
  rw [hnode]
  ring

/-- An exact restart-two block descends to the same block on distinct spectral
nodes, and it preserves the fixed line in every original eigenspace. -/
theorem compressSignedSpectral_twoStepBlock
    {lam y₀ y y' : ι → ℝ}
    (hy : IsFiberwiseMultiple lam y₀ y)
    (hblock : IsTwoStepSpectralBlock lam y y') :
    IsTwoStepSpectralBlock spectralNodeValue
        (compressSignedSpectral lam y₀ y)
        (compressSignedSpectral lam y₀ y') ∧
      IsFiberwiseMultiple lam y₀ y' := by
  let z := compressSignedSpectral lam y₀ y
  let z' := compressSignedSpectral lam y₀ y'
  let direction := spectralFiberDirection lam y₀
  have hzSupport : SupportedOnInitialSpectralFibers lam y₀ z := by
    exact compressSignedSpectral_supported hy
  have hyLift : liftSpectralFibers lam direction z = y := by
    exact lift_compressSignedSpectral hy
  dsimp [IsTwoStepSpectralBlock] at hblock
  obtain ⟨hyUnit, hdet, hb, hH, hnext⟩ := hblock
  let g : SpectralNode lam → ℝ := fun t ↦
    twoMonicEval lam (spectralWeight y) (spectralNodeValue t) /
      Real.sqrt (twoMonicEnergy lam (spectralWeight y))
  have hnextMul : ∀ i, y' i = g (spectralNodeOf lam i) * y i := by
    intro i
    rw [hnext i]
    dsimp [g]
    ring
  have hcompressedMul := compressSignedSpectral_mul hy g hnextMul
  have hdetEq :
      twoMomentDet lam (spectralWeight y) =
        twoMomentDet spectralNodeValue (spectralWeight z) := by
    rw [← hyLift]
    exact twoMomentDet_liftSpectralFibers hzSupport
  have hbEq :
      twoMonicConstantCoeff lam (spectralWeight y) =
        twoMonicConstantCoeff spectralNodeValue (spectralWeight z) := by
    rw [← hyLift]
    exact twoMonicConstantCoeff_liftSpectralFibers hzSupport
  have hEvalEq (t : ℝ) :
      twoMonicEval lam (spectralWeight y) t =
        twoMonicEval spectralNodeValue (spectralWeight z) t := by
    rw [← hyLift]
    exact twoMonicEval_liftSpectralFibers hzSupport t
  have hEnergyEq :
      twoMonicEnergy lam (spectralWeight y) =
        twoMonicEnergy spectralNodeValue (spectralWeight z) := by
    rw [← hyLift]
    exact twoMonicEnergy_liftSpectralFibers hzSupport
  refine ⟨?_, hcompressedMul.1⟩
  dsimp [IsTwoStepSpectralBlock]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← sum_sq_liftSpectralFibers hzSupport, hyLift]
    exact hyUnit
  · simpa [hdetEq] using hdet
  · simpa [hbEq] using hb
  · simpa [hEnergyEq] using hH
  · intro t
    change z' t = twoMonicEval spectralNodeValue (spectralWeight z)
      (spectralNodeValue t) * z t /
        Real.sqrt (twoMonicEnergy spectralNodeValue (spectralWeight z))
    rw [show z' t = g t * z t by
      simpa [z, z'] using hcompressedMul.2 t]
    dsimp [g]
    rw [hEvalEq, hEnergyEq]
    ring

/-- Compress an entire restart-two signed spectral orbit to distinct nodes. -/
theorem twoStepSpectralOrbit_compression
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1))) :
    let z : ℕ → SpectralNode lam → ℝ :=
      fun k ↦ compressSignedSpectral lam (y 0) (y k)
    (∀ k, IsFiberwiseMultiple lam (y 0) (y k)) ∧
      (∀ k, IsTwoStepSpectralBlock spectralNodeValue (z k) (z (k + 1))) ∧
      ∀ k, liftSpectralFibers lam (spectralFiberDirection lam (y 0)) (z k) = y k := by
  dsimp only
  have hmultiple : ∀ k, IsFiberwiseMultiple lam (y 0) (y k) := by
    intro k
    induction k with
    | zero => exact isFiberwiseMultiple_self lam (y 0)
    | succ k ih =>
        have hstep := compressSignedSpectral_twoStepBlock ih (hblock k)
        simpa [Nat.succ_eq_add_one] using hstep.2
  refine ⟨hmultiple, ?_, ?_⟩
  · intro k
    exact (compressSignedSpectral_twoStepBlock (hmultiple k) (hblock k)).1
  · intro k
    exact lift_compressSignedSpectral (hmultiple k)

theorem continuous_liftSpectralFibers (lam direction : ι → ℝ) :
    Continuous (liftSpectralFibers lam direction) := by
  apply continuous_pi
  intro i
  change Continuous (fun z : SpectralNode lam → ℝ ↦
    z (spectralNodeOf lam i) * direction i)
  fun_prop

theorem tendsto_liftSpectralFibers
    {lam direction : ι → ℝ} {z : ℕ → SpectralNode lam → ℝ}
    {zStar : SpectralNode lam → ℝ}
    (hz : Tendsto z atTop (nhds zStar)) :
    Tendsto (fun k ↦ liftSpectralFibers lam direction (z k)) atTop
      (nhds (liftSpectralFibers lam direction zStar)) :=
  (continuous_liftSpectralFibers lam direction).continuousAt.tendsto.comp hz

/-! ## Returning from spectral coordinates to the original diagonalisation -/

/-- Inverse of the chosen Hermitian eigenbasis coordinate map. -/
def spectralReconstruct {n : ℕ} {A : RealMatrix n} (hA : A.IsHermitian)
    (y : RealVector n) : RealVector n :=
  WithLp.ofLp <|
    hA.eigenvectorBasis.repr.symm (WithLp.toLp 2 y)

@[simp]
theorem spectralCoords_spectralReconstruct {n : ℕ} {A : RealMatrix n}
    (hA : A.IsHermitian) (y : RealVector n) :
    spectralCoords hA (spectralReconstruct hA y) = y := by
  funext i
  simp [spectralCoords, spectralReconstruct]

theorem euclideanNorm_spectralReconstruct {n : ℕ} {A : RealMatrix n}
    (hA : A.IsHermitian) (y : RealVector n) :
    euclideanNorm (spectralReconstruct hA y) = euclideanNorm y := by
  rw [← euclideanNorm_spectralCoords hA]
  simp

theorem euclideanNorm_liftSpectralFibers
    {n : ℕ} {lam y : RealVector n} {z : SpectralNode lam → ℝ}
    (hz : SupportedOnInitialSpectralFibers lam y z) :
    euclideanNorm
        (liftSpectralFibers lam (spectralFiberDirection lam y) z) =
      Real.sqrt (∑ t, z t ^ 2) := by
  unfold euclideanNorm dotProduct
  congr 1
  simpa [pow_two] using sum_sq_liftSpectralFibers hz

theorem euclideanNorm_spectralReconstruct_lift_eq_one
    {n : ℕ} {A : RealMatrix n} (hA : A.IsHermitian)
    {lam y : RealVector n} {z : SpectralNode lam → ℝ}
    (hz : SupportedOnInitialSpectralFibers lam y z)
    (hunit : ∑ t, z t ^ 2 = 1) :
    euclideanNorm
        (spectralReconstruct hA
          (liftSpectralFibers lam (spectralFiberDirection lam y) z)) = 1 := by
  rw [euclideanNorm_spectralReconstruct,
    euclideanNorm_liftSpectralFibers hz, hunit, Real.sqrt_one]

theorem convergesInEuclideanNorm_spectralCoords_iff
    {n : ℕ} {A : RealMatrix n} (hA : A.IsHermitian)
    (u : ℕ → RealVector n) (y : RealVector n) :
    ConvergesInEuclideanNorm u y ↔
      ConvergesInEuclideanNorm (fun k ↦ spectralCoords hA (u k))
        (spectralCoords hA y) := by
  constructor
  · intro h ε hε
    obtain ⟨K, hK⟩ := h ε hε
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [← spectralCoords_sub, euclideanNorm_spectralCoords]
    exact hK k hk
  · intro h ε hε
    obtain ⟨K, hK⟩ := h ε hε
    refine ⟨K, fun k hk ↦ ?_⟩
    have hk' := hK k hk
    rw [← spectralCoords_sub, euclideanNorm_spectralCoords] at hk'
    exact hk'

theorem convergesInEuclideanNorm_of_tendsto_pi
    {n : ℕ} {u : ℕ → RealVector n} {y : RealVector n}
    (h : Tendsto u atTop (nhds y)) : ConvergesInEuclideanNorm u y := by
  rw [convergesInEuclideanNorm_iff_tendsto]
  exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).continuousAt.tendsto.comp h

/-- Convergence proved after repeated-eigenvalue compression implies convergence
of the actual vectors in the original coordinate basis. -/
theorem convergesInEuclideanNorm_of_compressedSpectral_tendsto
    {n : ℕ} {A : RealMatrix n} (hA : A.IsHermitian)
    {lam direction : RealVector n}
    {u : ℕ → RealVector n} {z : ℕ → SpectralNode lam → ℝ}
    {zStar : SpectralNode lam → ℝ}
    (hu : ∀ k, spectralCoords hA (u k) =
      liftSpectralFibers lam direction (z k))
    (hz : Tendsto z atTop (nhds zStar)) :
    ConvergesInEuclideanNorm u
      (spectralReconstruct hA (liftSpectralFibers lam direction zStar)) := by
  rw [convergesInEuclideanNorm_spectralCoords_iff hA]
  simp only [spectralCoords_spectralReconstruct]
  apply convergesInEuclideanNorm_of_tendsto_pi
  simpa only [hu] using tendsto_liftSpectralFibers hz

end

end ProofProject
