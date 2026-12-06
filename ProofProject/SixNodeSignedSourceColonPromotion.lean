module

public import ProofProject.SixNodeSignedSourceCollisionIdentity
public import ProofProject.SmoothHadamardDivision
public import ProofProject.AnalyticLocalRingColon
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.Topology.Germ

@[expose] public section


/-!
# Collision-local colon promotion in signed source coordinates

This file separates the two algebraic steps
from the construction of the six-node analytic local ring.

First, `idealColonBy` records the ordinary element-colon operation and the
exact cancellation implication used twice. Second, a smooth
representative of membership in `(y,z)` is promoted to membership in
`(y^2,z)` by reflection in the signed endpoint amplitude. This latter
argument does not require `z` to be a coordinate or to have nonzero
derivative, and is therefore valid at fully tied and partial common-factor
collisions.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 2400000

/-! ## The element colon of an ideal -/

/-- The ideal quotient `(I : a)` consists of the elements whose product by `a` belongs to `I`. -/
def idealColonBy {R : Type*} [CommRing R]
    (I : Ideal R) (a : R) : Ideal R where
  carrier := {r | a * r ∈ I}
  zero_mem' := by simp
  add_mem' := by
    intro r s hr hs
    change a * r ∈ I at hr
    change a * s ∈ I at hs
    change a * (r + s) ∈ I
    rw [mul_add]
    exact I.add_mem hr hs
  smul_mem' := by
    intro c r hr
    change a * r ∈ I at hr
    change a * (c * r) ∈ I
    have h := I.mul_mem_left c hr
    simpa [mul_assoc, mul_comm, mul_left_comm] using h

@[simp] theorem mem_idealColonBy {R : Type*} [CommRing R]
    {I : Ideal R} {a r : R} :
    r ∈ idealColonBy I a ↔ a * r ∈ I :=
  Iff.rfl

/-- A colon equality is exactly the cancellation rule needed after an outer
signed-amplitude square has been divided. -/
theorem mem_of_mul_mem_of_idealColonBy_eq_self
    {R : Type*} [CommRing R] {I : Ideal R} {a r : R}
    (hcolon : idealColonBy I a = I) (hr : a * r ∈ I) :
    r ∈ I := by
  have hr' : r ∈ idealColonBy I a := hr
  rwa [hcolon] at hr'

/-- The face-colon form used for the pure transverse-square coefficient.
If `s² b` belongs to `(y,z)` and `((y,z) : s²) = (y,z)`, then `b`
itself belongs to `(y,z)`. -/
theorem mem_span_pair_of_secondary_sq_mem_of_colon
    {R : Type*} [CommRing R] {y z s b : R}
    (hcolon :
      idealColonBy (Ideal.span ({y, z} : Set R)) (s ^ 2) =
        Ideal.span ({y, z} : Set R))
    (hface : s ^ 2 * b ∈ Ideal.span ({y, z} : Set R)) :
    b ∈ Ideal.span ({y, z} : Set R) := by
  exact mem_of_mul_mem_of_idealColonBy_eq_self hcolon hface

/-- Once the face coefficient has been promoted from `(y,z)` to `(d,z)`,
the full quotient lies in the desired ideal `(z,d s²)`. -/
theorem mem_span_primary_endpoint_secondary_sq_of_decompositions
    {R : Type*} [CommRing R] {q z s d L b C B : R}
    (hq : q = z * L + s ^ 2 * b)
    (hb : b = z * C + d * B) :
    q ∈ Ideal.span ({z, d * s ^ 2} : Set R) := by
  rw [Ideal.mem_span_pair]
  refine ⟨L + s ^ 2 * C, B, ?_⟩
  rw [hq, hb]
  ring

/-! ## Reflection upgrades `(y,z)` to `(y²,z)` -/

variable {P : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- A concrete `C²` representative of membership in a two-generated
analytic germ ideal.  This avoids building a sheaf of real-analytic germs
while retaining the precise coefficient regularity used by Hadamard
division. -/
def SmoothPairIdealMembershipAt
    (f g h : P × ℝ → ℝ) (p₀ : P) : Prop :=
  ∃ coeffG coeffH : P × ℝ → ℝ,
    ContDiffAt ℝ 2 coeffG (p₀, 0) ∧
    ContDiffAt ℝ 2 coeffH (p₀, 0) ∧
    ∀ᶠ p in nhds (p₀, 0),
      f p = g p * coeffG p + h p * coeffH p

/-- Smooth signed reflection promotes a local `(y,z)` representation to a
local `(y²,z)` representation.

Concretely, suppose

`b = y a + z c`.

If `b` and `z` are even under `y ↦ -y`, averaging this identity with its
reflection gives

`b = z (c+c∘τ)/2 + y (a-a∘τ)/2`.

The last summand is both even and zero at `y=0`, so smooth Hadamard
division supplies its exact `y²` factor.  No inverse-function theorem for
`z` is used. -/
theorem exists_continuousAt_even_span_pair_sq_promotion
    {p₀ : P} {b z a c : P × ℝ → ℝ}
    (ha : ContDiffAt ℝ 2 a (p₀, 0))
    (hc : ContinuousAt c (p₀, 0))
    (hmem : ∀ᶠ p in nhds (p₀, 0),
      b p = p.2 * a p + z p * c p)
    (hbeven :
      (fun p : P × ℝ ↦ b (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] b)
    (hzeven :
      (fun p : P × ℝ ↦ z (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] z) :
    ∃ C B : P × ℝ → ℝ,
      ContinuousAt C (p₀, 0) ∧
      ContinuousAt B (p₀, 0) ∧
      ∀ᶠ p in nhds (p₀, 0),
        b p = z p * C p + p.2 ^ 2 * B p := by
  let reflect : P × ℝ → P × ℝ := fun p ↦ (p.1, -p.2)
  let evenRemainder : P × ℝ → ℝ := fun p ↦
    p.2 * (a p - a (reflect p))
  have hreflect : ContDiffAt ℝ ⊤ reflect (p₀, 0) := by
    dsimp [reflect]
    fun_prop
  have haReflect : ContDiffAt ℝ 2 (fun p ↦ a (reflect p)) (p₀, 0) := by
    have ha' : ContDiffAt ℝ 2 a (reflect (p₀, 0)) := by
      simpa [reflect] using ha
    exact ha'.comp (p₀, 0) (hreflect.of_le le_top)
  have hevenRemainderSmooth :
      ContDiffAt ℝ 2 evenRemainder (p₀, 0) := by
    have hy : ContDiffAt ℝ 2 (fun p : P × ℝ ↦ p.2) (p₀, 0) := by
      fun_prop
    exact hy.mul (ha.sub haReflect)
  have hevenRemainderFace : ∀ᶠ p in nhds p₀,
      evenRemainder (p, 0) = 0 := by
    filter_upwards [] with p
    simp [evenRemainder]
  have hevenRemainderEven :
      (fun p : P × ℝ ↦ evenRemainder (p.1, -p.2))
        =ᶠ[nhds (p₀, 0)] evenRemainder := by
    filter_upwards [] with p
    simp [evenRemainder, reflect]
    ring
  obtain ⟨B₀, hB₀, hfactor⟩ :=
    exists_continuousAt_sq_factor_last_of_even_face
      hevenRemainderSmooth hevenRemainderFace hevenRemainderEven
  let C : P × ℝ → ℝ := fun p ↦
    (c p + c (reflect p)) / 2
  let B : P × ℝ → ℝ := fun p ↦ B₀ p / 2
  have hcReflect : ContinuousAt (fun p ↦ c (reflect p)) (p₀, 0) := by
    have hc' : ContinuousAt c (reflect (p₀, 0)) := by
      simpa [reflect] using hc
    exact hc'.comp_of_eq (hreflect.continuousAt) rfl
  have hC : ContinuousAt C (p₀, 0) := by
    exact (hc.add hcReflect).div_const 2
  have hB : ContinuousAt B (p₀, 0) := by
    exact hB₀.div_const 2
  have hreflectT : Tendsto reflect (nhds (p₀, 0)) (nhds (p₀, 0)) := by
    simpa [reflect] using hreflect.continuousAt.tendsto
  have hmemReflect := hreflectT.eventually hmem
  refine ⟨C, B, hC, hB, ?_⟩
  filter_upwards
      [hmem, hmemReflect, hbeven, hzeven, hfactor] with
      p hp hpReflect hbEven hzEven hpFactor
  have hpReflect' :
      b p = -p.2 * a (reflect p) + z p * c (reflect p) := by
    rw [show reflect p = (p.1, -p.2) by rfl] at hpReflect
    rw [hbEven, hzEven] at hpReflect
    simpa using hpReflect
  have hpFactor' : evenRemainder p = p.2 ^ 2 * B₀ p := by
    simpa [smul_eq_mul] using hpFactor
  calc
    b p = ((p.2 * a p + z p * c p) +
          (-p.2 * a (reflect p) + z p * c (reflect p))) / 2 := by
      linarith [hp, hpReflect']
    _ = z p * C p + evenRemainder p / 2 := by
      simp only [C, evenRemainder]
      ring
    _ = z p * C p + p.2 ^ 2 * B p := by
      rw [hpFactor']
      simp only [B]
      ring

/-- Recovery converts the signed square produced above to an endpoint gap.
The unit `u` may absorb the normalization used by the weight-recovery
formula `y² = u d`. -/
theorem exists_continuousAt_even_span_pair_recovery_promotion
    {p₀ : P} {b z a c d u : P × ℝ → ℝ}
    (ha : ContDiffAt ℝ 2 a (p₀, 0))
    (hc : ContinuousAt c (p₀, 0))
    (hu : ContinuousAt u (p₀, 0))
    (hmem : ∀ᶠ p in nhds (p₀, 0),
      b p = p.2 * a p + z p * c p)
    (hbeven :
      (fun p : P × ℝ ↦ b (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] b)
    (hzeven :
      (fun p : P × ℝ ↦ z (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] z)
    (hrecovery : ∀ᶠ p in nhds (p₀, 0),
      p.2 ^ 2 = u p * d p) :
    ∃ C B : P × ℝ → ℝ,
      ContinuousAt C (p₀, 0) ∧
      ContinuousAt B (p₀, 0) ∧
      ∀ᶠ p in nhds (p₀, 0),
        b p = z p * C p + d p * B p := by
  obtain ⟨C, B₀, hC, hB₀, hpromote⟩ :=
    exists_continuousAt_even_span_pair_sq_promotion
      ha hc hmem hbeven hzeven
  let B : P × ℝ → ℝ := fun p ↦ u p * B₀ p
  have hB : ContinuousAt B (p₀, 0) := hu.mul hB₀
  refine ⟨C, B, hC, hB, ?_⟩
  filter_upwards [hpromote, hrecovery] with p hp hrecover
  rw [hp, hrecover]
  dsimp [B]
  ring

/-! ## The complete post-outer-square promotion -/

/-- The smallest collision-local form needed after the `x²` outer
division.  The first identity is the intrinsic first jet

`q = z L + s² b`.

The second is a smooth representative of the colon conclusion
`b ∈ (y,z)`.  Signed reflection and recovery then give exactly

`q = z A + d s² B`.

This theorem remains valid when both ordinary derivatives of the normals
vanish: neither normal is used as a chart coordinate. -/
theorem exists_continuousAt_primary_colon_promotion_after_outer_square
    {p₀ : P} {q z s L b a c d u : P × ℝ → ℝ}
    (hL : ContinuousAt L (p₀, 0))
    (hs : ContinuousAt s (p₀, 0))
    (ha : ContDiffAt ℝ 2 a (p₀, 0))
    (hc : ContinuousAt c (p₀, 0))
    (hu : ContinuousAt u (p₀, 0))
    (hjet : ∀ᶠ p in nhds (p₀, 0),
      q p = z p * L p + s p ^ 2 * b p)
    (hcolon : ∀ᶠ p in nhds (p₀, 0),
      b p = p.2 * a p + z p * c p)
    (hbeven :
      (fun p : P × ℝ ↦ b (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] b)
    (hzeven :
      (fun p : P × ℝ ↦ z (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] z)
    (hrecovery : ∀ᶠ p in nhds (p₀, 0),
      p.2 ^ 2 = u p * d p) :
    ∃ A B : P × ℝ → ℝ,
      ContinuousAt A (p₀, 0) ∧
      ContinuousAt B (p₀, 0) ∧
      ∀ᶠ p in nhds (p₀, 0),
        q p = z p * A p + d p * s p ^ 2 * B p := by
  obtain ⟨C, B, hC, hB, hb⟩ :=
    exists_continuousAt_even_span_pair_recovery_promotion
      ha hc hu hcolon hbeven hzeven hrecovery
  let A : P × ℝ → ℝ := fun p ↦ L p + s p ^ 2 * C p
  have hA : ContinuousAt A (p₀, 0) := by
    exact hL.add ((hs.pow 2).mul hC)
  refine ⟨A, B, hA, hB, ?_⟩
  filter_upwards [hjet, hb] with p hpJet hpB
  rw [hpJet, hpB]
  dsimp [A]
  ring

/-- Direct consumer of the analytic colon identity.  A radical
complete-intersection argument supplies `hcolon`; the fixed opposite face
supplies `hface`.  The conclusion is the collision-safe membership

`q ∈ (z, d s²)`

with continuous coefficient representatives. -/
theorem exists_continuousAt_primary_promotion_of_smooth_face_colon
    {p₀ : P} {q z s L b d u : P × ℝ → ℝ}
    (hL : ContinuousAt L (p₀, 0))
    (hs : ContinuousAt s (p₀, 0))
    (hu : ContinuousAt u (p₀, 0))
    (hb : AnalyticAt ℝ b (p₀, 0))
    (hjet : ∀ᶠ p in nhds (p₀, 0),
      q p = z p * L p + s p ^ 2 * b p)
    (hcolon : AnalyticPairColonCancellationAt s
      (fun p : P × ℝ ↦ p.2) z (p₀, 0))
    (hface : AnalyticPairIdealMembershipAt
      (s ^ 2 * b) (fun p : P × ℝ ↦ p.2) z (p₀, 0))
    (hbeven :
      (fun p : P × ℝ ↦ b (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] b)
    (hzeven :
      (fun p : P × ℝ ↦ z (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] z)
    (hrecovery : ∀ᶠ p in nhds (p₀, 0),
      p.2 ^ 2 = u p * d p) :
    ∃ A B : P × ℝ → ℝ,
      ContinuousAt A (p₀, 0) ∧
      ContinuousAt B (p₀, 0) ∧
      ∀ᶠ p in nhds (p₀, 0),
        q p = z p * A p + d p * s p ^ 2 * B p := by
  have hbmem := hcolon b hb hface
  obtain ⟨a, c, ha, hc, hmem⟩ := hbmem.toSmoothPairData
  have hmemPoint : ∀ᶠ p in nhds (p₀, 0),
      b p = p.2 * a p + z p * c p := by
    filter_upwards [hmem] with p hp
    exact hp
  exact exists_continuousAt_primary_colon_promotion_after_outer_square
    hL hs ha hc.continuousAt hu hjet hmemPoint
      hbeven hzeven hrecovery

/-- Reflected endpoint form.  It is a separate declaration so
the upper-root adapter can use the same API after exchanging
`(rho,x,dRho)` with `(sigma,y,dSigma)`. -/
theorem exists_continuousAt_reflected_colon_promotion_after_outer_square
    {p₀ : P} {q z s L b a c d u : P × ℝ → ℝ}
    (hL : ContinuousAt L (p₀, 0))
    (hs : ContinuousAt s (p₀, 0))
    (ha : ContDiffAt ℝ 2 a (p₀, 0))
    (hc : ContinuousAt c (p₀, 0))
    (hu : ContinuousAt u (p₀, 0))
    (hjet : ∀ᶠ p in nhds (p₀, 0),
      q p = z p * L p + s p ^ 2 * b p)
    (hcolon : ∀ᶠ p in nhds (p₀, 0),
      b p = p.2 * a p + z p * c p)
    (hbeven :
      (fun p : P × ℝ ↦ b (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] b)
    (hzeven :
      (fun p : P × ℝ ↦ z (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] z)
    (hrecovery : ∀ᶠ p in nhds (p₀, 0),
      p.2 ^ 2 = u p * d p) :
    ∃ A B : P × ℝ → ℝ,
      ContinuousAt A (p₀, 0) ∧
      ContinuousAt B (p₀, 0) ∧
      ∀ᶠ p in nhds (p₀, 0),
        q p = z p * A p + d p * s p ^ 2 * B p := by
  exact exists_continuousAt_primary_colon_promotion_after_outer_square
    hL hs ha hc hu hjet hcolon hbeven hzeven hrecovery

/-- Reflected direct consumer of the analytic colon identity. -/
theorem exists_continuousAt_reflected_promotion_of_smooth_face_colon
    {p₀ : P} {q z s L b d u : P × ℝ → ℝ}
    (hL : ContinuousAt L (p₀, 0))
    (hs : ContinuousAt s (p₀, 0))
    (hu : ContinuousAt u (p₀, 0))
    (hb : AnalyticAt ℝ b (p₀, 0))
    (hjet : ∀ᶠ p in nhds (p₀, 0),
      q p = z p * L p + s p ^ 2 * b p)
    (hcolon : AnalyticPairColonCancellationAt s
      (fun p : P × ℝ ↦ p.2) z (p₀, 0))
    (hface : AnalyticPairIdealMembershipAt
      (s ^ 2 * b) (fun p : P × ℝ ↦ p.2) z (p₀, 0))
    (hbeven :
      (fun p : P × ℝ ↦ b (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] b)
    (hzeven :
      (fun p : P × ℝ ↦ z (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] z)
    (hrecovery : ∀ᶠ p in nhds (p₀, 0),
      p.2 ^ 2 = u p * d p) :
    ∃ A B : P × ℝ → ℝ,
      ContinuousAt A (p₀, 0) ∧
      ContinuousAt B (p₀, 0) ∧
      ∀ᶠ p in nhds (p₀, 0),
        q p = z p * A p + d p * s p ^ 2 * B p := by
  exact exists_continuousAt_primary_promotion_of_smooth_face_colon
    hL hs hu hb hjet hcolon hface hbeven hzeven hrecovery

end

end ProofProject
