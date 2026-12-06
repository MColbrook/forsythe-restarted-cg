module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Mathlib.Topology.Germ

@[expose] public section


/-!
# Analytic-germ ideal squares and colon cancellation

The collision argument takes place in a local ring of
real-analytic germs. It is important not to replace that ring by the ring
of all function germs: multiplication by a function vanishing at the base
point is never cancellable in the latter ring.

This file supplies a small, model of the correct ring. It also
records the two purely local-algebraic operations used in colon-ideal identity and the endpoint factorization:

* membership in the square of a two-generated ideal gives the triangular
 decomposition `q = z * L + s^2 * b` after the terms containing `z` are
 absorbed;
* a non-zero-divisor in the quotient by `(g,h)` cancels from ideal
 membership, and hence so does its square.

No assertion that a particular six-node germ is a non-zero-divisor is made
here. That is the geometric input of the source's reduced-component
argument.
-/

namespace ProofProject

noncomputable section

open Filter

variable {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The subring of real-valued germs at `x` which have a real-analytic
representative. -/
def realAnalyticGermSubring (x : E) :
    Subring (Filter.Germ (nhds x) ℝ) where
  carrier := {F | ∃ f : E → ℝ,
    (f : Filter.Germ (nhds x) ℝ) = F ∧ AnalyticAt ℝ f x}
  zero_mem' := ⟨0, rfl, analyticAt_const⟩
  one_mem' := ⟨1, rfl, analyticAt_const⟩
  add_mem' := by
    rintro F G ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    refine ⟨f + g, ?_, hf.add hg⟩
    rfl
  mul_mem' := by
    rintro F G ⟨f, rfl, hf⟩ ⟨g, rfl, hg⟩
    refine ⟨f * g, ?_, hf.mul hg⟩
    rfl
  neg_mem' := by
    rintro F ⟨f, rfl, hf⟩
    refine ⟨-f, ?_, hf.neg⟩
    rfl

/-- The local ring of real-analytic germs at `x`, represented as a
subring of the ordinary function-germ ring. -/
abbrev RealAnalyticGermAt (x : E) := realAnalyticGermSubring x

/-- Regard an analytic function as an element of the analytic-germ ring. -/
def analyticGermOfFun (x : E) (f : E → ℝ) (hf : AnalyticAt ℝ f x) :
    RealAnalyticGermAt x :=
  ⟨(f : Filter.Germ (nhds x) ℝ), f, rfl, hf⟩

@[simp]
theorem analyticGermOfFun_coe (x : E) (f : E → ℝ)
    (hf : AnalyticAt ℝ f x) :
    (analyticGermOfFun x f hf : Filter.Germ (nhds x) ℝ) = f :=
  rfl

@[simp]
theorem analyticGermOfFun_add (x : E) (f g : E → ℝ)
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    analyticGermOfFun x (f + g) (hf.add hg) =
      analyticGermOfFun x f hf + analyticGermOfFun x g hg :=
  rfl

@[simp]
theorem analyticGermOfFun_mul (x : E) (f g : E → ℝ)
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x) :
    analyticGermOfFun x (f * g) (hf.mul hg) =
      analyticGermOfFun x f hf * analyticGermOfFun x g hg :=
  rfl

/-- A nonvanishing analytic scalar germ is a unit, with an analytic
reciprocal representative. -/
theorem exists_analytic_germ_inverse
    {f : E → ℝ} {x : E} (hf : AnalyticAt ℝ f x) (hfx : f x ≠ 0) :
    ∃ fInv : RealAnalyticGermAt x,
      fInv * analyticGermOfFun x f hf = 1 := by
  have hfInv : AnalyticAt ℝ f⁻¹ x := hf.inv hfx
  let fInv : RealAnalyticGermAt x := analyticGermOfFun x f⁻¹ hfInv
  refine ⟨fInv, ?_⟩
  apply Subtype.ext
  apply Filter.Germ.coe_eq.mpr
  have hne : ∀ᶠ y in nhds x, f y ≠ 0 :=
    hf.continuousAt.eventually_ne hfx
  filter_upwards [hne] with y hy
  simp [fInv, hy]

/-! ## Two-generator ideal squares -/

/-- Root evaluation identity as a finite ring identity. Evaluating an affine normal at two
separated roots gives an invertible change of the two coefficient
generators. The hypothesis `gapInv * (sigma - rho) = 1` is the local-ring
spelling of the uniformly separated root gap being a unit. -/
theorem span_affine_coefficients_eq_span_root_evaluations
    {R : Type*} [CommRing R]
    (u0 u1 rho sigma gapInv : R)
    (hgap : gapInv * (sigma - rho) = 1) :
    Ideal.span ({u0, u1} : Set R) =
      Ideal.span ({u0 + u1 * rho, u0 + u1 * sigma} : Set R) := by
  apply le_antisymm
  · let J := Ideal.span
      ({u0 + u1 * rho, u0 + u1 * sigma} : Set R)
    have hzRho : u0 + u1 * rho ∈ J :=
      Ideal.subset_span (by simp [J])
    have hzSigma : u0 + u1 * sigma ∈ J :=
      Ideal.subset_span (by simp [J])
    have hu1 : u1 ∈ J := by
      have hmul : gapInv *
          ((u0 + u1 * sigma) - (u0 + u1 * rho)) ∈ J :=
        J.mul_mem_left gapInv (J.sub_mem hzSigma hzRho)
      have heq : gapInv *
          ((u0 + u1 * sigma) - (u0 + u1 * rho)) = u1 := by
        calc
          _ = (gapInv * (sigma - rho)) * u1 := by ring
          _ = 1 * u1 := by rw [hgap]
          _ = u1 := one_mul _
      rwa [heq] at hmul
    have hu0 : u0 ∈ J := by
      have hmul : rho * u1 ∈ J := J.mul_mem_left rho hu1
      convert J.sub_mem hzRho hmul using 1 <;> ring
    rw [Ideal.span_le]
    intro r hr
    rcases hr with rfl | rfl
    · exact hu0
    · exact hu1
  · let J := Ideal.span ({u0, u1} : Set R)
    have hu0 : u0 ∈ J := Ideal.subset_span (by simp [J])
    have hu1 : u1 ∈ J := Ideal.subset_span (by simp [J])
    have hzRho : u0 + u1 * rho ∈ J :=
      J.add_mem hu0 (J.mul_mem_right rho hu1)
    have hzSigma : u0 + u1 * sigma ∈ J :=
      J.add_mem hu0 (J.mul_mem_right sigma hu1)
    rw [Ideal.span_le]
    intro r hr
    rcases hr with rfl | rfl
    · exact hzRho
    · exact hzSigma

/-- Consequently the two descriptions also have identical ordinary
squares. This is the exact generator change used when ideal-membership criterion is read in
the root-normal coordinates of the root evaluation identity. -/
theorem span_affine_coefficients_sq_eq_span_root_evaluations_sq
    {R : Type*} [CommRing R]
    (u0 u1 rho sigma gapInv : R)
    (hgap : gapInv * (sigma - rho) = 1) :
    Ideal.span ({u0, u1} : Set R) ^ 2 =
      Ideal.span ({u0 + u1 * rho, u0 + u1 * sigma} : Set R) ^ 2 := by
  rw [span_affine_coefficients_eq_span_root_evaluations
    u0 u1 rho sigma gapInv hgap]

/-- Transport a concrete quadratic remainder from affine coefficient
generators to the two root evaluations. -/
theorem mem_span_root_evaluations_sq_of_mem_span_affine_coefficients_sq
    {R : Type*} [CommRing R]
    {r u0 u1 rho sigma gapInv : R}
    (hgap : gapInv * (sigma - rho) = 1)
    (hr : r ∈ Ideal.span ({u0, u1} : Set R) ^ 2) :
    r ∈ Ideal.span
      ({u0 + u1 * rho, u0 + u1 * sigma} : Set R) ^ 2 := by
  rwa [span_affine_coefficients_sq_eq_span_root_evaluations_sq
    u0 u1 rho sigma gapInv hgap] at hr

/-- The square of a two-generated ideal is generated by the three expected
quadratic monomials. -/
theorem span_pair_sq_eq_span_three
    {R : Type*} [CommRing R] (z s : R) :
    Ideal.span ({z, s} : Set R) ^ 2 =
      Ideal.span ({z ^ 2, z * s, s ^ 2} : Set R) := by
  rw [pow_two, Ideal.span_pair_mul_span_pair]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro r (hr | hr | hr | hr)
    · subst r
      exact Ideal.subset_span (by simp [pow_two])
    · subst r
      exact Ideal.subset_span (by simp)
    · subst r
      exact Ideal.subset_span (by simp [mul_comm])
    · subst r
      exact Ideal.subset_span (by simp [pow_two])
  · rw [Ideal.span_le]
    intro r hr
    rcases hr with hr | hr | hr
    · subst r
      exact Ideal.subset_span (by simp [pow_two])
    · subst r
      exact Ideal.subset_span (by simp)
    · subst r
      exact Ideal.subset_span (by simp [pow_two])

/-- Concrete coefficient form of membership in `(z,s)^2`. -/
theorem mem_span_pair_sq_iff
    {R : Type*} [CommRing R] {r z s : R} :
    r ∈ Ideal.span ({z, s} : Set R) ^ 2 ↔
      ∃ a b c : R, r = z ^ 2 * a + z * s * b + s ^ 2 * c := by
  rw [span_pair_sq_eq_span_three]
  constructor
  · intro hr
    rw [Ideal.mem_span_insert] at hr
    rcases hr with ⟨a, r', hr', har⟩
    rw [Ideal.mem_span_pair] at hr'
    rcases hr' with ⟨b, c, hbc⟩
    refine ⟨a, b, c, ?_⟩
    calc
      r = a * z ^ 2 + r' := har
      _ = z ^ 2 * a + z * s * b + s ^ 2 * c := by
        rw [← hbc]
        ring
  · rintro ⟨a, b, c, rfl⟩
    rw [Ideal.mem_span_insert]
    refine ⟨a, z * s * b + s ^ 2 * c, ?_, ?_⟩
    · rw [Ideal.mem_span_pair]
      exact ⟨b, c, by ring⟩
    · ring

/-- Absorb the `z^2` and `z*s` pieces of a quadratic remainder into the
linear `z` coefficient. -/
theorem exists_triangular_decomposition_of_sub_mem_span_pair_sq
    {R : Type*} [CommRing R] {q z s L : R}
    (h : q - z * L ∈ Ideal.span ({z, s} : Set R) ^ 2) :
    ∃ A b : R, q = z * A + s ^ 2 * b := by
  obtain ⟨a, c, b, hrem⟩ := mem_span_pair_sq_iff.mp h
  refine ⟨L + z * a + s * c, b, ?_⟩
  rw [show q = z * L + (q - z * L) by ring, hrem]
  ring

/-- Analytic-germ form of the outer-square cancellation.
If the remainder after removing `z * L` belongs to `(z,s)^2`, then the
terms of that square containing `z` may be absorbed into a new analytic
coefficient, leaving only an `s^2` remainder. -/
theorem exists_analytic_triangular_decomposition_of_sub_mem_span_pair_sq
    {q z s L : E → ℝ} {x : E}
    (hq : AnalyticAt ℝ q x) (hz : AnalyticAt ℝ z x)
    (hs : AnalyticAt ℝ s x) (hL : AnalyticAt ℝ L x)
    (hrem : analyticGermOfFun x q hq -
          analyticGermOfFun x z hz * analyticGermOfFun x L hL ∈
        Ideal.span ({analyticGermOfFun x z hz,
          analyticGermOfFun x s hs} : Set (RealAnalyticGermAt x)) ^ 2) :
    ∃ A b : E → ℝ,
      AnalyticAt ℝ A x ∧ AnalyticAt ℝ b x ∧
      q =ᶠ[nhds x] z * A + s ^ 2 * b := by
  obtain ⟨Ag, bg, hdecomp⟩ :=
    exists_triangular_decomposition_of_sub_mem_span_pair_sq hrem
  rcases Ag.property with ⟨A, hAg, hA⟩
  rcases bg.property with ⟨b, hbg, hb⟩
  refine ⟨A, b, hA, hb, ?_⟩
  apply Filter.Germ.coe_eq.mp
  calc
    (q : Filter.Germ (nhds x) ℝ) =
        (analyticGermOfFun x q hq : RealAnalyticGermAt x) := rfl
    _ = ((analyticGermOfFun x z hz * Ag +
          analyticGermOfFun x s hs ^ 2 * bg :
            RealAnalyticGermAt x) : Filter.Germ (nhds x) ℝ) :=
      congrArg Subtype.val hdecomp
    _ = (z : Filter.Germ (nhds x) ℝ) * A +
          (s : Filter.Germ (nhds x) ℝ) ^ 2 * b := by
      change (z : Filter.Germ (nhds x) ℝ) *
          (Ag : Filter.Germ (nhds x) ℝ) +
        (s : Filter.Germ (nhds x) ℝ) ^ 2 *
          (bg : Filter.Germ (nhds x) ℝ) = _
      rw [← hAg, ← hbg]
    _ = (z * A + s ^ 2 * b : E → ℝ) := by
      rw [Filter.Germ.coe_add, Filter.Germ.coe_mul,
        Filter.Germ.coe_mul, Filter.Germ.coe_pow]

/-! ## Colon cancellation in the correct quotient ring -/

/-- The reduced-component criterion. In a radical
quotient, an element which belongs to no minimal prime is a
non-zero-divisor. This formulation does not require a spurious nonzero
ordinary derivative: it applies equally when the generators begin in
order two at a tied collision. -/
theorem isSMulRegular_quotient_of_isRadical_of_not_mem_minimalPrimes
    {R : Type*} [CommRing R] {I : Ideal R} {s : R}
    (hI : I.IsRadical)
    (hs : ∀ p ∈ I.minimalPrimes, s ∉ p) :
    IsSMulRegular (R ⧸ I) s := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem I s]
  intro r hsr
  have hsr' : s * r ∈ I := by simpa [smul_eq_mul] using hsr
  have hrRadical : r ∈ I.radical := by
    rw [← Ideal.sInf_minimalPrimes, Ideal.mem_sInf]
    intro p hp
    exact (hp.isPrime.mem_or_mem (hp.le hsr')).resolve_left (hs p hp)
  rwa [hI.radical] at hrRadical

/-- If multiplication by `s` is injective on `R/I`, then multiplication by
`s^2` is injective there as well. -/
theorem isSMulRegular_sq_on_quotient
    {R : Type*} [CommRing R] {I : Ideal R} {s : R}
    (hs : IsSMulRegular (R ⧸ I) s) :
    IsSMulRegular (R ⧸ I) (s ^ 2) := by
  intro a b hab
  apply hs
  apply hs
  simpa only [pow_two, mul_smul] using hab

/-- Quotient regularity gives the element-colon cancellation direction
without introducing a separate colon-ideal definition. -/
theorem mem_ideal_of_sq_mul_mem_of_isSMulRegular_quotient
    {R : Type*} [CommRing R] {I : Ideal R} {s r : R}
    (hs : IsSMulRegular (R ⧸ I) s)
    (hr : s ^ 2 * r ∈ I) :
    r ∈ I := by
  have hs2 := isSMulRegular_sq_on_quotient hs
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  apply hs2
  have hzero : Ideal.Quotient.mk I (s ^ 2 * r) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr hr
  change Ideal.Quotient.mk I (s ^ 2 * r) =
    Ideal.Quotient.mk I (s ^ 2 * 0)
  simpa using hzero

/-- Colon-ideal identity in its reduced-component form: radicality of the horizontal
face and avoidance of all of its minimal primes by the opposite normal
imply cancellation of the opposite-normal square. -/
theorem mem_ideal_of_sq_mul_mem_of_isRadical_of_not_mem_minimalPrimes
    {R : Type*} [CommRing R] {I : Ideal R} {s r : R}
    (hI : I.IsRadical)
    (hs : ∀ p ∈ I.minimalPrimes, s ∉ p)
    (hr : s ^ 2 * r ∈ I) :
    r ∈ I := by
  exact mem_ideal_of_sq_mul_mem_of_isSMulRegular_quotient
    (isSMulRegular_quotient_of_isRadical_of_not_mem_minimalPrimes hI hs) hr

/-- Endpoint factorization as the precise cancellation operation it performs. The
unmixedness argument supplies regularity of the outer signed
amplitude on the quotient by `I²`; once that input is present, division by
its square preserves membership in `I²`. -/
theorem mem_ideal_sq_of_outer_sq_mul_mem_of_isSMulRegular_quotient
    {R : Type*} [CommRing R] {I : Ideal R} {x r : R}
    (hx : IsSMulRegular (R ⧸ I ^ 2) x)
    (hr : x ^ 2 * r ∈ I ^ 2) :
    r ∈ I ^ 2 := by
  exact mem_ideal_of_sq_mul_mem_of_isSMulRegular_quotient hx hr

/-! ## Generic-to-ordinary membership through associated primes -/

/-- A local-to-global membership criterion in the precise form. If a quotient has no associated primes beyond the minimal primes
of `I`, then membership after localizing at every minimal prime of `I`
already implies ordinary membership in `I`.

The localization hypothesis is written without choosing localization
rings: `s ∉ p` and `s * r ∈ I` is exactly the existence of a denominator
which kills the class of `r` in the localization at `p`. -/
theorem mem_ideal_of_generic_membership_of_associatedPrimes_subset_minimalPrimes
    {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} {r : R}
    (hAss : associatedPrimes R (R ⧸ I) ⊆ I.minimalPrimes)
    (hgeneric : ∀ p ∈ I.minimalPrimes,
      ∃ s : R, s ∉ p ∧ s * r ∈ I) :
    r ∈ I := by
  by_contra hr
  have hrq : Ideal.Quotient.mk I r ≠ 0 := by
    intro hrq
    exact hr (Ideal.Quotient.eq_zero_iff_mem.mp hrq)
  obtain ⟨p, hpAss, hAnn⟩ :=
    exists_le_isAssociatedPrime_of_isNoetherianRing R
      (Ideal.Quotient.mk I r) hrq
  have hpMin : p ∈ I.minimalPrimes := hAss hpAss
  obtain ⟨s, hsNot, hsr⟩ := hgeneric p hpMin
  apply hsNot
  apply hAnn
  rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
  change Ideal.Quotient.mk I (s * r) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hsr

/-- Ideal-membership criterion at exponent two. Generic square membership promotes
to ordinary square membership once `R / I²` has no embedded associated
prime. -/
theorem mem_ideal_sq_of_generic_membership_of_associatedPrimes_subset_minimalPrimes
    {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I : Ideal R} {r : R}
    (hAss : associatedPrimes R (R ⧸ I ^ 2) ⊆ (I ^ 2).minimalPrimes)
    (hgeneric : ∀ p ∈ (I ^ 2).minimalPrimes,
      ∃ s : R, s ∉ p ∧ s * r ∈ I ^ 2) :
    r ∈ I ^ 2 := by
  exact
    mem_ideal_of_generic_membership_of_associatedPrimes_subset_minimalPrimes
      hAss hgeneric

/-! ## Analytic representative interfaces -/

/-- Analytic representative form of membership in a two-generated local
ideal. -/
def AnalyticPairIdealMembershipAt
    (f g h : E → ℝ) (x : E) : Prop :=
  ∃ coeffG coeffH : E → ℝ,
    AnalyticAt ℝ coeffG x ∧
    AnalyticAt ℝ coeffH x ∧
    f =ᶠ[nhds x] g * coeffG + h * coeffH

/-- The analytic-germ cancellation direction corresponding to
`((g,h) : s^2) = (g,h)`.  The quantified function is required to be
analytic; this restriction is essential. -/
def AnalyticPairColonCancellationAt
    (s g h : E → ℝ) (x : E) : Prop :=
  ∀ f : E → ℝ, AnalyticAt ℝ f x →
    AnalyticPairIdealMembershipAt (s ^ 2 * f) g h x →
      AnalyticPairIdealMembershipAt f g h x

/-- Ideal membership of analytic germs is equivalent to an analytic local
coefficient representation. -/
theorem analyticPairIdealMembershipAt_iff_mem_span
    {f g h : E → ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) (hg : AnalyticAt ℝ g x)
    (hh : AnalyticAt ℝ h x) :
    AnalyticPairIdealMembershipAt f g h x ↔
      analyticGermOfFun x f hf ∈
        Ideal.span ({analyticGermOfFun x g hg,
          analyticGermOfFun x h hh} : Set (RealAnalyticGermAt x)) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    rw [Ideal.mem_span_pair]
    refine ⟨analyticGermOfFun x a ha, analyticGermOfFun x b hb, ?_⟩
    apply Subtype.ext
    apply Filter.Germ.coe_eq.mpr
    filter_upwards [hab] with y hy
    rw [hy]
    change a y * g y + b y * h y = g y * a y + h y * b y
    ring
  · intro hmem
    rw [Ideal.mem_span_pair] at hmem
    rcases hmem with ⟨A, B, hAB⟩
    rcases A.property with ⟨a, haGerm, ha⟩
    rcases B.property with ⟨b, hbGerm, hb⟩
    refine ⟨a, b, ha, hb, ?_⟩
    apply Filter.Germ.coe_eq.mp
    calc
      (f : Filter.Germ (nhds x) ℝ) =
          (analyticGermOfFun x f hf : RealAnalyticGermAt x) := rfl
      _ = ((A * analyticGermOfFun x g hg +
          B * analyticGermOfFun x h hh : RealAnalyticGermAt x) :
            Filter.Germ (nhds x) ℝ) :=
        congrArg Subtype.val hAB.symm
      _ = (A : Filter.Germ (nhds x) ℝ) * g +
          (B : Filter.Germ (nhds x) ℝ) * h := rfl
      _ = (a : Filter.Germ (nhds x) ℝ) * g +
          (b : Filter.Germ (nhds x) ℝ) * h := by
            rw [haGerm, hbGerm]
      _ = (g * a + h * b : E → ℝ) := by
            rw [Filter.Germ.coe_add, Filter.Germ.coe_mul,
              Filter.Germ.coe_mul]
            ring

/-- A non-zero-divisor in the analytic quotient proves the
analytic colon-cancellation interface consumed by the collision adapter. -/
theorem analyticPairColonCancellationAt_of_isSMulRegular
    {s g h : E → ℝ} {x : E}
    (hsA : AnalyticAt ℝ s x) (hgA : AnalyticAt ℝ g x)
    (hhA : AnalyticAt ℝ h x)
    (hregular : IsSMulRegular
      (RealAnalyticGermAt x ⧸
        Ideal.span ({analyticGermOfFun x g hgA,
          analyticGermOfFun x h hhA} : Set (RealAnalyticGermAt x)))
      (analyticGermOfFun x s hsA)) :
    AnalyticPairColonCancellationAt s g h x := by
  intro f hf hface
  let I : Ideal (RealAnalyticGermAt x) :=
    Ideal.span ({analyticGermOfFun x g hgA,
      analyticGermOfFun x h hhA} : Set (RealAnalyticGermAt x))
  have hs2fA : AnalyticAt ℝ (s ^ 2 * f) x := by
    fun_prop
  have hfaceRing : analyticGermOfFun x (s ^ 2 * f) hs2fA ∈ I :=
    (analyticPairIdealMembershipAt_iff_mem_span hs2fA hgA hhA).mp hface
  have hfactorGerm : analyticGermOfFun x (s ^ 2 * f) hs2fA =
      (analyticGermOfFun x s hsA) ^ 2 * analyticGermOfFun x f hf := by
    apply Subtype.ext
    rfl
  have hproduct : (analyticGermOfFun x s hsA) ^ 2 *
      analyticGermOfFun x f hf ∈ I := by
    rw [← hfactorGerm]
    exact hfaceRing
  have hfRing : analyticGermOfFun x f hf ∈ I :=
    mem_ideal_of_sq_mul_mem_of_isSMulRegular_quotient hregular hproduct
  exact (analyticPairIdealMembershipAt_iff_mem_span hf hgA hhA).mpr hfRing

/-- Direct analytic-germ spelling of the component argument. The
horizontal face ideal is radical, and the opposite root normal avoids all
of its minimal primes; these two geometric facts produce the colon
cancellation consumed by the signed adapter. -/
theorem analyticPairColonCancellationAt_of_isRadical_of_not_mem_minimalPrimes
    {s g h : E → ℝ} {x : E}
    (hsA : AnalyticAt ℝ s x) (hgA : AnalyticAt ℝ g x)
    (hhA : AnalyticAt ℝ h x)
    (hI : (Ideal.span ({analyticGermOfFun x g hgA,
      analyticGermOfFun x h hhA} : Set (RealAnalyticGermAt x))).IsRadical)
    (havoid : ∀ p ∈
        (Ideal.span ({analyticGermOfFun x g hgA,
          analyticGermOfFun x h hhA} :
            Set (RealAnalyticGermAt x))).minimalPrimes,
      analyticGermOfFun x s hsA ∉ p) :
    AnalyticPairColonCancellationAt s g h x := by
  apply analyticPairColonCancellationAt_of_isSMulRegular hsA hgA hhA
  exact isSMulRegular_quotient_of_isRadical_of_not_mem_minimalPrimes
    hI havoid

/-- Analytic membership supplies the `C²` coefficient representatives
needed by the later signed-reflection/Hadamard argument. -/
theorem AnalyticPairIdealMembershipAt.toSmoothPairData
    {f g h : E → ℝ} {x : E}
    (hmem : AnalyticPairIdealMembershipAt f g h x) :
    ∃ coeffG coeffH : E → ℝ,
      ContDiffAt ℝ 2 coeffG x ∧
      ContDiffAt ℝ 2 coeffH x ∧
      f =ᶠ[nhds x] g * coeffG + h * coeffH := by
  rcases hmem with ⟨a, b, ha, hb, hab⟩
  exact ⟨a, b, ha.contDiffAt, hb.contDiffAt, hab⟩

end

end ProofProject
