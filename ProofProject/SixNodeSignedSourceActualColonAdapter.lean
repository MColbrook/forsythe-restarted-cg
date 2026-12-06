module

public import ProofProject.SixNodeSignedSourceColonPromotion
public import ProofProject.SixNodeSignedEndpointCrossAmplitudeSymmetry
public import ProofProject.SixNodeSignedEndpointNormalCoordinates
public import ProofProject.SmoothLocalSquareCancellation

@[expose] public section


/-!
# Actual raw signed-source adapter for collision colon promotion

The affine normal is evaluated at the two moving roots directly in the raw
signed-weight chart. These functions are smooth and separately even at
every boundary-regular fixed base, including tied factor collisions. No
factor-chart inverse occurs in their definitions or proofs.

The final theorem transports an actual lower outer quotient through the
collision-safe colon promotion. Its only non-formal inputs are the
intrinsic square-jet and the smooth analytic face-colon cancellation from
the ideal-membership criterion.
-/

namespace ProofProject

noncomputable section

open Filter

set_option maxHeartbeats 4000000

/-! ## Actual moving-root normal values in the raw chart -/

/-- Current affine normal evaluated at the current lower labelled root. -/
def sixNodeSignedEndpointCurrentLowerMovingNormal
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) : ℝ :=
  (sixNodeExplicitFactorNormal lam
      (sixNodeSignedEndpointWeight base gamma beta pivot p)).eval
    (sixNodeSignedEndpointCurrentLowerRoot
      lam base gamma beta pivot p)

/-- Current affine normal evaluated at the current upper labelled root. -/
def sixNodeSignedEndpointCurrentUpperMovingNormal
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : SixNodeSignedEndpointWeightChartSpace gamma beta) : ℝ :=
  (sixNodeExplicitFactorNormal lam
      (sixNodeSignedEndpointWeight base gamma beta pivot p)).eval
    (sixNodeSignedEndpointCurrentUpperRoot
      lam base gamma beta pivot p)

/-- Both moving-root normal values are unchanged by lower signed-amplitude
reflection. -/
theorem sixNodeSignedEndpointCurrentMovingNormals_neg_lower
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) (x y : ℝ) :
    sixNodeSignedEndpointCurrentLowerMovingNormal
        lam base gamma beta pivot (v, (-x, y)) =
      sixNodeSignedEndpointCurrentLowerMovingNormal
        lam base gamma beta pivot (v, (x, y)) ∧
    sixNodeSignedEndpointCurrentUpperMovingNormal
        lam base gamma beta pivot (v, (-x, y)) =
      sixNodeSignedEndpointCurrentUpperMovingNormal
        lam base gamma beta pivot (v, (x, y)) := by
  constructor <;>
    simp only [sixNodeSignedEndpointCurrentLowerMovingNormal,
      sixNodeSignedEndpointCurrentUpperMovingNormal,
      sixNodeSignedEndpointCurrentLowerRoot,
      sixNodeSignedEndpointCurrentUpperRoot,
      sixNodeSignedEndpointCurrentQuadraticCoefficients] <;>
    rw [sixNodeSignedEndpointWeight_neg_lower]

/-- Both moving-root normal values are unchanged by upper signed-amplitude
reflection. -/
theorem sixNodeSignedEndpointCurrentMovingNormals_neg_upper
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (v : sixNodeSignedEndpointRetainedTangent gamma beta) (x y : ℝ) :
    sixNodeSignedEndpointCurrentLowerMovingNormal
        lam base gamma beta pivot (v, (x, -y)) =
      sixNodeSignedEndpointCurrentLowerMovingNormal
        lam base gamma beta pivot (v, (x, y)) ∧
    sixNodeSignedEndpointCurrentUpperMovingNormal
        lam base gamma beta pivot (v, (x, -y)) =
      sixNodeSignedEndpointCurrentUpperMovingNormal
        lam base gamma beta pivot (v, (x, y)) := by
  constructor <;>
    simp only [sixNodeSignedEndpointCurrentLowerMovingNormal,
      sixNodeSignedEndpointCurrentUpperMovingNormal,
      sixNodeSignedEndpointCurrentLowerRoot,
      sixNodeSignedEndpointCurrentUpperRoot,
      sixNodeSignedEndpointCurrentQuadraticCoefficients] <;>
    rw [sixNodeSignedEndpointWeight_neg_upper]

/-- The lower moving-root normal is smooth at every boundary-regular fixed
base.  The proof expands the locally affine normal by its two coefficients;
it does not use a factor-coordinate inverse. -/
theorem contDiffAt_sixNodeSignedEndpointCurrentLowerMovingNormal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointCurrentLowerMovingNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let W := sixNodeSignedEndpointWeight base gamma beta pivot
  let rho := sixNodeSignedEndpointCurrentLowerRoot
    lam base gamma beta pivot
  let U := fun p ↦ sixNodeExplicitFactorNormal lam (W p)
  have hW : ContDiffAt ℝ ⊤ W origin :=
    (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).contDiffAt
  have hW0 : W origin = base := by
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hcoeff (j : Fin 2) : ContDiffAt ℝ ⊤
      (fun p ↦ (U p).coeff (j : ℕ)) origin := by
    have houter := contDiffAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j
    have houter' : ContDiffAt ℝ ⊤
        (fun w ↦ (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ))
        (W origin) := by
      simpa [hW0] using houter
    exact houter'.comp origin hW
  have hrho : ContDiffAt ℝ ⊤ rho origin := by
    exact contDiffAt_sixNodeSignedEndpointCurrentLowerRoot
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  let explicit : SixNodeSignedEndpointWeightChartSpace gamma beta → ℝ :=
    fun p ↦ (U p).coeff 1 * rho p + (U p).coeff 0
  have hexplicit : ContDiffAt ℝ ⊤ explicit origin := by
    exact (hcoeff 1).mul hrho |>.add (hcoeff 0)
  have hregular :=
    eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hdet henergy hdetNext henergyNext
  have heq : sixNodeSignedEndpointCurrentLowerMovingNormal
      lam base gamma beta pivot =ᶠ[nhds origin] explicit := by
    filter_upwards [hregular] with p hp
    have hdegree : (U p).natDegree ≤ 1 :=
      sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    exact affinePolynomial_eval_eq_coefficients hdegree (rho p)
  exact hexplicit.congr_of_eventuallyEq heq

/-- Reflected smoothness of the upper moving-root normal. -/
theorem contDiffAt_sixNodeSignedEndpointCurrentUpperMovingNormal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointCurrentUpperMovingNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointWeightChartOrigin gamma beta) := by
  let origin := sixNodeSignedEndpointWeightChartOrigin gamma beta
  let W := sixNodeSignedEndpointWeight base gamma beta pivot
  let sigma := sixNodeSignedEndpointCurrentUpperRoot
    lam base gamma beta pivot
  let U := fun p ↦ sixNodeExplicitFactorNormal lam (W p)
  have hW : ContDiffAt ℝ ⊤ W origin :=
    (contDiff_sixNodeSignedEndpointWeight
      base gamma beta pivot).contDiffAt
  have hW0 : W origin = base := by
    exact sixNodeSignedEndpointWeight_origin base gamma beta pivot
  have hcoeff (j : Fin 2) : ContDiffAt ℝ ⊤
      (fun p ↦ (U p).coeff (j : ℕ)) origin := by
    have houter := contDiffAt_sixNodeExplicitFactorNormal_coeff
      hlam hdet henergy hdetNext j
    have houter' : ContDiffAt ℝ ⊤
        (fun w ↦ (sixNodeExplicitFactorNormal lam w).coeff (j : ℕ))
        (W origin) := by
      simpa [hW0] using houter
    exact houter'.comp origin hW
  have hsigma : ContDiffAt ℝ ⊤ sigma origin := by
    exact contDiffAt_sixNodeSignedEndpointCurrentUpperRoot
      hlam hdet henergy hgb hbaseGamma hbaseBeta
  let explicit : SixNodeSignedEndpointWeightChartSpace gamma beta → ℝ :=
    fun p ↦ (U p).coeff 1 * sigma p + (U p).coeff 0
  have hexplicit : ContDiffAt ℝ ⊤ explicit origin := by
    exact (hcoeff 1).mul hsigma |>.add (hcoeff 0)
  have hregular :=
    eventually_sixNodeSignedEndpointWeight_regular_denominators
      (gamma := gamma) (beta := beta) (pivot := pivot)
      hdet henergy hdetNext henergyNext
  have heq : sixNodeSignedEndpointCurrentUpperMovingNormal
      lam base gamma beta pivot =ᶠ[nhds origin] explicit := by
    filter_upwards [hregular] with p hp
    have hdegree : (U p).natDegree ≤ 1 :=
      sixNodeExplicitFactorNormal_natDegree_le_one_of_regular
        hlam hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
    exact affinePolynomial_eval_eq_coefficients hdegree (sigma p)
  exact hexplicit.congr_of_eventuallyEq heq

/-! ## Lower collision ordering -/

/-- Put the primary lower amplitude in the passive block and the opposite
upper amplitude last. -/
def sixNodeSignedEndpointLowerRawColonPack
    {gamma beta : Fin 6}
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :
    SixNodeSignedEndpointWeightChartSpace gamma beta :=
  (p.1.1, (p.1.2, p.2))

/-- Reorder the same point to the existing lower outer-division order,
where the lower amplitude is last. -/
def sixNodeSignedEndpointLowerRawOuterPack
    {gamma beta : Fin 6}
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :
    SixNodeSignedEndpointLowerPassive gamma beta × ℝ :=
  ((p.1.1, p.2), p.1.2)

/-- The actual lower intrinsic normal in collision order. -/
def sixNodeSignedEndpointLowerRawPrimaryNormal
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :
    ℝ :=
  sixNodeSignedEndpointCurrentLowerMovingNormal
    lam base gamma beta pivot (sixNodeSignedEndpointLowerRawColonPack p)

/-- The actual opposite normal in the same ordering. -/
def sixNodeSignedEndpointLowerRawOppositeNormal
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :
    ℝ :=
  sixNodeSignedEndpointCurrentUpperMovingNormal
    lam base gamma beta pivot (sixNodeSignedEndpointLowerRawColonPack p)

/-- Actual lower outer quotient, reordered so upper signed reflection is the
last-coordinate reflection used by the colon promotion. -/
def sixNodeSignedEndpointLowerRawOuterQuotient
    {gamma beta : Fin 6}
    (q : SixNodeSignedEndpointLowerPassive gamma beta × ℝ → ℝ)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :
    ℝ :=
  q (sixNodeSignedEndpointLowerRawOuterPack p)

/-- Every regular lower outer quotient inherits the exact upper-amplitude
reflection symmetry of the root increment. The factor identity
only gives this away from the lower-amplitude face; local square
cancellation extends it continuously across that face. -/
theorem eventually_sixNodeSignedEndpointLowerOuterQuotient_neg_opposite
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {q : SixNodeSignedEndpointLowerPassive gamma beta × ℝ → ℝ}
    (hq : ContDiffAt ℝ 4 q 0)
    (houter : ∀ᶠ p in nhds
        (0 : SixNodeSignedEndpointLowerPassive gamma beta × ℝ),
      sixNodeSignedEndpointLowerRootIncrementParameterized
          lam base gamma beta pivot p = p.2 ^ 2 * q p) :
    (fun p : SixNodeSignedEndpointLowerPassive gamma beta × ℝ ↦
        q ((p.1.1, -p.1.2), p.2)) =ᶠ[nhds 0] q := by
  let reflect : SixNodeSignedEndpointLowerPassive gamma beta × ℝ →
      SixNodeSignedEndpointLowerPassive gamma beta × ℝ :=
    fun p ↦ ((p.1.1, -p.1.2), p.2)
  let g : SixNodeSignedEndpointLowerPassive gamma beta × ℝ → ℝ :=
    fun p ↦ q (reflect p) - q p
  have hreflect : ContDiff ℝ 4 reflect := by
    dsimp [reflect]
    fun_prop
  have hreflect0 : reflect 0 = 0 := by
    simp [reflect]
  have hqReflect : ContDiffAt ℝ 4 (fun p ↦ q (reflect p)) 0 := by
    have houterAt : ContDiffAt ℝ 4 q (reflect 0) := by
      rw [hreflect0]
      exact hq
    exact houterAt.comp 0 hreflect.contDiffAt
  have hg : ContDiffAt ℝ 4 g 0 := hqReflect.sub hq
  have hreflectT : Tendsto reflect (nhds 0) (nhds 0) := by
    have hc : ContinuousAt reflect
        (0 : SixNodeSignedEndpointLowerPassive gamma beta × ℝ) :=
      hreflect.continuous.continuousAt
    simpa only [hreflect0] using hc.tendsto
  have houterReflect := hreflectT.eventually houter
  have hzero : ∀ᶠ p in nhds
      (0 : SixNodeSignedEndpointLowerPassive gamma beta × ℝ),
      p.2 ^ 2 * g p = 0 := by
    filter_upwards [houter, houterReflect] with p hp hpReflect
    have hsym := sixNodeSignedEndpointLowerRootIncrement_neg_upper
      lam base gamma beta pivot p.1.1 p.2 p.1.2
    change sixNodeSignedEndpointLowerRootIncrementParameterized
        lam base gamma beta pivot (reflect p) =
      sixNodeSignedEndpointLowerRootIncrementParameterized
        lam base gamma beta pivot p at hsym
    calc
      p.2 ^ 2 * g p =
          p.2 ^ 2 * q (reflect p) - p.2 ^ 2 * q p := by
            dsimp [g]
            ring
      _ = sixNodeSignedEndpointLowerRootIncrementParameterized
            lam base gamma beta pivot (reflect p) -
          sixNodeSignedEndpointLowerRootIncrementParameterized
            lam base gamma beta pivot p := by
              rw [hpReflect, hp]
      _ = 0 := sub_eq_zero.mpr hsym
  have hcancel :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero hg hzero
  filter_upwards [hcancel] with p hp
  exact sub_eq_zero.mp hp

/-- Collision-ordered form of the inherited opposite-amplitude symmetry. -/
theorem eventually_sixNodeSignedEndpointLowerRawOuterQuotient_neg_opposite
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {q : SixNodeSignedEndpointLowerPassive gamma beta × ℝ → ℝ}
    (hq : ContDiffAt ℝ 4 q 0)
    (houter : ∀ᶠ p in nhds
        (0 : SixNodeSignedEndpointLowerPassive gamma beta × ℝ),
      sixNodeSignedEndpointLowerRootIncrementParameterized
          lam base gamma beta pivot p = p.2 ^ 2 * q p) :
    (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        sixNodeSignedEndpointLowerRawOuterQuotient q (p.1, -p.2))
      =ᶠ[nhds 0]
    sixNodeSignedEndpointLowerRawOuterQuotient q := by
  have heven :=
    eventually_sixNodeSignedEndpointLowerOuterQuotient_neg_opposite
      hq houter
  let pack : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ →
      SixNodeSignedEndpointLowerPassive gamma beta × ℝ :=
    sixNodeSignedEndpointLowerRawOuterPack
  have hpack : Tendsto pack (nhds 0) (nhds 0) := by
    have hc : ContinuousAt pack 0 := by
      change ContinuousAt (fun p :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
          ((p.1.1, p.2), p.1.2)) 0
      fun_prop
    exact hc.tendsto
  have hpull := hpack.eventually heven
  filter_upwards [hpull] with p hp
  simpa [pack, sixNodeSignedEndpointLowerRawOuterQuotient,
    sixNodeSignedEndpointLowerRawOuterPack] using hp

/-- The raw primary normal is even in the opposite amplitude. -/
theorem sixNodeSignedEndpointLowerRawPrimaryNormal_neg_opposite
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :
    sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot (p.1, -p.2) =
      sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot p := by
  exact (sixNodeSignedEndpointCurrentMovingNormals_neg_upper
    lam base gamma beta pivot p.1.1 p.1.2 p.2).1

/-- The opposite normal is smooth in the collision ordering. -/
theorem contDiffAt_sixNodeSignedEndpointLowerRawOppositeNormal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot) 0 := by
  have houter := contDiffAt_sixNodeSignedEndpointCurrentUpperMovingNormal
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta
  have hpack : ContDiff ℝ ⊤
      (sixNodeSignedEndpointLowerRawColonPack (gamma := gamma) (beta := beta))
      := by
    change ContDiff ℝ ⊤ (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        (p.1.1, (p.1.2, p.2)))
    fun_prop
  have hpack0 : sixNodeSignedEndpointLowerRawColonPack
      (gamma := gamma) (beta := beta) 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    rfl
  have houter' : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointCurrentUpperMovingNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointLowerRawColonPack
        (gamma := gamma) (beta := beta) 0) := by
    rw [hpack0]
    exact houter
  exact houter'.comp 0 hpack.contDiffAt

/-! ## Reflection-invariant colon promotion -/

/-- If the quotient and both normal generators are even in the reflected
signed amplitude, the jet and face-membership representatives can be
averaged before colon promotion.  In particular, no preselected
face-square coefficient has to be assumed even. -/
theorem exists_continuousAt_primary_promotion_of_smooth_face_colon_of_even_jet
    {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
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
    (hqEven : (fun p : P × ℝ ↦ q (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] q)
    (hzEven : (fun p : P × ℝ ↦ z (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] z)
    (hsEven : (fun p : P × ℝ ↦ s (p.1, -p.2))
      =ᶠ[nhds (p₀, 0)] s)
    (hrecovery : ∀ᶠ p in nhds (p₀, 0), p.2 ^ 2 = u p * d p) :
    ∃ A B : P × ℝ → ℝ,
      ContinuousAt A (p₀, 0) ∧ ContinuousAt B (p₀, 0) ∧
      ∀ᶠ p in nhds (p₀, 0),
        q p = z p * A p + d p * s p ^ 2 * B p := by
  let reflect : P × ℝ → P × ℝ := fun p ↦ (p.1, -p.2)
  have hreflect : ContDiff ℝ 2 reflect := by
    dsimp [reflect]
    fun_prop
  have hreflectAnalytic : AnalyticAt ℝ reflect (p₀, 0) := by
    dsimp [reflect]
    exact analyticAt_fst.prod analyticAt_snd.neg
  have hreflect0 : reflect (p₀, 0) = (p₀, 0) := by
    simp [reflect]
  have hreflectT : Tendsto reflect (nhds (p₀, 0)) (nhds (p₀, 0)) := by
    have hc : ContinuousAt reflect (p₀, 0) :=
      hreflect.continuous.continuousAt
    simpa only [hreflect0] using hc.tendsto
  let Lsym := fun p ↦ (L p + L (reflect p)) / 2
  let bsym := fun p ↦ (b p + b (reflect p)) / 2
  have hLReflect : ContinuousAt (fun p ↦ L (reflect p)) (p₀, 0) := by
    have hLAt : ContinuousAt L (reflect (p₀, 0)) := by
      rw [hreflect0]
      exact hL
    exact hLAt.comp_of_eq hreflect.continuous.continuousAt rfl
  have hLsym : ContinuousAt Lsym (p₀, 0) :=
    (hL.add hLReflect).div_const 2
  have hbReflect : AnalyticAt ℝ (fun p ↦ b (reflect p)) (p₀, 0) := by
    have hbAt : AnalyticAt ℝ b (reflect (p₀, 0)) := by
      rw [hreflect0]
      exact hb
    exact hbAt.comp hreflectAnalytic
  have hbsym : AnalyticAt ℝ bsym (p₀, 0) :=
    (hb.add hbReflect).div_const
  have hjetReflect := hreflectT.eventually hjet
  have hjetSym : ∀ᶠ p in nhds (p₀, 0),
      q p = z p * Lsym p + s p ^ 2 * bsym p := by
    filter_upwards [hjet, hjetReflect, hqEven, hzEven, hsEven] with
        p hp hpReflect hqE hzE hsE
    calc
      q p = (q p + q (reflect p)) / 2 := by
        rw [hqE]
        ring
      _ = ((z p * L p + s p ^ 2 * b p) +
          (z (reflect p) * L (reflect p) +
            s (reflect p) ^ 2 * b (reflect p))) / 2 := by
        rw [hp, hpReflect]
      _ = z p * Lsym p + s p ^ 2 * bsym p := by
        rw [hzE, hsE]
        dsimp [Lsym, bsym]
        ring
  rcases hface with ⟨a, c, ha, hc, hmem⟩
  let asym := fun p ↦ (a p - a (reflect p)) / 2
  let csym := fun p ↦ (c p + c (reflect p)) / 2
  have haReflect : AnalyticAt ℝ (fun p ↦ a (reflect p)) (p₀, 0) := by
    have haAt : AnalyticAt ℝ a (reflect (p₀, 0)) := by
      rw [hreflect0]
      exact ha
    exact haAt.comp hreflectAnalytic
  have hcReflect : AnalyticAt ℝ (fun p ↦ c (reflect p)) (p₀, 0) := by
    have hcAt : AnalyticAt ℝ c (reflect (p₀, 0)) := by
      rw [hreflect0]
      exact hc
    exact hcAt.comp hreflectAnalytic
  have hasym : AnalyticAt ℝ asym (p₀, 0) :=
    (ha.sub haReflect).div_const
  have hcsym : AnalyticAt ℝ csym (p₀, 0) :=
    (hc.add hcReflect).div_const
  have hmemReflect := hreflectT.eventually hmem
  have hfaceSym : AnalyticPairIdealMembershipAt
      (s ^ 2 * bsym) (fun p : P × ℝ ↦ p.2) z (p₀, 0) := by
    refine ⟨asym, csym, hasym, hcsym, ?_⟩
    filter_upwards [hmem, hmemReflect, hzEven, hsEven] with
        p hp hpReflect hzE hsE
    change s p ^ 2 * b p = p.2 * a p + z p * c p at hp
    change s (reflect p) ^ 2 * b (reflect p) =
      (reflect p).2 * a (reflect p) + z (reflect p) * c (reflect p)
        at hpReflect
    calc
      s p ^ 2 * bsym p =
          (s p ^ 2 * b p + s (reflect p) ^ 2 * b (reflect p)) / 2 := by
        rw [hsE]
        dsimp [bsym]
        ring
      _ = ((p.2 * a p + z p * c p) +
          ((reflect p).2 * a (reflect p) +
            z (reflect p) * c (reflect p))) / 2 := by
        rw [hp, hpReflect]
      _ = p.2 * asym p + z p * csym p := by
        rw [hzE]
        dsimp [asym, csym, reflect]
        ring
  have hbsymEven :
      (fun p : P × ℝ ↦ bsym (p.1, -p.2)) =ᶠ[nhds (p₀, 0)] bsym := by
    filter_upwards [] with p
    dsimp [bsym, reflect]
    ring
  exact exists_continuousAt_primary_promotion_of_smooth_face_colon
    hLsym hs hu hbsym hjetSym hcolon hfaceSym hbsymEven hzEven hrecovery

/-- Convert the remaining own-amplitude square to the intrinsic primary
endpoint gap. This is the final bookkeeping step from the raw colon form
to the recurrence form. -/
theorem exists_continuousAt_primaryGap_normalForm_of_outerSquare
    {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    {p₀ : P}
    {delta outerSq z s A B dPrimary dOpposite unit : P → ℝ}
    (hA : ContinuousAt A p₀) (hB : ContinuousAt B p₀)
    (hunit : ContinuousAt unit p₀)
    (hform : ∀ᶠ p in nhds p₀,
      delta p = outerSq p *
        (z p * A p + dOpposite p * s p ^ 2 * B p))
    (hrecovery : ∀ᶠ p in nhds p₀,
      outerSq p = unit p * dPrimary p) :
    ∃ A' B' : P → ℝ,
      ContinuousAt A' p₀ ∧ ContinuousAt B' p₀ ∧
      ∀ᶠ p in nhds p₀,
        delta p = dPrimary p *
          (z p * A' p + dOpposite p * s p ^ 2 * B' p) := by
  let A' : P → ℝ := fun p ↦ unit p * A p
  let B' : P → ℝ := fun p ↦ unit p * B p
  have hA' : ContinuousAt A' p₀ := hunit.mul hA
  have hB' : ContinuousAt B' p₀ := hunit.mul hB
  refine ⟨A', B', hA', hB', ?_⟩
  filter_upwards [hform, hrecovery] with p hp hrecover
  rw [hp, hrecover]
  dsimp [A', B']
  ring

/-! ## Actual lower outer-quotient consumer -/

/-- Instantiation of the collision colon promotion on the lower
outer quotient in the raw signed chart.

The hypotheses `hjet`, `hface`, and `hcolonCancel` are precisely the three
analytic-ideal conclusions supplied informally by the radical complete
intersection argument. All coordinate transport, moving-normal
regularity, signed symmetry, outer division, and recovery bookkeeping are
handled here. -/
theorem exists_sixNodeSignedEndpointLowerRootIncrement_raw_colon_normalForm
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    {qOuter : SixNodeSignedEndpointLowerPassive gamma beta × ℝ → ℝ}
    (hqOuter : ContDiffAt ℝ 4 qOuter 0)
    (houter : ∀ᶠ p in nhds
        (0 : SixNodeSignedEndpointLowerPassive gamma beta × ℝ),
      sixNodeSignedEndpointLowerRootIncrementParameterized
          lam base gamma beta pivot p = p.2 ^ 2 * qOuter p)
    {L b d u :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hL : ContinuousAt L 0)
    (hu : ContinuousAt u 0)
    (hb : AnalyticAt ℝ b 0)
    (hjet : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointLowerRawOuterQuotient qOuter p =
        sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p * L p +
          sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * b p)
    (hcolonCancel : AnalyticPairColonCancellationAt
      (sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hface : AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot ^ 2 * b)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hrecovery : ∀ᶠ p in nhds 0, p.2 ^ 2 = u p * d p) :
    ∃ A B :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      ContinuousAt A 0 ∧ ContinuousAt B 0 ∧
      ∀ᶠ p in nhds 0,
        sixNodeSignedEndpointLowerRootIncrement
            lam base gamma beta pivot
              (sixNodeSignedEndpointLowerRawColonPack p) =
          p.1.2 ^ 2 *
            (sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p * A p +
              d p *
                sixNodeSignedEndpointLowerRawOppositeNormal
                    lam base gamma beta pivot p ^ 2 * B p) := by
  let reflect :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ →
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ :=
    fun p ↦ (p.1, -p.2)
  have hreflect : ContDiff ℝ 2 reflect := by
    dsimp [reflect]
    fun_prop
  have hreflectAnalytic : AnalyticAt ℝ reflect 0 := by
    dsimp [reflect]
    exact analyticAt_fst.prod analyticAt_snd.neg
  have hreflect0 : reflect 0 = 0 := by
    simp [reflect]
  have hreflectT : Tendsto reflect (nhds 0) (nhds 0) := by
    have hc : ContinuousAt reflect
        (0 : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :=
      hreflect.continuous.continuousAt
    simpa only [hreflect0] using hc.tendsto
  have hs :=
    (contDiffAt_sixNodeSignedEndpointLowerRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).continuousAt
  have hqEven :=
    eventually_sixNodeSignedEndpointLowerRawOuterQuotient_neg_opposite
      hqOuter houter
  have hzEven :
      (fun p ↦ sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot (p.1, -p.2)) =ᶠ[nhds 0]
      sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointLowerRawPrimaryNormal_neg_opposite
      lam base gamma beta pivot p
  have hsEven :
      (fun p ↦ sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot (p.1, -p.2)) =ᶠ[nhds 0]
      sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointCurrentMovingNormals_neg_upper
      lam base gamma beta pivot p.1.1 p.1.2 p.2).2
  let Lsym := fun p ↦ (L p + L (reflect p)) / 2
  let bsym := fun p ↦ (b p + b (reflect p)) / 2
  have hLReflect : ContinuousAt (fun p ↦ L (reflect p)) 0 := by
    have hLAt : ContinuousAt L (reflect 0) := by
      rw [hreflect0]
      exact hL
    exact hLAt.comp_of_eq hreflect.continuous.continuousAt rfl
  have hLsym : ContinuousAt Lsym 0 := by
    exact (hL.add hLReflect).div_const 2
  have hbReflect : AnalyticAt ℝ (fun p ↦ b (reflect p)) 0 := by
    have hbAt : AnalyticAt ℝ b (reflect 0) := by
      rw [hreflect0]
      exact hb
    exact hbAt.comp hreflectAnalytic
  have hbsym : AnalyticAt ℝ bsym 0 :=
    (hb.add hbReflect).div_const
  have hjetReflect := hreflectT.eventually hjet
  have hjetSym : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointLowerRawOuterQuotient qOuter p =
        sixNodeSignedEndpointLowerRawPrimaryNormal
            lam base gamma beta pivot p * Lsym p +
          sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * bsym p := by
    filter_upwards [hjet, hjetReflect, hqEven, hzEven, hsEven] with
        p hp hpReflect hqE hzE hsE
    calc
      sixNodeSignedEndpointLowerRawOuterQuotient qOuter p =
          (sixNodeSignedEndpointLowerRawOuterQuotient qOuter p +
            sixNodeSignedEndpointLowerRawOuterQuotient qOuter
              (reflect p)) / 2 := by
            rw [hqE]
            ring
      _ = ((sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p * L p +
            sixNodeSignedEndpointLowerRawOppositeNormal
                lam base gamma beta pivot p ^ 2 * b p) +
          (sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot (reflect p) * L (reflect p) +
            sixNodeSignedEndpointLowerRawOppositeNormal
                lam base gamma beta pivot (reflect p) ^ 2 *
                  b (reflect p))) / 2 := by
            rw [hp, hpReflect]
      _ = sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p * Lsym p +
            sixNodeSignedEndpointLowerRawOppositeNormal
                lam base gamma beta pivot p ^ 2 * bsym p := by
            rw [show sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot (reflect p) =
                sixNodeSignedEndpointLowerRawPrimaryNormal
                  lam base gamma beta pivot p by exact hzE,
              show sixNodeSignedEndpointLowerRawOppositeNormal
                lam base gamma beta pivot (reflect p) =
                sixNodeSignedEndpointLowerRawOppositeNormal
                  lam base gamma beta pivot p by exact hsE]
            dsimp [Lsym, bsym]
            ring
  rcases hface with ⟨a, c, ha, hc, hmem⟩
  let asym := fun p ↦ (a p - a (reflect p)) / 2
  let csym := fun p ↦ (c p + c (reflect p)) / 2
  have haReflect : AnalyticAt ℝ (fun p ↦ a (reflect p)) 0 := by
    have haAt : AnalyticAt ℝ a (reflect 0) := by
      rw [hreflect0]
      exact ha
    exact haAt.comp hreflectAnalytic
  have hcReflect : AnalyticAt ℝ (fun p ↦ c (reflect p)) 0 := by
    have hcAt : AnalyticAt ℝ c (reflect 0) := by
      rw [hreflect0]
      exact hc
    exact hcAt.comp hreflectAnalytic
  have hasym : AnalyticAt ℝ asym 0 :=
    (ha.sub haReflect).div_const
  have hcsym : AnalyticAt ℝ csym 0 :=
    (hc.add hcReflect).div_const
  have hmemReflect := hreflectT.eventually hmem
  have hfaceSym : AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointLowerRawOppositeNormal
          lam base gamma beta pivot ^ 2 * bsym)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2)
      (sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot) 0 := by
    refine ⟨asym, csym, hasym, hcsym, ?_⟩
    filter_upwards [hmem, hmemReflect, hzEven, hsEven] with
        p hp hpReflect hzE hsE
    change sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot p ^ 2 * b p =
      p.2 * a p + sixNodeSignedEndpointLowerRawPrimaryNormal
        lam base gamma beta pivot p * c p at hp
    change sixNodeSignedEndpointLowerRawOppositeNormal
        lam base gamma beta pivot (reflect p) ^ 2 * b (reflect p) =
      (reflect p).2 * a (reflect p) +
        sixNodeSignedEndpointLowerRawPrimaryNormal
          lam base gamma beta pivot (reflect p) * c (reflect p) at hpReflect
    calc
      sixNodeSignedEndpointLowerRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * bsym p =
          (sixNodeSignedEndpointLowerRawOppositeNormal
                lam base gamma beta pivot p ^ 2 * b p +
            sixNodeSignedEndpointLowerRawOppositeNormal
                lam base gamma beta pivot (reflect p) ^ 2 *
                  b (reflect p)) / 2 := by
            rw [show sixNodeSignedEndpointLowerRawOppositeNormal
                lam base gamma beta pivot (reflect p) =
                sixNodeSignedEndpointLowerRawOppositeNormal
                  lam base gamma beta pivot p by exact hsE]
            dsimp [bsym]
            ring
      _ = ((p.2 * a p +
              sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot p * c p) +
            ((reflect p).2 * a (reflect p) +
              sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot (reflect p) *
                  c (reflect p))) / 2 := by
            rw [hp, hpReflect]
      _ = p.2 * asym p +
            sixNodeSignedEndpointLowerRawPrimaryNormal
              lam base gamma beta pivot p * csym p := by
            rw [show sixNodeSignedEndpointLowerRawPrimaryNormal
                lam base gamma beta pivot (reflect p) =
                sixNodeSignedEndpointLowerRawPrimaryNormal
                  lam base gamma beta pivot p by exact hzE]
            dsimp [asym, csym, reflect]
            ring
  have hbsymEven :
      (fun p ↦ bsym (p.1, -p.2)) =ᶠ[nhds 0] bsym := by
    filter_upwards [] with p
    dsimp [bsym, reflect]
    ring
  obtain ⟨A, B, hA, hB, hpromote⟩ :=
    exists_continuousAt_primary_promotion_of_smooth_face_colon
      hLsym hs hu hbsym hjetSym hcolonCancel hfaceSym hbsymEven hzEven
        hrecovery
  have hpackT : Tendsto
      (sixNodeSignedEndpointLowerRawOuterPack
        (gamma := gamma) (beta := beta))
      (nhds 0) (nhds 0) := by
    have hc : ContinuousAt
        (sixNodeSignedEndpointLowerRawOuterPack
          (gamma := gamma) (beta := beta)) 0 := by
      change ContinuousAt (fun p :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
          ((p.1.1, p.2), p.1.2)) 0
      fun_prop
    exact hc.tendsto
  have houter' := hpackT.eventually houter
  refine ⟨A, B, hA, hB, ?_⟩
  filter_upwards [hpromote, houter'] with p hpPromote hpOuter
  change sixNodeSignedEndpointLowerRootIncrement
      lam base gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack p) = _
  change sixNodeSignedEndpointLowerRootIncrement
      lam base gamma beta pivot
        (sixNodeSignedEndpointLowerRawColonPack p) =
    p.1.2 ^ 2 *
      sixNodeSignedEndpointLowerRawOuterQuotient qOuter p at hpOuter
  rw [hpOuter, hpPromote]

/-! ## Reflected upper collision ordering -/

/-- Put the primary upper amplitude in the passive block and the opposite
lower amplitude last. -/
def sixNodeSignedEndpointUpperRawColonPack
    {gamma beta : Fin 6}
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :
    SixNodeSignedEndpointWeightChartSpace gamma beta :=
  (p.1.1, (p.2, p.1.2))

/-- Reorder the same point to the existing upper outer-division order. -/
def sixNodeSignedEndpointUpperRawOuterPack
    {gamma beta : Fin 6}
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :
    SixNodeSignedEndpointUpperPassive gamma beta × ℝ :=
  ((p.1.1, p.2), p.1.2)

/-- The actual upper intrinsic normal in reflected collision order. -/
def sixNodeSignedEndpointUpperRawPrimaryNormal
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) : ℝ :=
  sixNodeSignedEndpointCurrentUpperMovingNormal
    lam base gamma beta pivot (sixNodeSignedEndpointUpperRawColonPack p)

/-- The actual lower opposite normal in reflected collision order. -/
def sixNodeSignedEndpointUpperRawOppositeNormal
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) : ℝ :=
  sixNodeSignedEndpointCurrentLowerMovingNormal
    lam base gamma beta pivot (sixNodeSignedEndpointUpperRawColonPack p)

/-- Actual upper outer quotient in collision order. -/
def sixNodeSignedEndpointUpperRawOuterQuotient
    {gamma beta : Fin 6}
    (q : SixNodeSignedEndpointUpperPassive gamma beta × ℝ → ℝ)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) : ℝ :=
  q (sixNodeSignedEndpointUpperRawOuterPack p)

/-- The raw upper primary normal is even in the lower amplitude. -/
theorem sixNodeSignedEndpointUpperRawPrimaryNormal_neg_opposite
    (lam base : Fin 6 → ℝ) (gamma beta pivot : Fin 6)
    (p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ) :
    sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot (p.1, -p.2) =
      sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot p := by
  exact (sixNodeSignedEndpointCurrentMovingNormals_neg_lower
    lam base gamma beta pivot p.1.1 p.2 p.1.2).2

/-- The lower opposite normal is smooth in reflected collision order. -/
theorem contDiffAt_sixNodeSignedEndpointUpperRawOppositeNormal
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0) :
    ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot) 0 := by
  have houter := contDiffAt_sixNodeSignedEndpointCurrentLowerMovingNormal
    (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
      hbaseGamma hbaseBeta
  have hpack : ContDiff ℝ ⊤
      (sixNodeSignedEndpointUpperRawColonPack
        (gamma := gamma) (beta := beta)) := by
    change ContDiff ℝ ⊤ (fun p :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        (p.1.1, (p.2, p.1.2)))
    fun_prop
  have hpack0 : sixNodeSignedEndpointUpperRawColonPack
      (gamma := gamma) (beta := beta) 0 =
      sixNodeSignedEndpointWeightChartOrigin gamma beta := by
    rfl
  have houter' : ContDiffAt ℝ ⊤
      (sixNodeSignedEndpointCurrentLowerMovingNormal
        lam base gamma beta pivot)
      (sixNodeSignedEndpointUpperRawColonPack
        (gamma := gamma) (beta := beta) 0) := by
    rw [hpack0]
    exact houter
  exact houter'.comp 0 hpack.contDiffAt

/-- Every regular upper outer quotient inherits lower-amplitude reflection
symmetry, including on the upper-amplitude face. -/
theorem eventually_sixNodeSignedEndpointUpperOuterQuotient_neg_opposite
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {q : SixNodeSignedEndpointUpperPassive gamma beta × ℝ → ℝ}
    (hq : ContDiffAt ℝ 4 q 0)
    (houter : ∀ᶠ p in nhds
        (0 : SixNodeSignedEndpointUpperPassive gamma beta × ℝ),
      sixNodeSignedEndpointUpperRootIncrementParameterized
          lam base gamma beta pivot p = p.2 ^ 2 * q p) :
    (fun p : SixNodeSignedEndpointUpperPassive gamma beta × ℝ ↦
        q ((p.1.1, -p.1.2), p.2)) =ᶠ[nhds 0] q := by
  let reflect : SixNodeSignedEndpointUpperPassive gamma beta × ℝ →
      SixNodeSignedEndpointUpperPassive gamma beta × ℝ :=
    fun p ↦ ((p.1.1, -p.1.2), p.2)
  let g : SixNodeSignedEndpointUpperPassive gamma beta × ℝ → ℝ :=
    fun p ↦ q (reflect p) - q p
  have hreflect : ContDiff ℝ 4 reflect := by
    dsimp [reflect]
    fun_prop
  have hreflect0 : reflect 0 = 0 := by
    simp [reflect]
  have hqReflect : ContDiffAt ℝ 4 (fun p ↦ q (reflect p)) 0 := by
    have houterAt : ContDiffAt ℝ 4 q (reflect 0) := by
      rw [hreflect0]
      exact hq
    exact houterAt.comp 0 hreflect.contDiffAt
  have hg : ContDiffAt ℝ 4 g 0 := hqReflect.sub hq
  have hreflectT : Tendsto reflect (nhds 0) (nhds 0) := by
    have hc : ContinuousAt reflect
        (0 : SixNodeSignedEndpointUpperPassive gamma beta × ℝ) :=
      hreflect.continuous.continuousAt
    simpa only [hreflect0] using hc.tendsto
  have houterReflect := hreflectT.eventually houter
  have hzero : ∀ᶠ p in nhds
      (0 : SixNodeSignedEndpointUpperPassive gamma beta × ℝ),
      p.2 ^ 2 * g p = 0 := by
    filter_upwards [houter, houterReflect] with p hp hpReflect
    have hsym := sixNodeSignedEndpointUpperRootIncrement_neg_lower
      lam base gamma beta pivot p.1.1 p.1.2 p.2
    change sixNodeSignedEndpointUpperRootIncrementParameterized
        lam base gamma beta pivot (reflect p) =
      sixNodeSignedEndpointUpperRootIncrementParameterized
        lam base gamma beta pivot p at hsym
    calc
      p.2 ^ 2 * g p =
          p.2 ^ 2 * q (reflect p) - p.2 ^ 2 * q p := by
            dsimp [g]
            ring
      _ = sixNodeSignedEndpointUpperRootIncrementParameterized
            lam base gamma beta pivot (reflect p) -
          sixNodeSignedEndpointUpperRootIncrementParameterized
            lam base gamma beta pivot p := by
              rw [hpReflect, hp]
      _ = 0 := sub_eq_zero.mpr hsym
  have hcancel :=
    eventually_eq_zero_of_contDiffAt_of_sq_mul_eq_zero hg hzero
  filter_upwards [hcancel] with p hp
  exact sub_eq_zero.mp hp

/-- Collision-ordered form of upper quotient reflection symmetry. -/
theorem eventually_sixNodeSignedEndpointUpperRawOuterQuotient_neg_opposite
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    {q : SixNodeSignedEndpointUpperPassive gamma beta × ℝ → ℝ}
    (hq : ContDiffAt ℝ 4 q 0)
    (houter : ∀ᶠ p in nhds
        (0 : SixNodeSignedEndpointUpperPassive gamma beta × ℝ),
      sixNodeSignedEndpointUpperRootIncrementParameterized
          lam base gamma beta pivot p = p.2 ^ 2 * q p) :
    (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
        sixNodeSignedEndpointUpperRawOuterQuotient q (p.1, -p.2))
      =ᶠ[nhds 0]
    sixNodeSignedEndpointUpperRawOuterQuotient q := by
  have heven :=
    eventually_sixNodeSignedEndpointUpperOuterQuotient_neg_opposite
      hq houter
  let pack : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ →
      SixNodeSignedEndpointUpperPassive gamma beta × ℝ :=
    sixNodeSignedEndpointUpperRawOuterPack
  have hpack : Tendsto pack (nhds 0) (nhds 0) := by
    have hc : ContinuousAt pack 0 := by
      change ContinuousAt (fun p :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
          ((p.1.1, p.2), p.1.2)) 0
      fun_prop
    exact hc.tendsto
  have hpull := hpack.eventually heven
  filter_upwards [hpull] with p hp
  simpa [pack, sixNodeSignedEndpointUpperRawOuterQuotient,
    sixNodeSignedEndpointUpperRawOuterPack] using hp

/-- Reflected instantiation of the collision colon promotion on the upper outer quotient. -/
theorem exists_sixNodeSignedEndpointUpperRootIncrement_raw_colon_normalForm
    {lam base : Fin 6 → ℝ} {gamma beta pivot : Fin 6}
    (hlam : Function.Injective lam)
    (hdet : (finiteMomentGram 3 lam base).det ≠ 0)
    (henergy : threeStepWeightEnergy lam base ≠ 0)
    (hdetNext :
      (finiteMomentGram 3 lam (threeStepWeightMap lam base)).det ≠ 0)
    (henergyNext :
      threeStepWeightEnergy lam (threeStepWeightMap lam base) ≠ 0)
    (hgb : gamma ≠ beta)
    (hbaseGamma : base gamma = 0) (hbaseBeta : base beta = 0)
    {qOuter : SixNodeSignedEndpointUpperPassive gamma beta × ℝ → ℝ}
    (hqOuter : ContDiffAt ℝ 4 qOuter 0)
    (houter : ∀ᶠ p in nhds
        (0 : SixNodeSignedEndpointUpperPassive gamma beta × ℝ),
      sixNodeSignedEndpointUpperRootIncrementParameterized
          lam base gamma beta pivot p = p.2 ^ 2 * qOuter p)
    {L b d u :
      (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ}
    (hL : ContinuousAt L 0)
    (hu : ContinuousAt u 0)
    (hb : AnalyticAt ℝ b 0)
    (hjet : ∀ᶠ p in nhds 0,
      sixNodeSignedEndpointUpperRawOuterQuotient qOuter p =
        sixNodeSignedEndpointUpperRawPrimaryNormal
            lam base gamma beta pivot p * L p +
          sixNodeSignedEndpointUpperRawOppositeNormal
              lam base gamma beta pivot p ^ 2 * b p)
    (hcolonCancel : AnalyticPairColonCancellationAt
      (sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hface : AnalyticPairIdealMembershipAt
      (sixNodeSignedEndpointUpperRawOppositeNormal
          lam base gamma beta pivot ^ 2 * b)
      (fun p : (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ
        ↦ p.2)
      (sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot) 0)
    (hrecovery : ∀ᶠ p in nhds 0, p.2 ^ 2 = u p * d p) :
    ∃ A B :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ → ℝ,
      ContinuousAt A 0 ∧ ContinuousAt B 0 ∧
      ∀ᶠ p in nhds 0,
        sixNodeSignedEndpointUpperRootIncrement
            lam base gamma beta pivot
              (sixNodeSignedEndpointUpperRawColonPack p) =
          p.1.2 ^ 2 *
            (sixNodeSignedEndpointUpperRawPrimaryNormal
                lam base gamma beta pivot p * A p +
              d p *
                sixNodeSignedEndpointUpperRawOppositeNormal
                    lam base gamma beta pivot p ^ 2 * B p) := by
  have hs :=
    (contDiffAt_sixNodeSignedEndpointUpperRawOppositeNormal
      (pivot := pivot) hlam hdet henergy hdetNext henergyNext hgb
        hbaseGamma hbaseBeta).continuousAt
  have hqEven :=
    eventually_sixNodeSignedEndpointUpperRawOuterQuotient_neg_opposite
      hqOuter houter
  have hzEven :
      (fun p ↦ sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot (p.1, -p.2)) =ᶠ[nhds 0]
      sixNodeSignedEndpointUpperRawPrimaryNormal
        lam base gamma beta pivot := by
    filter_upwards [] with p
    exact sixNodeSignedEndpointUpperRawPrimaryNormal_neg_opposite
      lam base gamma beta pivot p
  have hsEven :
      (fun p ↦ sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot (p.1, -p.2)) =ᶠ[nhds 0]
      sixNodeSignedEndpointUpperRawOppositeNormal
        lam base gamma beta pivot := by
    filter_upwards [] with p
    exact (sixNodeSignedEndpointCurrentMovingNormals_neg_lower
      lam base gamma beta pivot p.1.1 p.2 p.1.2).1
  obtain ⟨A, B, hA, hB, hpromote⟩ :=
    exists_continuousAt_primary_promotion_of_smooth_face_colon_of_even_jet
      hL hs hu hb hjet hcolonCancel hface hqEven hzEven hsEven hrecovery
  have hpackT : Tendsto
      (sixNodeSignedEndpointUpperRawOuterPack
        (gamma := gamma) (beta := beta))
      (nhds 0) (nhds 0) := by
    have hc : ContinuousAt
        (sixNodeSignedEndpointUpperRawOuterPack
          (gamma := gamma) (beta := beta)) 0 := by
      change ContinuousAt (fun p :
        (sixNodeSignedEndpointRetainedTangent gamma beta × ℝ) × ℝ ↦
          ((p.1.1, p.2), p.1.2)) 0
      fun_prop
    exact hc.tendsto
  have houter' := hpackT.eventually houter
  refine ⟨A, B, hA, hB, ?_⟩
  filter_upwards [hpromote, houter'] with p hpPromote hpOuter
  change sixNodeSignedEndpointUpperRootIncrement
      lam base gamma beta pivot
        (sixNodeSignedEndpointUpperRawColonPack p) =
    p.1.2 ^ 2 *
      sixNodeSignedEndpointUpperRawOuterQuotient qOuter p at hpOuter
  rw [hpOuter, hpPromote]

end

end ProofProject
