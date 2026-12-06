module

public import ProofProject.FiveNodeCompletionIndividualCocycleUniform
public import ProofProject.CompactLipschitz
public import ProofProject.QuadraticRemainder

@[expose] public section


/-!
# A coefficient signed chart for the five-node multiplier sum

The multiplier part of multiplier expansion does not need labelled cubic roots.
Two monic cubics are represented by their three lower coefficients and the
normalising scale is represented by one nonzero scalar. In these
coordinates the logarithmic multiplier sum is smooth across retained-weight
endpoints and across collisions of roots of either cubic: its only
denominators are the scale and the finitely many cubic evaluations which
occur in the exact multiplier identity.
-/

namespace ProofProject

noncomputable section

open Set
open scoped BigOperators Topology

/-- Lower-coefficient coordinates for two monic cubics and their common
normalising scale. -/
abbrev FiveNodeMultiplierCoefficientPoint :=
  ((Fin 3 → ℝ) × (Fin 3 → ℝ)) × ℝ

/-- Evaluation of the lower-degree variation of a monic cubic. -/
def monicCubicLowerVariationEval (a : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  (a 2 * t ^ 2 + a 1 * t) + a 0

/-- Evaluation of the monic cubic represented by three lower coefficients. -/
def monicCubicCoefficientEval (a : Fin 3 → ℝ) (t : ℝ) : ℝ :=
  ((t ^ 3 + a 2 * t ^ 2) + a 1 * t) + a 0

/-- The affine coefficient line, written componentwise to keep the scalar
module structure definitionally stable in derivative calculations. -/
def fiveNodeMultiplierCoefficientLine
    (p dp : FiveNodeMultiplierCoefficientPoint) (s : ℝ) :
    FiveNodeMultiplierCoefficientPoint :=
  (((fun j ↦ p.1.1 j + s * dp.1.1 j),
      (fun j ↦ p.1.2 j + s * dp.1.2 j)),
    p.2 + s * dp.2)

/-- Exact signed multiplier in coefficient coordinates. -/
def fiveNodeCoefficientMultiplier
    (t : ℝ) (p : FiveNodeMultiplierCoefficientPoint) : ℝ :=
  monicCubicCoefficientEval p.1.1 t *
      monicCubicCoefficientEval p.1.2 t / p.2

/-- A finite weighted logarithmic multiplier sum. `Real.log` on the reals
already equals the logarithm of the absolute value, so this is exactly the
signed expression. -/
def fiveNodeCoefficientMultiplierLogSum
    {κ : Type*} [Fintype κ]
    (node weight : κ → ℝ) (p : FiveNodeMultiplierCoefficientPoint) : ℝ :=
  2 * ∑ i, weight i * Real.log (fiveNodeCoefficientMultiplier (node i) p)

/-- Regularity asks for precisely the nonzero quantities which occur in the
coefficient multiplier.  In particular it places no condition on roots of
the two cubics away from the finitely many nodes. -/
def FiveNodeCoefficientMultiplierRegular
    {κ : Type*} [Fintype κ]
    (node : κ → ℝ) (p : FiveNodeMultiplierCoefficientPoint) : Prop :=
  p.2 ≠ 0 ∧
    (∀ i, monicCubicCoefficientEval p.1.1 (node i) ≠ 0) ∧
    ∀ i, monicCubicCoefficientEval p.1.2 (node i) ≠ 0

theorem contDiff_monicCubicCoefficientEval (t : ℝ) :
    ContDiff ℝ ⊤ (fun a : Fin 3 → ℝ ↦ monicCubicCoefficientEval a t) := by
  unfold monicCubicCoefficientEval
  fun_prop

theorem contDiff_fiveNodeCoefficientMultiplier_at
    {κ : Type*} [Fintype κ]
    (node : κ → ℝ) {p : FiveNodeMultiplierCoefficientPoint}
    (hregular : FiveNodeCoefficientMultiplierRegular node p) (i : κ) :
    ContDiffAt ℝ ⊤ (fiveNodeCoefficientMultiplier (node i)) p := by
  unfold fiveNodeCoefficientMultiplier
  exact (((contDiff_monicCubicCoefficientEval (node i)).contDiffAt.comp p
      (contDiff_fst.comp contDiff_fst).contDiffAt).mul
    ((contDiff_monicCubicCoefficientEval (node i)).contDiffAt.comp p
      (contDiff_snd.comp contDiff_fst).contDiffAt)).div
      contDiff_snd.contDiffAt hregular.1

/-- The full finite multiplier sum is `C^∞` on its exact regular locus.
This is the signed-chart smoothness statement used at endpoints and factor
collisions. -/
theorem contDiffAt_fiveNodeCoefficientMultiplierLogSum
    {κ : Type*} [Fintype κ]
    (node weight : κ → ℝ) {p : FiveNodeMultiplierCoefficientPoint}
    (hregular : FiveNodeCoefficientMultiplierRegular node p) :
    ContDiffAt ℝ ⊤
      (fiveNodeCoefficientMultiplierLogSum node weight) p := by
  unfold fiveNodeCoefficientMultiplierLogSum
  apply contDiffAt_const.mul
  apply ContDiffAt.sum
  intro i _
  apply contDiffAt_const.mul
  exact (contDiff_fiveNodeCoefficientMultiplier_at node hregular i).log
    (div_ne_zero
      (mul_ne_zero (hregular.2.1 i) (hregular.2.2 i)) hregular.1)

/-- Exact first jet of the finite signed multiplier logarithm.  It is stated
as an equality for the ordinary one-variable derivative; this avoids any
dependence on the particular (definitionally non-unique) normed-space
instance on `ℝ`.  No roots of either cubic are chosen or separated. -/
theorem deriv_fiveNodeCoefficientMultiplierLogSum_line
    {κ : Type*} [Fintype κ]
    (node weight : κ → ℝ)
    (p dp : FiveNodeMultiplierCoefficientPoint)
    (hregular : FiveNodeCoefficientMultiplierRegular node p) :
    deriv
      (fun s : ℝ ↦
        fiveNodeCoefficientMultiplierLogSum node weight
          (fiveNodeMultiplierCoefficientLine p dp s)) 0 =
      2 * ∑ i, weight i *
        (monicCubicLowerVariationEval dp.1.1 (node i) /
            monicCubicCoefficientEval p.1.1 (node i) +
          monicCubicLowerVariationEval dp.1.2 (node i) /
          monicCubicCoefficientEval p.1.2 (node i) -
          dp.2 / p.2) := by
  letI : NormedSpace ℝ ℝ := NormedField.toNormedSpace
  let Pline (i : κ) (s : ℝ) :=
    monicCubicCoefficientEval
      (fun j ↦ p.1.1 j + s * dp.1.1 j) (node i)
  let Qline (i : κ) (s : ℝ) :=
    monicCubicCoefficientEval
      (fun j ↦ p.1.2 j + s * dp.1.2 j) (node i)
  let Cline (s : ℝ) := p.2 + s * dp.2
  have hP (i : κ) : HasDerivAt (Pline i)
      (monicCubicLowerVariationEval dp.1.1 (node i)) 0 := by
    dsimp only [Pline, monicCubicCoefficientEval,
      monicCubicLowerVariationEval]
    convert (((hasDerivAt_const (x := (0 : ℝ)) ((node i) ^ 3)).add
      (((hasDerivAt_const (x := (0 : ℝ)) (p.1.1 2)).add
        ((hasDerivAt_id' (0 : ℝ)).mul_const (dp.1.1 2))).mul_const
          ((node i) ^ 2))).add
      (((hasDerivAt_const (x := (0 : ℝ)) (p.1.1 1)).add
        ((hasDerivAt_id' (0 : ℝ)).mul_const (dp.1.1 1))).mul_const
          (node i))).add
      ((hasDerivAt_const (x := (0 : ℝ)) (p.1.1 0)).add
        ((hasDerivAt_id' (0 : ℝ)).mul_const (dp.1.1 0))) using 1 <;>
      first | rfl | (funext s; ring) | ring | subsingleton
  have hQ (i : κ) : HasDerivAt (Qline i)
      (monicCubicLowerVariationEval dp.1.2 (node i)) 0 := by
    dsimp only [Qline, monicCubicCoefficientEval,
      monicCubicLowerVariationEval]
    convert (((hasDerivAt_const (x := (0 : ℝ)) ((node i) ^ 3)).add
      (((hasDerivAt_const (x := (0 : ℝ)) (p.1.2 2)).add
        ((hasDerivAt_id' (0 : ℝ)).mul_const (dp.1.2 2))).mul_const
          ((node i) ^ 2))).add
      (((hasDerivAt_const (x := (0 : ℝ)) (p.1.2 1)).add
        ((hasDerivAt_id' (0 : ℝ)).mul_const (dp.1.2 1))).mul_const
          (node i))).add
      ((hasDerivAt_const (x := (0 : ℝ)) (p.1.2 0)).add
        ((hasDerivAt_id' (0 : ℝ)).mul_const (dp.1.2 0))) using 1 <;>
      first | rfl | (funext s; ring) | ring | subsingleton
  have hC : HasDerivAt Cline dp.2 0 := by
    dsimp only [Cline]
    convert (hasDerivAt_const (x := (0 : ℝ)) p.2).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const dp.2) using 1 <;>
      first | rfl | (funext s; ring) | ring | subsingleton
  have hM (i : κ) := (hP i).mul (hQ i) |>.div hC (by
    dsimp only [Cline]
    simpa using hregular.1)
  have hMzero (i : κ) : Pline i 0 * Qline i 0 / Cline 0 ≠ 0 := by
    dsimp only [Pline, Qline, Cline]
    simpa using div_ne_zero
      (mul_ne_zero (hregular.2.1 i) (hregular.2.2 i)) hregular.1
  have hterm (i : κ) := (hM i).log (hMzero i) |>.const_mul (weight i)
  have htermDeriv (i : κ) :
      weight i *
          ((((monicCubicLowerVariationEval dp.1.1 (node i) * Qline i 0 +
                  Pline i 0 * monicCubicLowerVariationEval dp.1.2 (node i)) *
                Cline 0 - (Pline i 0 * Qline i 0) * dp.2) /
              Cline 0 ^ 2) /
            (Pline i 0 * Qline i 0 / Cline 0)) =
        weight i *
          (monicCubicLowerVariationEval dp.1.1 (node i) /
              monicCubicCoefficientEval p.1.1 (node i) +
            monicCubicLowerVariationEval dp.1.2 (node i) /
              monicCubicCoefficientEval p.1.2 (node i) -
            dp.2 / p.2) := by
    dsimp only [Pline, Qline, Cline]
    field_simp [hregular.1, hregular.2.1 i, hregular.2.2 i]
    ring
  have hterm' (i : κ) : HasDerivAt
      (fun s ↦ weight i * Real.log (Pline i s * Qline i s / Cline s))
      (weight i *
        (monicCubicLowerVariationEval dp.1.1 (node i) /
            monicCubicCoefficientEval p.1.1 (node i) +
          monicCubicLowerVariationEval dp.1.2 (node i) /
            monicCubicCoefficientEval p.1.2 (node i) -
          dp.2 / p.2)) 0 := by
    rw [← htermDeriv i]
    exact hterm i
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset κ))
    (fun i _ ↦ hterm' i)
  have htotal := hsum.const_mul 2
  have hfun :
      (fun s : ℝ ↦
        fiveNodeCoefficientMultiplierLogSum node weight
          (fiveNodeMultiplierCoefficientLine p dp s)) =
      (fun s : ℝ ↦ 2 * ∑ i,
        weight i * Real.log (Pline i s * Qline i s / Cline s)) := by
    funext s
    rfl
  rw [hfun]
  simpa only [Finset.sum_apply] using htotal.deriv

/-- Pointwise quadratic remainder in the collision-safe coefficient chart. -/
theorem exists_fiveNodeCoefficientMultiplierLogSum_quadratic_remainder
    {κ : Type*} [Fintype κ]
    (node weight : κ → ℝ) {p : FiveNodeMultiplierCoefficientPoint}
    (hregular : FiveNodeCoefficientMultiplierRegular node p) :
    ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ q,
      ‖q - p‖ < r →
        ‖fiveNodeCoefficientMultiplierLogSum node weight q -
            fiveNodeCoefficientMultiplierLogSum node weight p -
          fderiv ℝ (fiveNodeCoefficientMultiplierLogSum node weight) p
            (q - p)‖ ≤ C * ‖q - p‖ ^ 2 := by
  exact ProofProject.ContDiffAt.exists_quadratic_remainder_bound
    ((contDiffAt_fiveNodeCoefficientMultiplierLogSum
      node weight hregular).of_le (by norm_num))

/-- One quadratic Taylor constant works on a whole compact signed-chart
tube. This is the precise finite-cover assertion needed in the multiplier expansion.
The closed thickening is compact because the coefficient space is finite
dimensional. -/
theorem IsCompact.exists_uniform_fiveNodeCoefficientMultiplierLogSum_remainder
    {κ : Type*} [Fintype κ]
    (node weight : κ → ℝ)
    {K : Set FiveNodeMultiplierCoefficientPoint} (hK : IsCompact K)
    {delta : ℝ} (hdelta : 0 ≤ delta)
    (hregular : ∀ p ∈ Metric.cthickening delta K,
      FiveNodeCoefficientMultiplierRegular node p) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ p ∈ K, ∀ q : FiveNodeMultiplierCoefficientPoint,
        dist q p ≤ delta →
          ‖fiveNodeCoefficientMultiplierLogSum node weight q -
              fiveNodeCoefficientMultiplierLogSum node weight p -
            fderiv ℝ (fiveNodeCoefficientMultiplierLogSum node weight) p
              (q - p)‖ ≤ C * ‖q - p‖ ^ 2 := by
  let T : Set FiveNodeMultiplierCoefficientPoint :=
    Metric.cthickening delta K
  have hTcompact : IsCompact T := hK.cthickening
  have hfT (p : FiveNodeMultiplierCoefficientPoint) (hp : p ∈ T) :
      ContDiffAt ℝ 2
        (fiveNodeCoefficientMultiplierLogSum node weight) p :=
    (contDiffAt_fiveNodeCoefficientMultiplierLogSum
      node weight (hregular p hp)).of_le (by norm_num)
  have hdfT (p : FiveNodeMultiplierCoefficientPoint) (hp : p ∈ T) :
      ContDiffAt ℝ 1
        (fderiv ℝ (fiveNodeCoefficientMultiplierLogSum node weight)) p :=
    (hfT p hp).fderiv_right (m := 1) (by norm_num)
  obtain ⟨C, hC, hLip⟩ :=
    compact_exists_real_lipschitz_bound_of_contDiffAt hTcompact hdfT
  refine ⟨C, hC, fun p hp q hqp ↦ ?_⟩
  have hpT : p ∈ T := Metric.self_subset_cthickening K hp
  have hsegmentT : ∀ z ∈ segment ℝ p q, z ∈ T := by
    intro z hz
    apply Metric.mem_cthickening_of_dist_le z p delta K
    · exact hp
    · have hzNorm : ‖z - p‖ ≤ ‖q - p‖ :=
        norm_sub_le_of_mem_segment hz
      calc
        dist z p = ‖z - p‖ := dist_eq_norm z p
        _ ≤ ‖q - p‖ := hzNorm
        _ = dist q p := (dist_eq_norm q p).symm
        _ ≤ delta := hqp
  have hdiff (z : FiveNodeMultiplierCoefficientPoint)
      (hz : z ∈ segment ℝ p q) :
      DifferentiableAt ℝ
        (fiveNodeCoefficientMultiplierLogSum node weight) z :=
    (hfT z (hsegmentT z hz)).differentiableAt (by norm_num)
  have hbound (z : FiveNodeMultiplierCoefficientPoint)
      (hz : z ∈ segment ℝ p q) :
      ‖fderiv ℝ (fiveNodeCoefficientMultiplierLogSum node weight) z -
          fderiv ℝ (fiveNodeCoefficientMultiplierLogSum node weight) p‖ ≤
        C * ‖q - p‖ := by
    have hzp := hLip z (hsegmentT z hz) p hpT
    have hzpNorm : ‖z - p‖ ≤ ‖q - p‖ :=
      norm_sub_le_of_mem_segment hz
    calc
      ‖fderiv ℝ (fiveNodeCoefficientMultiplierLogSum node weight) z -
          fderiv ℝ (fiveNodeCoefficientMultiplierLogSum node weight) p‖ =
        dist
          (fderiv ℝ (fiveNodeCoefficientMultiplierLogSum node weight) z)
          (fderiv ℝ (fiveNodeCoefficientMultiplierLogSum node weight) p) :=
            (dist_eq_norm _ _).symm
      _ ≤ C * dist z p := hzp
      _ = C * ‖z - p‖ := by rw [dist_eq_norm]
      _ ≤ C * ‖q - p‖ := mul_le_mul_of_nonneg_left hzpNorm hC
  have hmvt := (convex_segment p q).norm_image_sub_le_of_norm_fderiv_le'
    (s := segment ℝ p q)
    (f := fiveNodeCoefficientMultiplierLogSum node weight)
    (x := p) (y := q) (C := C * ‖q - p‖)
    (φ := fderiv ℝ (fiveNodeCoefficientMultiplierLogSum node weight) p)
    hdiff hbound (left_mem_segment ℝ p q) (right_mem_segment ℝ p q)
  simpa only [pow_two, mul_assoc] using hmvt

end

end ProofProject
