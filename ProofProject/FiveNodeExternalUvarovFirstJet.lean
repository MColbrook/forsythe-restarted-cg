module

public import ProofProject.ThreeStepSmoothness
public import ProofProject.ThreeStepLimitFactors

@[expose] public section


/-!
# The first Uvarov equation for a neutral external insertion

This file begins the orbit first-jet calculation of the kernel variation. It is
stated for an arbitrary finite spectral index type, since the base weight may
vanish away from the five positive retained nodes. Nonsingularity of the
degree-three moment Gram matrix is the exact regularity assumption.

The main result is kernel variation in characterization form: under the probability
insertion `(1-E) mu + E delta_h`, the derivative `p_h` of the canonical monic
cubic satisfies

`sum_i w_i p_h(lambda_i) f(lambda_i) = -P(h) f(h)`

for every polynomial `f` of degree at most two. This avoids introducing a
separate reproducing-kernel definition; Gram nonsingularity makes the
displayed three moment equations its unique definition.
-/

namespace ProofProject

noncomputable section

open Filter Polynomial
open scoped BigOperators Topology

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Polynomial representation of the canonical cubic for an arbitrary
finite spectral index type. -/
def threeStepWeightPolynomial (lam w : ι → ℝ) : ℝ[X] :=
  threeStepLimitPolynomial (generalMonicCoefficients 3 lam w)

@[simp]
theorem threeStepWeightPolynomial_eval (lam w : ι → ℝ) (t : ℝ) :
    (threeStepWeightPolynomial lam w).eval t =
      threeStepWeightEval lam w t := by
  simp [threeStepWeightPolynomial, threeStepWeightEval,
    threeStepLimitPolynomial_eval, threeStepLimitEval]

theorem threeStepWeightPolynomial_isMonicOfDegree (lam w : ι → ℝ) :
    (threeStepWeightPolynomial lam w).IsMonicOfDegree 3 :=
  threeStepLimitPolynomial_isMonicOfDegree _

/-- Lower-degree polynomial first variation of the canonical monic cubic. -/
def threeStepWeightPolynomialVariation
    (lam w z : ι → ℝ) : ℝ[X] :=
  C ((fderiv ℝ
      (fun v : ι → ℝ ↦ (threeStepWeightPolynomial lam v).coeff 2) w) z) *
      X ^ 2 +
    C ((fderiv ℝ
      (fun v : ι → ℝ ↦ (threeStepWeightPolynomial lam v).coeff 1) w) z) *
      X +
    C ((fderiv ℝ
      (fun v : ι → ℝ ↦ (threeStepWeightPolynomial lam v).coeff 0) w) z)

/-- The probability-preserving direction from a base weight toward a point
mass at the external index `h`. -/
def threeStepExternalInsertionDirection
    (w : ι → ℝ) (h : ι) : ι → ℝ :=
  fun i ↦ if i = h then 1 - w i else -w i

theorem sum_threeStepExternalInsertionDirection_mul
    (w f : ι → ℝ) (h : ι) :
    ∑ i, threeStepExternalInsertionDirection w h i * f i =
      f h - ∑ i, w i * f i := by
  classical
  rw [show (∑ i, threeStepExternalInsertionDirection w h i * f i) =
      (threeStepExternalInsertionDirection w h h * f h) +
        ∑ i ∈ (Finset.univ.erase h),
          threeStepExternalInsertionDirection w h i * f i by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ h)]
    ring]
  simp only [threeStepExternalInsertionDirection, if_pos]
  have hsumErase :
      ∑ i ∈ Finset.univ.erase h, w i * f i =
        (∑ i, w i * f i) - w h * f h := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ h)]
    ring
  have hsumDirection : (∑ i ∈ Finset.univ.erase h,
      (if i = h then 1 - w i else -w i) * f i) =
      -(∑ i ∈ Finset.univ.erase h, w i * f i) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    have hne : i ≠ h := (Finset.mem_erase.mp hi).1
    simp [hne]
  rw [hsumDirection]
  rw [hsumErase]
  ring

/-- A monic cubic is evaluated by its three lower coefficients.  This
specialized version is kept here to make the first-jet module independent of
the six-node coordinate development. -/
theorem threeStepWeightPolynomial_eval_eq_coefficients
    (lam w : ι → ℝ) (t : ℝ) :
    (threeStepWeightPolynomial lam w).eval t =
      t ^ 3 + (threeStepWeightPolynomial lam w).coeff 2 * t ^ 2 +
        (threeStepWeightPolynomial lam w).coeff 1 * t +
          (threeStepWeightPolynomial lam w).coeff 0 := by
  simp [threeStepWeightPolynomial, threeStepLimitPolynomial]

/-- Evaluation of the polynomial first variation along an affine weight
line. -/
theorem hasDerivAt_threeStepWeightPolynomial_eval_affineLine
    {lam w z : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦
        (threeStepWeightPolynomial lam (fun i ↦ w i + s * z i)).eval t)
      ((threeStepWeightPolynomialVariation lam w z).eval t) 0 := by
  let W : ℝ → ι → ℝ := fun s i ↦ w i + s * z i
  have hW : HasDerivAt W z 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)) using 1 <;> simp
  have hcoeff_eq (j : Fin 3) :
      (fun v : ι → ℝ ↦
        (threeStepWeightPolynomial lam v).coeff (j : ℕ)) =
      (fun v : ι → ℝ ↦ generalMonicCoefficients 3 lam v j) := by
    funext v
    fin_cases j <;>
      simp [threeStepWeightPolynomial, threeStepLimitPolynomial]
  have hcoeff (j : Fin 3) : DifferentiableAt ℝ
      (fun v : ι → ℝ ↦ (threeStepWeightPolynomial lam v).coeff (j : ℕ)) w := by
    have hbase := (contDiffAt_apply ℝ (fun _ ↦ ℝ) j _).comp w
      (contDiffAt_generalMonicCoefficients_three lam hdet)
    rw [hcoeff_eq j]
    change DifferentiableAt ℝ
      ((fun f : Fin 3 → ℝ ↦ f j) ∘
        fun v : ι → ℝ ↦ generalMonicCoefficients 3 lam v) w
    exact hbase.differentiableAt (by simp)
  have hc (j : Fin 3) : HasDerivAt
      (fun s ↦ (threeStepWeightPolynomial lam (W s)).coeff (j : ℕ))
      ((fderiv ℝ
        (fun v : ι → ℝ ↦ (threeStepWeightPolynomial lam v).coeff (j : ℕ)) w)
          z) 0 := by
    exact (hcoeff j).hasFDerivAt.comp_hasDerivAt_of_eq 0 hW (by simp [W])
  have hexplicit : HasDerivAt
      (fun s ↦ t ^ 3 +
        (threeStepWeightPolynomial lam (W s)).coeff 2 * t ^ 2 +
        (threeStepWeightPolynomial lam (W s)).coeff 1 * t +
        (threeStepWeightPolynomial lam (W s)).coeff 0)
      (((fderiv ℝ
          (fun v : ι → ℝ ↦ (threeStepWeightPolynomial lam v).coeff 2) w) z) *
          t ^ 2 +
        ((fderiv ℝ
          (fun v : ι → ℝ ↦ (threeStepWeightPolynomial lam v).coeff 1) w) z) *
          t +
        ((fderiv ℝ
          (fun v : ι → ℝ ↦ (threeStepWeightPolynomial lam v).coeff 0) w) z)) 0 := by
    convert (((hasDerivAt_const (x := (0 : ℝ)) (t ^ 3)).add
      ((hc (2 : Fin 3)).mul_const (t ^ 2))).add
        ((hc (1 : Fin 3)).mul_const t)).add (hc (0 : Fin 3)) using 1 <;>
      first | subsingleton | rfl | norm_num
  have heq : (fun s ↦
      (threeStepWeightPolynomial lam (W s)).eval t) =
      (fun s ↦ t ^ 3 +
        (threeStepWeightPolynomial lam (W s)).coeff 2 * t ^ 2 +
        (threeStepWeightPolynomial lam (W s)).coeff 1 * t +
        (threeStepWeightPolynomial lam (W s)).coeff 0) := by
    funext s
    exact threeStepWeightPolynomial_eval_eq_coefficients lam (W s) t
  rw [show (fun s : ℝ ↦
      (threeStepWeightPolynomial lam (fun i ↦ w i + s * z i)).eval t) =
      (fun s ↦ (threeStepWeightPolynomial lam (W s)).eval t) by rfl,
    heq]
  convert hexplicit using 1
  simp [threeStepWeightPolynomialVariation]

/-- Differentiating the three canonical orthogonality equations. -/
theorem threeStepWeightPolynomialVariation_orthogonality
    {lam w z : ι → ℝ}
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) (j : Fin 3) :
    ∑ i, w i * (threeStepWeightPolynomialVariation lam w z).eval (lam i) *
        lam i ^ (j : ℕ) =
      -(∑ i, z i * (threeStepWeightPolynomial lam w).eval (lam i) *
        lam i ^ (j : ℕ)) := by
  let W : ℝ → ι → ℝ := fun s i ↦ w i + s * z i
  let F : ℝ → ℝ := fun s ↦
    ∑ i, W s i * (threeStepWeightPolynomial lam (W s)).eval (lam i) *
      lam i ^ (j : ℕ)
  have hWderiv : HasDerivAt W z 0 := by
    apply hasDerivAt_pi.2
    intro i
    convert (hasDerivAt_const (x := (0 : ℝ)) (w i)).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (z i)) using 1 <;>
        first | subsingleton | simp
  have hdetTendsto : Tendsto
      (fun s ↦ (finiteMomentGram 3 lam (W s)).det) (nhds 0)
      (nhds (finiteMomentGram 3 lam w).det) := by
    have hW : Tendsto W (nhds 0) (nhds w) := by
      simpa [W] using hWderiv.continuousAt.tendsto
    exact (contDiff_finiteMomentGram_det 3 lam).continuous.continuousAt.tendsto.comp
      hW
  have hdetEventually : ∀ᶠ s in nhds (0 : ℝ),
      (finiteMomentGram 3 lam (W s)).det ≠ 0 :=
    hdetTendsto.eventually (eventually_ne_nhds hdet)
  have hFzero : F =ᶠ[nhds 0] fun _ ↦ 0 := by
    filter_upwards [hdetEventually] with s hs
    simpa [F, W, threeStepWeightPolynomial_eval, threeStepWeightEval] using
      generalMonicCoefficients_orthogonal 3 lam (W s) hs j
  have hterm (i : ι) : HasDerivAt
      (fun s ↦ W s i * (threeStepWeightPolynomial lam (W s)).eval (lam i) *
        lam i ^ (j : ℕ))
      ((z i * (threeStepWeightPolynomial lam w).eval (lam i) +
          w i * (threeStepWeightPolynomialVariation lam w z).eval (lam i)) *
        lam i ^ (j : ℕ)) 0 := by
    have hwline : HasDerivAt (fun s ↦ W s i) (z i) 0 := by
      have hi := hasFDerivAt_pi'.1 hWderiv.hasFDerivAt i
      simpa using hi.hasDerivAt
    have hp := hasDerivAt_threeStepWeightPolynomial_eval_affineLine
      (lam := lam) (w := w) (z := z) hdet (lam i)
    have hp' : HasDerivAt
        (fun s ↦ (threeStepWeightPolynomial lam (W s)).eval (lam i))
        ((threeStepWeightPolynomialVariation lam w z).eval (lam i)) 0 := by
      simpa [W] using hp
    convert (hwline.mul hp').mul_const (lam i ^ (j : ℕ)) using 1 <;>
      first | subsingleton | rfl | simp [W]
  have hsum := HasDerivAt.sum (u := (Finset.univ : Finset ι))
    (fun i _ ↦ hterm i)
  have hFderiv : HasDerivAt F
      (∑ i,
        (z i * (threeStepWeightPolynomial lam w).eval (lam i) +
          w i * (threeStepWeightPolynomialVariation lam w z).eval (lam i)) *
        lam i ^ (j : ℕ)) 0 := by
    have hfunEq : F =ᶠ[nhds 0]
        (∑ i, fun s ↦
          W s i * (threeStepWeightPolynomial lam (W s)).eval (lam i) *
            lam i ^ (j : ℕ)) := by
      filter_upwards [] with s
      simp only [F, Finset.sum_apply]
    exact hsum.congr_of_eventuallyEq hfunEq
  have hzeroDeriv : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 :=
    hasDerivAt_const (x := (0 : ℝ)) 0
  have heqDeriv :=
    (hFderiv.congr_of_eventuallyEq hFzero.symm).unique hzeroDeriv
  have hsplit :
      (∑ i,
        (z i * (threeStepWeightPolynomial lam w).eval (lam i) +
          w i * (threeStepWeightPolynomialVariation lam w z).eval (lam i)) *
            lam i ^ (j : ℕ)) =
        (∑ i, z i * (threeStepWeightPolynomial lam w).eval (lam i) *
          lam i ^ (j : ℕ)) +
        ∑ i, w i * (threeStepWeightPolynomialVariation lam w z).eval (lam i) *
          lam i ^ (j : ℕ) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsplit] at heqDeriv
  linarith

/-- The normalized partner kernel satisfies the three reproducing equations. -/
theorem threeStepWeightPolynomialVariation_externalInsertion
    {lam w : ι → ℝ} (h : ι)
    (hdet : (finiteMomentGram 3 lam w).det ≠ 0) :
    ∀ j : Fin 3,
      ∑ i, w i *
          (threeStepWeightPolynomialVariation lam w
            (threeStepExternalInsertionDirection w h)).eval (lam i) *
          lam i ^ (j : ℕ) =
        -(threeStepWeightPolynomial lam w).eval (lam h) *
          lam h ^ (j : ℕ) := by
  intro j
  rw [threeStepWeightPolynomialVariation_orthogonality hdet j]
  have horth := generalMonicCoefficients_orthogonal 3 lam w hdet j
  have hins := sum_threeStepExternalInsertionDirection_mul w
    (fun i ↦ (threeStepWeightPolynomial lam w).eval (lam i) *
      lam i ^ (j : ℕ)) h
  have hzero : ∑ i, w i *
      ((threeStepWeightPolynomial lam w).eval (lam i) *
        lam i ^ (j : ℕ)) = 0 := by
    convert horth using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [threeStepWeightPolynomial_eval]
    simp only [threeStepWeightEval]
    ring
  calc
    -(∑ i, threeStepExternalInsertionDirection w h i *
        (threeStepWeightPolynomial lam w).eval (lam i) *
          lam i ^ (j : ℕ)) =
        -(∑ i, threeStepExternalInsertionDirection w h i *
          ((threeStepWeightPolynomial lam w).eval (lam i) *
            lam i ^ (j : ℕ))) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = -((threeStepWeightPolynomial lam w).eval (lam h) *
          lam h ^ (j : ℕ) -
        ∑ i, w i * ((threeStepWeightPolynomial lam w).eval (lam i) *
          lam i ^ (j : ℕ))) := by rw [hins]
    _ = -(threeStepWeightPolynomial lam w).eval (lam h) *
          lam h ^ (j : ℕ) := by rw [hzero]; ring

end

end ProofProject
