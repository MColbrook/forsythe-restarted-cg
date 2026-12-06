module

public import ProofProject.SixNodeCurvatureResponse
public import ProofProject.SixNodeActualRootCurvatureBridge
public import ProofProject.SixNodeActualReturnFirstJet
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

@[expose] public section


/-!
# Actual half-second jets for the clean six-node response

This module connects the exact response algebra in
`SixNodeCurvatureResponse` to the half Hessian of the canonical local
coordinate return.
-/

namespace ProofProject

noncomputable section

/-- The affine line through `a` in direction `v`. -/
def sixNodeCoordinateLine {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (a v : E) (s : ℝ) : E :=
  a + s • v

theorem hasDerivAt_sixNodeCoordinateLine
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a v : E) :
    HasDerivAt (sixNodeCoordinateLine a v) v 0 := by
  change HasDerivAt (fun s : ℝ ↦ a + s • v) v 0
  convert
    (hasDerivAt_const (x := (0 : ℝ)) a).add
      ((hasDerivAt_id (𝕜 := ℝ) (x := 0)).smul_const v) using 1
  · funext s
    rfl
  · simp

theorem contDiffAt_sixNodeCoordinateLine_two
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a v : E) :
    ContDiffAt ℝ 2 (sixNodeCoordinateLine a v) 0 := by
  unfold sixNodeCoordinateLine
  fun_prop

theorem iteratedDeriv_two_sixNodeCoordinateLine
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a v : E) :
    iteratedDeriv 2 (sixNodeCoordinateLine a v) 0 = 0 := by
  have hid : iteratedDeriv 2 (fun s : ℝ ↦ s) 0 = 0 := by
    change iteratedDeriv 2 id 0 = 0
    rw [iteratedDeriv_id]
    simp
  rw [show sixNodeCoordinateLine a v =
      fun s : ℝ ↦ a + s • v by rfl,
    iteratedDeriv_const_add (by norm_num) a,
    iteratedDeriv_smul_const (n := 2) contDiffAt_id v]
  rw [hid, zero_smul]

/-- A second Fréchet derivative in one repeated direction is the ordinary
second derivative along the corresponding affine line. -/
theorem fderiv_fderiv_apply_eq_iteratedDeriv_two_coordinateLine
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : E → F} {a v : E}
    (hG : ContDiffAt ℝ 2 G a) :
    (fderiv ℝ (fderiv ℝ G) a) v v =
      iteratedDeriv 2 (fun s : ℝ ↦ G (sixNodeCoordinateLine a v s)) 0 := by
  have hG' : ContDiffAt ℝ 2 G (sixNodeCoordinateLine a v 0) := by
    simpa [sixNodeCoordinateLine] using hG
  have hcomp := iteratedDeriv_vcomp_two hG'
    (contDiffAt_sixNodeCoordinateLine_two a v)
  have hlineDeriv := (hasDerivAt_sixNodeCoordinateLine a v).deriv
  have hlineSecond := iteratedDeriv_two_sixNodeCoordinateLine a v
  rw [show (fun s : ℝ ↦ G (sixNodeCoordinateLine a v s)) =
      G ∘ sixNodeCoordinateLine a v by rfl]
  rw [hcomp]
  simp only [sixNodeCoordinateLine, zero_smul, add_zero]
  rw [hlineDeriv, hlineSecond, map_zero, add_zero]
  rw [iteratedFDeriv_two_apply]

/-! ## Half-second derivative packages -/

/-- Product rule with the factorial `2` divided out. -/
theorem half_iteratedDeriv_two_mul
    {f g : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    (2 : ℝ)⁻¹ * iteratedDeriv 2 (fun y ↦ f y * g y) x =
      ((2 : ℝ)⁻¹ * iteratedDeriv 2 f x) * g x +
        deriv f x * deriv g x +
        f x * ((2 : ℝ)⁻¹ * iteratedDeriv 2 g x) := by
  rw [show (fun y ↦ f y * g y) = f * g by rfl,
    iteratedDeriv_mul hf hg]
  simp only [Nat.reduceAdd, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.choose_zero_right, Nat.cast_one, iteratedDeriv_zero, one_mul,
    Nat.reduceSub, Nat.choose_self, iteratedDeriv_one]
  norm_num [Nat.choose]
  ring

/-- Three-factor version of the preceding half-second product rule. -/
theorem half_iteratedDeriv_two_mul_mul
    {f g h : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x)
    (hh : ContDiffAt ℝ 2 h x) :
    (2 : ℝ)⁻¹ * iteratedDeriv 2 (fun y ↦ f y * g y * h y) x =
      ((2 : ℝ)⁻¹ * iteratedDeriv 2 f x) * g x * h x +
        f x * ((2 : ℝ)⁻¹ * iteratedDeriv 2 g x) * h x +
        f x * g x * ((2 : ℝ)⁻¹ * iteratedDeriv 2 h x) +
        deriv f x * deriv g x * h x +
        deriv f x * g x * deriv h x +
        f x * deriv g x * deriv h x := by
  have hfg : ContDiffAt ℝ 2 (fun y ↦ f y * g y) x := hf.mul hg
  rw [half_iteratedDeriv_two_mul hfg hh,
    half_iteratedDeriv_two_mul hf hg]
  have hfd : DifferentiableAt ℝ f x := hf.differentiableAt (by norm_num)
  have hgd : DifferentiableAt ℝ g x := hg.differentiableAt (by norm_num)
  have hderiv : deriv (fun y ↦ f y * g y) x =
      deriv f x * g x + f x * deriv g x :=
    (hfd.hasDerivAt.mul hgd.hasDerivAt).deriv
  rw [hderiv]
  ring

/-- Coefficient package for one half of the second derivative of a locally
monic cubic curve. -/
def sixNodeCubicHalfSecondJet
    (A : ℝ → Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C ((2 : ℝ)⁻¹ *
      iteratedDeriv 2 (fun s ↦ (A s).coeff 2) 0) * Polynomial.X ^ 2 +
    Polynomial.C ((2 : ℝ)⁻¹ *
      iteratedDeriv 2 (fun s ↦ (A s).coeff 1) 0) * Polynomial.X +
    Polynomial.C ((2 : ℝ)⁻¹ *
      iteratedDeriv 2 (fun s ↦ (A s).coeff 0) 0)

/-- Coefficient package for one half of the second derivative of a locally
monic quadratic curve. -/
def sixNodeQuadraticHalfSecondJet
    (K : ℝ → Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C ((2 : ℝ)⁻¹ *
      iteratedDeriv 2 (fun s ↦ (K s).coeff 1) 0) * Polynomial.X +
    Polynomial.C ((2 : ℝ)⁻¹ *
      iteratedDeriv 2 (fun s ↦ (K s).coeff 0) 0)

/-- Coefficient package for one half of the second derivative of a locally
affine polynomial curve. -/
def sixNodeAffineHalfSecondJet
    (U : ℝ → Polynomial ℝ) : Polynomial ℝ :=
  Polynomial.C ((2 : ℝ)⁻¹ *
      iteratedDeriv 2 (fun s ↦ (U s).coeff 1) 0) * Polynomial.X +
    Polynomial.C ((2 : ℝ)⁻¹ *
      iteratedDeriv 2 (fun s ↦ (U s).coeff 0) 0)

theorem sixNodeCubicHalfSecondJet_natDegree_le_two
    (A : ℝ → Polynomial ℝ) :
    (sixNodeCubicHalfSecondJet A).natDegree ≤ 2 := by
  unfold sixNodeCubicHalfSecondJet
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · apply (Polynomial.natDegree_add_le _ _).trans
    apply max_le
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        (Polynomial.natDegree_X_pow_le 2)
    · exact (Polynomial.natDegree_C_mul_le _ _).trans
        Polynomial.natDegree_X_le |>.trans (by omega)
  · rw [Polynomial.natDegree_C]
    exact Nat.zero_le _

theorem sixNodeQuadraticHalfSecondJet_natDegree_le_one
    (K : ℝ → Polynomial ℝ) :
    (sixNodeQuadraticHalfSecondJet K).natDegree ≤ 1 := by
  unfold sixNodeQuadraticHalfSecondJet
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · exact (Polynomial.natDegree_C_mul_le _ _).trans
      Polynomial.natDegree_X_le
  · rw [Polynomial.natDegree_C]
    exact Nat.zero_le _

theorem sixNodeAffineHalfSecondJet_natDegree_le_one
    (U : ℝ → Polynomial ℝ) :
    (sixNodeAffineHalfSecondJet U).natDegree ≤ 1 := by
  unfold sixNodeAffineHalfSecondJet
  apply (Polynomial.natDegree_add_le _ _).trans
  apply max_le
  · exact (Polynomial.natDegree_C_mul_le _ _).trans
      Polynomial.natDegree_X_le
  · rw [Polynomial.natDegree_C]
    exact Nat.zero_le _

/-- Evaluation commutes with the half-second cubic jet package. -/
theorem sixNodeCubicHalfSecondJet_eval
    {A : ℝ → Polynomial ℝ}
    (hmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (A s) 3)
    (hdiff : ∀ j : Fin 3,
      ContDiffAt ℝ 2 (fun s ↦ (A s).coeff (j : ℕ)) 0)
    (t : ℝ) :
    (sixNodeCubicHalfSecondJet A).eval t =
      (2 : ℝ)⁻¹ * iteratedDeriv 2 (fun s ↦ (A s).eval t) 0 := by
  have h0 : ContDiffAt ℝ 2 (fun s ↦ (A s).coeff 0) 0 := by
    simpa using hdiff (0 : Fin 3)
  have h1 : ContDiffAt ℝ 2 (fun s ↦ (A s).coeff 1) 0 := by
    simpa using hdiff (1 : Fin 3)
  have h2 : ContDiffAt ℝ 2 (fun s ↦ (A s).coeff 2) 0 := by
    simpa using hdiff (2 : Fin 3)
  have heq :
      (fun s ↦ (A s).eval t) =ᶠ[nhds 0]
        (fun s ↦ t ^ 3 +
          ((A s).coeff 2 * t ^ 2 +
            ((A s).coeff 1 * t + (A s).coeff 0))) := by
    filter_upwards [hmono] with s hs
    rw [monicCubic_eval_eq_coefficients hs]
    ring
  rw [heq.iteratedDeriv_eq 2]
  rw [iteratedDeriv_const_add (by norm_num) (t ^ 3)]
  rw [show (fun s ↦ (A s).coeff 2 * t ^ 2 +
      ((A s).coeff 1 * t + (A s).coeff 0)) =
      (fun s ↦ (A s).coeff 2 * t ^ 2) +
        (fun s ↦ (A s).coeff 1 * t + (A s).coeff 0) by rfl]
  rw [iteratedDeriv_add
    (h2.mul (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℝ ↦ t ^ 2) 0))
    ((h1.mul (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℝ ↦ t) 0)).add h0)]
  rw [show (fun s ↦ (A s).coeff 1 * t + (A s).coeff 0) =
      (fun s ↦ (A s).coeff 1 * t) + (fun s ↦ (A s).coeff 0) by rfl]
  rw [iteratedDeriv_add
    (h1.mul (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℝ ↦ t) 0)) h0]
  simp only [iteratedDeriv_mul_const_field]
  simp [sixNodeCubicHalfSecondJet]
  ring

/-- Evaluation commutes with the half-second monic-quadratic jet package. -/
theorem sixNodeQuadraticHalfSecondJet_eval
    {K : ℝ → Polynomial ℝ}
    (hmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (K s) 2)
    (hdiff : ∀ j : Fin 2,
      ContDiffAt ℝ 2 (fun s ↦ (K s).coeff (j : ℕ)) 0)
    (t : ℝ) :
    (sixNodeQuadraticHalfSecondJet K).eval t =
      (2 : ℝ)⁻¹ * iteratedDeriv 2 (fun s ↦ (K s).eval t) 0 := by
  have h0 : ContDiffAt ℝ 2 (fun s ↦ (K s).coeff 0) 0 := by
    simpa using hdiff (0 : Fin 2)
  have h1 : ContDiffAt ℝ 2 (fun s ↦ (K s).coeff 1) 0 := by
    simpa using hdiff (1 : Fin 2)
  have heq :
      (fun s ↦ (K s).eval t) =ᶠ[nhds 0]
        (fun s ↦ t ^ 2 + ((K s).coeff 1 * t + (K s).coeff 0)) := by
    filter_upwards [hmono] with s hs
    rw [monicQuadratic_eval_eq_coefficients hs]
    ring
  rw [heq.iteratedDeriv_eq 2]
  rw [iteratedDeriv_const_add (by norm_num) (t ^ 2)]
  rw [show (fun s ↦ (K s).coeff 1 * t + (K s).coeff 0) =
      (fun s ↦ (K s).coeff 1 * t) + (fun s ↦ (K s).coeff 0) by rfl]
  rw [iteratedDeriv_add
    (h1.mul (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℝ ↦ t) 0)) h0]
  simp only [iteratedDeriv_mul_const_field]
  simp [sixNodeQuadraticHalfSecondJet]
  ring

/-- Evaluation commutes with the half-second affine jet package. -/
theorem sixNodeAffineHalfSecondJet_eval
    {U : ℝ → Polynomial ℝ}
    (haffine : ∀ᶠ s in nhds (0 : ℝ), (U s).natDegree ≤ 1)
    (hdiff : ∀ j : Fin 2,
      ContDiffAt ℝ 2 (fun s ↦ (U s).coeff (j : ℕ)) 0)
    (t : ℝ) :
    (sixNodeAffineHalfSecondJet U).eval t =
      (2 : ℝ)⁻¹ * iteratedDeriv 2 (fun s ↦ (U s).eval t) 0 := by
  have h0 : ContDiffAt ℝ 2 (fun s ↦ (U s).coeff 0) 0 := by
    simpa using hdiff (0 : Fin 2)
  have h1 : ContDiffAt ℝ 2 (fun s ↦ (U s).coeff 1) 0 := by
    simpa using hdiff (1 : Fin 2)
  have heq :
      (fun s ↦ (U s).eval t) =ᶠ[nhds 0]
        (fun s ↦ (U s).coeff 1 * t + (U s).coeff 0) := by
    filter_upwards [haffine] with s hs
    exact affinePolynomial_eval_eq_coefficients hs t
  rw [heq.iteratedDeriv_eq 2]
  rw [show (fun s ↦ (U s).coeff 1 * t + (U s).coeff 0) =
      (fun s ↦ (U s).coeff 1 * t) + (fun s ↦ (U s).coeff 0) by rfl]
  rw [iteratedDeriv_add
    (h1.mul (contDiffAt_const : ContDiffAt ℝ 2 (fun _ : ℝ ↦ t) 0)) h0]
  simp only [iteratedDeriv_mul_const_field]
  simp [sixNodeAffineHalfSecondJet]
  ring

theorem contDiffAt_monicCubicCurve_eval
    {A : ℝ → Polynomial ℝ}
    (hmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (A s) 3)
    (hdiff : ∀ j : Fin 3,
      ContDiffAt ℝ 2 (fun s ↦ (A s).coeff (j : ℕ)) 0)
    (t : ℝ) : ContDiffAt ℝ 2 (fun s ↦ (A s).eval t) 0 := by
  have h0 : ContDiffAt ℝ 2 (fun s ↦ (A s).coeff 0) 0 := by
    simpa using hdiff (0 : Fin 3)
  have h1 : ContDiffAt ℝ 2 (fun s ↦ (A s).coeff 1) 0 := by
    simpa using hdiff (1 : Fin 3)
  have h2 : ContDiffAt ℝ 2 (fun s ↦ (A s).coeff 2) 0 := by
    simpa using hdiff (2 : Fin 3)
  let explicit : ℝ → ℝ := fun s ↦ t ^ 3 +
    ((A s).coeff 2 * t ^ 2 + ((A s).coeff 1 * t + (A s).coeff 0))
  have hexplicit : ContDiffAt ℝ 2 explicit 0 := by
    dsimp [explicit]
    fun_prop
  have heq : (fun s ↦ (A s).eval t) =ᶠ[nhds 0] explicit := by
    filter_upwards [hmono] with s hs
    dsimp [explicit]
    rw [monicCubic_eval_eq_coefficients hs]
    ring
  exact hexplicit.congr_of_eventuallyEq heq

theorem contDiffAt_monicQuadraticCurve_eval
    {K : ℝ → Polynomial ℝ}
    (hmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (K s) 2)
    (hdiff : ∀ j : Fin 2,
      ContDiffAt ℝ 2 (fun s ↦ (K s).coeff (j : ℕ)) 0)
    (t : ℝ) : ContDiffAt ℝ 2 (fun s ↦ (K s).eval t) 0 := by
  have h0 : ContDiffAt ℝ 2 (fun s ↦ (K s).coeff 0) 0 := by
    simpa using hdiff (0 : Fin 2)
  have h1 : ContDiffAt ℝ 2 (fun s ↦ (K s).coeff 1) 0 := by
    simpa using hdiff (1 : Fin 2)
  let explicit : ℝ → ℝ := fun s ↦
    t ^ 2 + ((K s).coeff 1 * t + (K s).coeff 0)
  have hexplicit : ContDiffAt ℝ 2 explicit 0 := by
    dsimp [explicit]
    fun_prop
  have heq : (fun s ↦ (K s).eval t) =ᶠ[nhds 0] explicit := by
    filter_upwards [hmono] with s hs
    dsimp [explicit]
    rw [monicQuadratic_eval_eq_coefficients hs]
    ring
  exact hexplicit.congr_of_eventuallyEq heq

theorem contDiffAt_affinePolynomialCurve_eval
    {U : ℝ → Polynomial ℝ}
    (haffine : ∀ᶠ s in nhds (0 : ℝ), (U s).natDegree ≤ 1)
    (hdiff : ∀ j : Fin 2,
      ContDiffAt ℝ 2 (fun s ↦ (U s).coeff (j : ℕ)) 0)
    (t : ℝ) : ContDiffAt ℝ 2 (fun s ↦ (U s).eval t) 0 := by
  have h0 : ContDiffAt ℝ 2 (fun s ↦ (U s).coeff 0) 0 := by
    simpa using hdiff (0 : Fin 2)
  have h1 : ContDiffAt ℝ 2 (fun s ↦ (U s).coeff 1) 0 := by
    simpa using hdiff (1 : Fin 2)
  let explicit : ℝ → ℝ := fun s ↦ (U s).coeff 1 * t + (U s).coeff 0
  have hexplicit : ContDiffAt ℝ 2 explicit 0 := by
    dsimp [explicit]
    fun_prop
  have heq : (fun s ↦ (U s).eval t) =ᶠ[nhds 0] explicit := by
    filter_upwards [haffine] with s hs
    exact affinePolynomial_eval_eq_coefficients hs t
  exact hexplicit.congr_of_eventuallyEq heq

/-- Half-second coefficient identity obtained by differentiating one exact
factor identity along a scalar curve.  All analytic details are isolated in
coefficientwise `ContDiffAt` hypotheses; the conclusion is polynomial. -/
theorem sixNode_factor_halfSecond_identity
    {D Kbar Abar Bbar kappa pA pB : Polynomial ℝ} {C : ℝ}
    {K A B U Knext : ℝ → Polynomial ℝ} {H : ℝ → ℝ}
    (hKmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (K s) 2)
    (hAmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (A s) 3)
    (hBmono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (B s) 3)
    (hUaffine : ∀ᶠ s in nhds (0 : ℝ), (U s).natDegree ≤ 1)
    (hKnextMono : ∀ᶠ s in nhds (0 : ℝ),
      Polynomial.IsMonicOfDegree (Knext s) 2)
    (hKdiff : ∀ j : Fin 2,
      ContDiffAt ℝ 2 (fun s ↦ (K s).coeff (j : ℕ)) 0)
    (hAdiff : ∀ j : Fin 3,
      ContDiffAt ℝ 2 (fun s ↦ (A s).coeff (j : ℕ)) 0)
    (hBdiff : ∀ j : Fin 3,
      ContDiffAt ℝ 2 (fun s ↦ (B s).coeff (j : ℕ)) 0)
    (hUdiff : ∀ j : Fin 2,
      ContDiffAt ℝ 2 (fun s ↦ (U s).coeff (j : ℕ)) 0)
    (hKnextDiff : ∀ j : Fin 2,
      ContDiffAt ℝ 2 (fun s ↦ (Knext s).coeff (j : ℕ)) 0)
    (hHdiff : ContDiffAt ℝ 2 H 0)
    (hKzero : K 0 = Kbar) (hAzero : A 0 = Abar)
    (hBzero : B 0 = Bbar) (hKnextZero : Knext 0 = Kbar)
    (hHzero : H 0 = C)
    (hKfirst : ∀ t, deriv (fun s ↦ (K s).eval t) 0 = kappa.eval t)
    (hAfirst : ∀ t, deriv (fun s ↦ (A s).eval t) 0 = pA.eval t)
    (hBfirst : ∀ t, deriv (fun s ↦ (B s).eval t) 0 = pB.eval t)
    (hHfirst : deriv H 0 = 0)
    (hfactor : ∀ᶠ s in nhds (0 : ℝ),
      K s * A s * B s =
        D * (K s + U s) + Polynomial.C (H s) * Knext s) :
    sixNodeQuadraticHalfSecondJet K * Abar * Bbar +
        Kbar * sixNodeCubicHalfSecondJet A * Bbar +
        Kbar * Abar * sixNodeCubicHalfSecondJet B +
        kappa * pA * Bbar + kappa * Abar * pB + Kbar * pA * pB =
      D * (sixNodeQuadraticHalfSecondJet K +
          sixNodeAffineHalfSecondJet U) +
        Polynomial.C ((2 : ℝ)⁻¹ * iteratedDeriv 2 H 0) * Kbar +
        Polynomial.C C * sixNodeQuadraticHalfSecondJet Knext := by
  apply Polynomial.funext
  intro t
  let kfun : ℝ → ℝ := fun s ↦ (K s).eval t
  let afun : ℝ → ℝ := fun s ↦ (A s).eval t
  let bfun : ℝ → ℝ := fun s ↦ (B s).eval t
  let ufun : ℝ → ℝ := fun s ↦ (U s).eval t
  let knfun : ℝ → ℝ := fun s ↦ (Knext s).eval t
  have hk := contDiffAt_monicQuadraticCurve_eval hKmono hKdiff t
  have ha := contDiffAt_monicCubicCurve_eval hAmono hAdiff t
  have hb := contDiffAt_monicCubicCurve_eval hBmono hBdiff t
  have hu := contDiffAt_affinePolynomialCurve_eval hUaffine hUdiff t
  have hkn := contDiffAt_monicQuadraticCurve_eval
    hKnextMono hKnextDiff t
  have hscalar :
      (fun s ↦ kfun s * afun s * bfun s) =ᶠ[nhds 0]
        (fun s ↦ D.eval t * (kfun s + ufun s) + H s * knfun s) := by
    filter_upwards [hfactor] with s hs
    have he := congrArg (fun F : Polynomial ℝ ↦ F.eval t) hs
    simpa [kfun, afun, bfun, ufun, knfun] using he
  have hleft := half_iteratedDeriv_two_mul_mul hk ha hb
  have hku : ContDiffAt ℝ 2 (fun s ↦ kfun s + ufun s) 0 := hk.add hu
  have hconst : ContDiffAt ℝ 2 (fun _ : ℝ ↦ D.eval t) 0 := contDiffAt_const
  have hrightFirst := half_iteratedDeriv_two_mul hconst hku
  have hrightSecond := half_iteratedDeriv_two_mul hHdiff hkn
  have hkuHalf :
      (2 : ℝ)⁻¹ * iteratedDeriv 2 (fun s ↦ kfun s + ufun s) 0 =
        (2 : ℝ)⁻¹ * iteratedDeriv 2 kfun 0 +
          (2 : ℝ)⁻¹ * iteratedDeriv 2 ufun 0 := by
    rw [show (fun s ↦ kfun s + ufun s) = kfun + ufun by rfl,
      iteratedDeriv_add hk hu]
    ring
  have hrightSum :
      (2 : ℝ)⁻¹ * iteratedDeriv 2
          (fun s ↦ D.eval t * (kfun s + ufun s) + H s * knfun s) 0 =
        D.eval t * ((2 : ℝ)⁻¹ * iteratedDeriv 2 kfun 0 +
          (2 : ℝ)⁻¹ * iteratedDeriv 2 ufun 0) +
          ((2 : ℝ)⁻¹ * iteratedDeriv 2 H 0) * Kbar.eval t +
          C * ((2 : ℝ)⁻¹ * iteratedDeriv 2 knfun 0) := by
    rw [show (fun s ↦ D.eval t * (kfun s + ufun s) + H s * knfun s) =
        (fun s ↦ D.eval t * (kfun s + ufun s)) +
          (fun s ↦ H s * knfun s) by rfl]
    rw [iteratedDeriv_add (hconst.mul hku) (hHdiff.mul hkn)]
    rw [mul_add]
    rw [hrightFirst, hrightSecond, hkuHalf]
    rw [hHfirst, zero_mul, hKnextZero, hHzero]
    simp [knfun, iteratedDeriv_const]
    ring
  have hhalves := congrArg (fun y : ℝ ↦ (2 : ℝ)⁻¹ * y)
    (hscalar.iteratedDeriv_eq 2)
  rw [hleft, hrightSum] at hhalves
  simp only [kfun, afun, bfun, ufun, knfun] at hhalves
  rw [hKzero, hAzero, hBzero,
    hKfirst, hAfirst, hBfirst] at hhalves
  rw [← sixNodeQuadraticHalfSecondJet_eval hKmono hKdiff t,
    ← sixNodeCubicHalfSecondJet_eval hAmono hAdiff t,
    ← sixNodeCubicHalfSecondJet_eval hBmono hBdiff t,
    ← sixNodeAffineHalfSecondJet_eval hUaffine hUdiff t,
    ← sixNodeQuadraticHalfSecondJet_eval hKnextMono hKnextDiff t]
    at hhalves
  simpa using hhalves

/-! ## The actual pure-normal phase curve -/

/-- The actual reconstructed weight along a pure affine-normal coordinate
line. -/
noncomputable def sixNodeActualPureNormalWeightCurve
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (s : ℝ) : Fin 6 → ℝ :=
  sixNodeActualCoordinateWeight hlam hw hsum hfixed hcoprime
    (sixNodeCoordinateLine (sixNodeExplicitFactorCoordinates lam w)
      (sixNodePureNormalCoordinateDirection u) s)

/-- Successive actual squared-weight phases along the preceding curve. -/
noncomputable def sixNodeActualPureNormalWeightPhase
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : ℕ) (s : ℝ) : Fin 6 → ℝ :=
  sixNodeCanonicalWeightOrbit lam
    (sixNodeActualPureNormalWeightCurve
      hlam hw hsum hfixed hcoprime u s) n

noncomputable def sixNodeActualPureNormalCubicPhase
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : ℕ) (s : ℝ) : Polynomial ℝ :=
  sixNodeCanonicalCubic lam
    (sixNodeActualPureNormalWeightPhase
      hlam hw hsum hfixed hcoprime u n s)

noncomputable def sixNodeActualPureNormalQuadraticPhase
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : ℕ) (s : ℝ) : Polynomial ℝ :=
  sixNodeExplicitRecoveredQuadratic lam
    (sixNodeActualPureNormalWeightPhase
      hlam hw hsum hfixed hcoprime u n s)

noncomputable def sixNodeActualPureNormalNormalPhase
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : ℕ) (s : ℝ) : Polynomial ℝ :=
  sixNodeExplicitFactorNormal lam
    (sixNodeActualPureNormalWeightPhase
      hlam hw hsum hfixed hcoprime u n s)

noncomputable def sixNodeActualPureNormalEnergyPhase
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  threeStepWeightEnergy lam
    (sixNodeActualPureNormalWeightPhase
      hlam hw hsum hfixed hcoprime u n s)

@[simp]
theorem sixNodeActualPureNormalWeightCurve_zero
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) :
    sixNodeActualPureNormalWeightCurve
      hlam hw hsum hfixed hcoprime u 0 = w := by
  simp [sixNodeActualPureNormalWeightCurve, sixNodeCoordinateLine]

theorem contDiffAt_sixNodeActualPureNormalWeightCurve
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) :
    ContDiffAt ℝ ⊤
      (sixNodeActualPureNormalWeightCurve
        hlam hw hsum hfixed hcoprime u) 0 := by
  have houter := contDiffAt_sixNodeActualCoordinateWeight
    hlam hw hsum hfixed hcoprime
  have hline : ContDiffAt ℝ ⊤
      (sixNodeCoordinateLine (sixNodeExplicitFactorCoordinates lam w)
        (sixNodePureNormalCoordinateDirection u)) 0 := by
    unfold sixNodeCoordinateLine
    fun_prop
  have houter' : ContDiffAt ℝ ⊤
      (sixNodeActualCoordinateWeight hlam hw hsum hfixed hcoprime)
      (sixNodeCoordinateLine (sixNodeExplicitFactorCoordinates lam w)
        (sixNodePureNormalCoordinateDirection u) 0) := by
    simpa [sixNodeCoordinateLine] using houter
  exact houter'.comp 0 hline

theorem sixNodeActualPureNormalWeightPhase_zero_values
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) :
    sixNodeActualPureNormalWeightPhase
        hlam hw hsum hfixed hcoprime u 0 0 = w ∧
      sixNodeActualPureNormalWeightPhase
        hlam hw hsum hfixed hcoprime u 1 0 =
          threeStepWeightMap lam w ∧
      sixNodeActualPureNormalWeightPhase
        hlam hw hsum hfixed hcoprime u 2 0 = w ∧
      sixNodeActualPureNormalWeightPhase
        hlam hw hsum hfixed hcoprime u 3 0 =
          threeStepWeightMap lam w := by
  have hreturn := threeStepWeightReturn_eq_of_positive_sixNode_fixedSheet
    hlam hw hfixed
  have hreturn' :
      threeStepWeightMap lam (threeStepWeightMap lam w) = w := by
    simpa [threeStepWeightReturn] using hreturn
  constructor
  · simp [sixNodeActualPureNormalWeightPhase]
  constructor
  · simp [sixNodeActualPureNormalWeightPhase]
  constructor
  · simpa [sixNodeActualPureNormalWeightPhase] using hreturn'
  · simpa [sixNodeActualPureNormalWeightPhase] using
      congrArg (threeStepWeightMap lam) hreturn'

theorem contDiffAt_sixNodeActualPureNormalWeightPhase
    {lam w : Fin 6 → ℝ}
    (hlam : Function.Injective lam) (hw : ∀ i, 0 < w i)
    (hsum : ∑ i : Fin 6, w i = 1)
    (hfixed : sixNodeCanonicalCubic lam w *
          sixNodeCanonicalCubic lam (threeStepWeightMap lam w) =
        sixNodeNodalPolynomial lam +
          Polynomial.C (threeStepWeightEnergy lam w))
    (hcoprime : IsCoprime (sixNodeCanonicalCubic lam w)
      (sixNodeCanonicalCubic lam (threeStepWeightMap lam w)))
    (u : Polynomial ℝ) (n : Fin 4) :
    ContDiffAt ℝ ⊤
      (sixNodeActualPureNormalWeightPhase
        hlam hw hsum hfixed hcoprime u (n : ℕ)) 0 := by
  let T := threeStepWeightMap lam
  let W₀ := sixNodeActualPureNormalWeightCurve
    hlam hw hsum hfixed hcoprime u
  let W₁ : ℝ → Fin 6 → ℝ := fun s ↦ T (W₀ s)
  let W₂ : ℝ → Fin 6 → ℝ := fun s ↦ T (W₁ s)
  let W₃ : ℝ → Fin 6 → ℝ := fun s ↦ T (W₂ s)
  have hW₀ : ContDiffAt ℝ ⊤ W₀ 0 := by
    simpa [W₀] using contDiffAt_sixNodeActualPureNormalWeightCurve
      hlam hw hsum hfixed hcoprime u
  have hW₀zero : W₀ 0 = w := by
    simp [W₀]
  have hw₁ : ∀ i, 0 < T w i := by
    simpa [T] using
      sixNode_threeStepWeightMap_positive_of_positive_fixedSheet
        hlam hw hfixed
  have hHpos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw
  have hH₁pos := sixNode_threeStepWeightEnergy_pos_of_positive hlam hw₁
  have hT₀ : ContDiffAt ℝ ⊤ T w := by
    simpa [T] using contDiffAt_threeStepWeightMap lam
      (sixNode_finiteMomentGram_three_det_ne_zero hlam hw) hHpos.ne'
  have hT₁ : ContDiffAt ℝ ⊤ T (T w) := by
    simpa [T] using contDiffAt_threeStepWeightMap lam
      (sixNode_finiteMomentGram_three_det_ne_zero hlam hw₁) hH₁pos.ne'
  have hW₁ : ContDiffAt ℝ ⊤ W₁ 0 := by
    have houter : ContDiffAt ℝ ⊤ T (W₀ 0) := by simpa [hW₀zero] using hT₀
    exact houter.comp 0 hW₀
  have hW₁zero : W₁ 0 = T w := by simp [W₁, hW₀zero]
  have hW₂ : ContDiffAt ℝ ⊤ W₂ 0 := by
    have houter : ContDiffAt ℝ ⊤ T (W₁ 0) := by simpa [hW₁zero] using hT₁
    exact houter.comp 0 hW₁
  have hreturn : T (T w) = w := by
    simpa [T, threeStepWeightReturn] using
      threeStepWeightReturn_eq_of_positive_sixNode_fixedSheet
        hlam hw hfixed
  have hW₂zero : W₂ 0 = w := by simp [W₂, hW₁zero, hreturn]
  have hW₃ : ContDiffAt ℝ ⊤ W₃ 0 := by
    have houter : ContDiffAt ℝ ⊤ T (W₂ 0) := by simpa [hW₂zero] using hT₀
    exact houter.comp 0 hW₂
  fin_cases n
  · change ContDiffAt ℝ ⊤ W₀ 0
    exact hW₀
  · change ContDiffAt ℝ ⊤ W₁ 0
    exact hW₁
  · change ContDiffAt ℝ ⊤ W₂ 0
    exact hW₂
  · change ContDiffAt ℝ ⊤ W₃ 0
    exact hW₃

/-! ## Algebraic cancellation of the static half-second response -/

/--
The three consecutive half-second factor identities contain many coordinate
second jets which play no role in the root curvature.  The phase-zero
identity transports a ``static'' response through the next two phases.
Subtracting that transported identity cancels both this response and the
ubiquitous `K * p * q` term.  What remains is exactly the two-phase response
calculated in `SixNodeCurvatureResponse`.

This lemma is stated before introducing any analytic curve
packages: it is the small algebraic target to which the actual Hessian
calculation reduces.  The four `x` polynomials are the half-second cubic
jets, the three `k` polynomials the half-second monic-quadratic jets, and
`a₁,a₂` the half-second affine-normal jets.
-/
theorem sixNode_threePhase_halfJet_curvature_eval_first
    {P Q D p q x₀ x₁ x₂ x₃ k₁ k₂ k₃ a₁ a₂ : Polynomial ℝ}
    {C d eta₁ eta₂ eta₃ rho sigma : ℝ}
    (hP : Polynomial.IsMonicOfDegree P 3)
    (hQ : Polynomial.IsMonicOfDegree Q 3)
    (hPrho : P.eval rho ≠ 0) (hQrho : Q.eval rho ≠ 0)
    (hd : d ≠ 0)
    (hdval : d = -D.eval sigma / C)
    (hfixed : P * Q = D + Polynomial.C C)
    (ha₁ : a₁.natDegree ≤ 1) (ha₂ : a₂.natDegree ≤ 1)
    (hk₁ : k₁.natDegree ≤ 1) (hk₂ : k₂.natDegree ≤ 1)
    (hk₃ : k₃.natDegree ≤ 1)
    (hphaseZero :
      ((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) * Q * x₀ +
        ((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) * P * x₁ +
        ((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) * p * q =
        Polynomial.C eta₁ *
            ((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)) +
          Polynomial.C C * k₁)
    (hphaseOne :
      Polynomial.C C * k₁ +
        ((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) * P * x₁ +
        ((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) * Q * x₂ +
        ((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) * p * q +
        Polynomial.C d *
          ((Polynomial.X - Polynomial.C rho) *
            sixNodeDividedDifference D sigma) =
        D * a₁ + Polynomial.C eta₂ *
            ((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)) +
          Polynomial.C C * k₂)
    (hphaseTwo :
      Polynomial.C C * k₂ +
        ((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) * Q * x₂ +
        ((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) * P * x₃ +
        ((Polynomial.X - Polynomial.C rho) *
          (Polynomial.X - Polynomial.C sigma)) * p * q +
        Polynomial.C (2 * d) *
          ((Polynomial.X - Polynomial.C rho) *
            sixNodeDividedDifference D sigma) =
        D * a₂ + Polynomial.C eta₃ *
            ((Polynomial.X - Polynomial.C rho) *
              (Polynomial.X - Polynomial.C sigma)) +
          Polynomial.C C * k₃) :
    a₂.eval rho = sixNodeFirstRootCurvature P Q D C rho sigma := by
  let K := (Polynomial.X - Polynomial.C rho) *
    (Polynomial.X - Polynomial.C sigma)
  let u := Polynomial.X - Polynomial.C rho
  let J := sixNodeDividedDifference D sigma
  let r := Polynomial.C d⁻¹ * (x₂ - x₀)
  let s := Polynomial.C d⁻¹ * (x₃ - x₁)
  let a := Polynomial.C d⁻¹ * a₁
  let b := Polynomial.C d⁻¹ * a₂
  let k := Polynomial.C d⁻¹ * (k₂ - Polynomial.C 2 * k₁)
  let ell := Polynomial.C d⁻¹ * (k₃ - Polynomial.C 3 * k₁)
  let eta := (eta₂ - eta₁) / d
  let zeta := (eta₃ - eta₁) / d
  have hrawOne :
      K * Q * (x₂ - x₀) + Polynomial.C d * (u * J) =
        D * a₁ + Polynomial.C (eta₂ - eta₁) * K +
          Polynomial.C C * (k₂ - Polynomial.C 2 * k₁) := by
    dsimp [K, u, J] at hphaseZero hphaseOne ⊢
    simp only [map_sub, map_ofNat] at hphaseZero hphaseOne ⊢
    linear_combination hphaseOne - hphaseZero
  have hrawTwo :
      Polynomial.C C * (k₂ - Polynomial.C 2 * k₁) +
          K * (x₂ - x₀) * Q + K * P * (x₃ - x₁) +
          Polynomial.C (2 * d) * (u * J) =
        D * a₂ + Polynomial.C (eta₃ - eta₁) * K +
          Polynomial.C C * (k₃ - Polynomial.C 3 * k₁) := by
    dsimp [K, u, J] at hphaseZero hphaseTwo ⊢
    simp only [map_sub, map_ofNat] at hphaseZero hphaseTwo ⊢
    linear_combination hphaseTwo - hphaseZero
  have hcancel (F : Polynomial ℝ) :
      Polynomial.C d⁻¹ * (Polynomial.C d * F) = F := by
    rw [← mul_assoc, ← Polynomial.C_mul]
    simp [hd]
  have hCcancel : Polynomial.C d⁻¹ * Polynomial.C d = 1 := by
    rw [← Polynomial.C_mul]
    simp [hd]
  have hcancelTwo (F : Polynomial ℝ) :
      Polynomial.C d⁻¹ * (Polynomial.C (2 * d) * F) = F + F := by
    rw [show Polynomial.C (2 * d) =
        Polynomial.C 2 * Polynomial.C d by rw [← Polynomial.C_mul]]
    have hCtwo : Polynomial.C (2 : ℝ) = (2 : Polynomial ℝ) := by rfl
    rw [hCtwo]
    calc
      Polynomial.C d⁻¹ * (2 * Polynomial.C d * F) =
          2 * (Polynomial.C d⁻¹ * Polynomial.C d) * F := by ring
      _ = F + F := by rw [hCcancel]; ring
  have hphaseOneScaled :
      K * Q * r + u * J =
        D * a + Polynomial.C eta * K + Polynomial.C C * k := by
    dsimp [r, a, k, eta]
    calc
      K * Q * (Polynomial.C d⁻¹ * (x₂ - x₀)) + u * J =
          Polynomial.C d⁻¹ *
            (K * Q * (x₂ - x₀) + Polynomial.C d * (u * J)) := by
        calc
          K * Q * (Polynomial.C d⁻¹ * (x₂ - x₀)) + u * J =
              Polynomial.C d⁻¹ * (K * Q * (x₂ - x₀)) + u * J := by ring
          _ = Polynomial.C d⁻¹ * (K * Q * (x₂ - x₀)) +
              Polynomial.C d⁻¹ * (Polynomial.C d * (u * J)) := by
            rw [hcancel]
          _ = _ := by ring
      _ = Polynomial.C d⁻¹ *
            (D * a₁ + Polynomial.C (eta₂ - eta₁) * K +
              Polynomial.C C * (k₂ - Polynomial.C 2 * k₁)) := by
        rw [hrawOne]
      _ = D * (Polynomial.C d⁻¹ * a₁) +
            Polynomial.C ((eta₂ - eta₁) / d) * K +
            Polynomial.C C *
              (Polynomial.C d⁻¹ *
                (k₂ - Polynomial.C 2 * k₁)) := by
        rw [div_eq_mul_inv]
        simp only [map_mul, map_inv₀, map_eq_zero]
        ring
  have hphaseTwoScaled :
      Polynomial.C C * k + K * r * Q + K * P * s +
          (u * J + u * J) =
        D * b + Polynomial.C zeta * K + Polynomial.C C * ell := by
    dsimp [r, s, b, k, ell, zeta]
    calc
      Polynomial.C C *
            (Polynomial.C d⁻¹ * (k₂ - Polynomial.C 2 * k₁)) +
          K * (Polynomial.C d⁻¹ * (x₂ - x₀)) * Q +
          K * P * (Polynomial.C d⁻¹ * (x₃ - x₁)) +
          (u * J + u * J) =
          Polynomial.C d⁻¹ *
          (Polynomial.C C * (k₂ - Polynomial.C 2 * k₁) +
            K * (x₂ - x₀) * Q + K * P * (x₃ - x₁) +
            Polynomial.C (2 * d) * (u * J)) := by
          calc
            Polynomial.C C *
                  (Polynomial.C d⁻¹ *
                    (k₂ - Polynomial.C 2 * k₁)) +
                K * (Polynomial.C d⁻¹ * (x₂ - x₀)) * Q +
                K * P * (Polynomial.C d⁻¹ * (x₃ - x₁)) +
                (u * J + u * J) =
              Polynomial.C d⁻¹ *
                  (Polynomial.C C * (k₂ - Polynomial.C 2 * k₁)) +
                Polynomial.C d⁻¹ * (K * (x₂ - x₀) * Q) +
                Polynomial.C d⁻¹ * (K * P * (x₃ - x₁)) +
                (u * J + u * J) := by ring
            _ = Polynomial.C d⁻¹ *
                  (Polynomial.C C * (k₂ - Polynomial.C 2 * k₁)) +
                Polynomial.C d⁻¹ * (K * (x₂ - x₀) * Q) +
                Polynomial.C d⁻¹ * (K * P * (x₃ - x₁)) +
                Polynomial.C d⁻¹ *
                  (Polynomial.C (2 * d) * (u * J)) := by
              rw [hcancelTwo]
            _ = _ := by ring
      _ = Polynomial.C d⁻¹ *
          (D * a₂ + Polynomial.C (eta₃ - eta₁) * K +
            Polynomial.C C * (k₃ - Polynomial.C 3 * k₁)) := by
        rw [hrawTwo]
      _ = D * (Polynomial.C d⁻¹ * a₂) +
          Polynomial.C ((eta₃ - eta₁) / d) * K +
          Polynomial.C C *
            (Polynomial.C d⁻¹ *
              (k₃ - Polynomial.C 3 * k₁)) := by
        rw [div_eq_mul_inv]
        simp only [map_mul, map_inv₀, map_eq_zero]
        ring
  have ha : a.natDegree ≤ 1 := by
    dsimp [a]
    exact (Polynomial.natDegree_C_mul_le _ _).trans ha₁
  have hb : b.natDegree ≤ 1 := by
    dsimp [b]
    exact (Polynomial.natDegree_C_mul_le _ _).trans ha₂
  have hk : k.natDegree ≤ 1 := by
    dsimp [k]
    apply (Polynomial.natDegree_C_mul_le _ _).trans
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le hk₂ ((Polynomial.natDegree_C_mul_le _ _).trans hk₁))
  have hell : ell.natDegree ≤ 1 := by
    dsimp [ell]
    apply (Polynomial.natDegree_C_mul_le _ _).trans
    exact (Polynomial.natDegree_sub_le _ _).trans
      (max_le hk₃ ((Polynomial.natDegree_C_mul_le _ _).trans hk₁))
  have hresponse := sixNode_twoPhase_curvatureResponse_scaled_eval_first
    hP hQ hPrho hQrho hfixed ha hk hb hell
    (by simpa [K, u, J] using hphaseOneScaled)
    (by simpa [K, u, J] using hphaseTwoScaled)
  rw [← hdval] at hresponse
  have hbEval : b.eval rho = d⁻¹ * a₂.eval rho := by
    simp [b]
  rw [hbEval] at hresponse
  field_simp [hd] at hresponse
  exact hresponse

end

end ProofProject
