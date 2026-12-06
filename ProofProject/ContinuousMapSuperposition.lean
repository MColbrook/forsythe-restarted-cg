module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section


/-!
# Pointwise nonlinear maps on compact continuous-curve spaces

This module gives the bounded linear algebra behind the Nemytskii
(superposition) operator on `C(K,E)`. It is used to express derivatives of
the Picard operator without introducing coordinatewise estimates repeatedly.
-/

namespace ProofProject

noncomputable section

open Filter Uniformity

variable {K E F : Type*}
  [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Postcomposition of a continuous curve by a continuous map. -/
def continuousMapSuperposition (f : E → F) (hf : Continuous f) :
    C(K, E) → C(K, F) :=
  fun x ↦ ⟨fun t ↦ f (x t), hf.comp x.continuous⟩

@[simp]
theorem continuousMapSuperposition_apply
    (f : E → F) (hf : Continuous f) (x : C(K, E)) (t : K) :
    continuousMapSuperposition f hf x t = f (x t) :=
  rfl

/-- Postcomposition is continuous in the compact-open (equivalently here,
uniform) topology. -/
theorem continuous_continuousMapSuperposition
    (f : E → F) (hf : Continuous f) :
    Continuous (continuousMapSuperposition (K := K) f hf) := by
  let fc : C(E, F) := ⟨f, hf⟩
  have heq : continuousMapSuperposition (K := K) f hf =
      fun x : C(K, E) ↦ fc.comp x := by
    funext x
    ext t
    rfl
  rw [heq]
  exact ContinuousMap.continuous_postcomp (X := K) fc

/-- Pointwise pairing of two continuous maps, as a linear map. -/
def continuousMapProdMkLinearMap :
    (C(K, E) × C(K, F)) →ₗ[ℝ] C(K, E × F) where
  toFun p := ContinuousMap.prodMk p.1 p.2
  map_add' p q := by
    ext t <;> simp
  map_smul' c p := by
    ext t <;> simp

/-- Pointwise pairing is bounded for the sup norms. -/
def continuousMapProdMkLinear :
    (C(K, E) × C(K, F)) →L[ℝ] C(K, E × F) :=
  (continuousMapProdMkLinearMap (K := K) (E := E) (F := F)).mkContinuous
    1 fun p ↦ by
      change ‖ContinuousMap.prodMk p.1 p.2‖ ≤ 1 * ‖p‖
      rw [one_mul, ContinuousMap.norm_le _ (norm_nonneg _)]
      intro t
      change max ‖p.1 t‖ ‖p.2 t‖ ≤ ‖p‖
      rw [Prod.norm_def]
      exact max_le_max
        (ContinuousMap.norm_coe_le_norm p.1 t)
        (ContinuousMap.norm_coe_le_norm p.2 t)

@[simp]
theorem continuousMapProdMkLinear_apply
    (p : C(K, E) × C(K, F)) (t : K) :
    continuousMapProdMkLinear (K := K) (E := E) (F := F) p t =
      (p.1 t, p.2 t) :=
  rfl

/-- Embed a scalar parameter and a state curve as the curve
`t ↦ (parameter, state t)`. -/
def continuousMapParameterStateCurve :
    (ℝ × C(K, E)) →L[ℝ] C(K, ℝ × E) :=
  continuousMapProdMkLinear (K := K) (E := ℝ) (F := E) ∘L
    (((ContinuousLinearMap.const ℝ K) ∘L
        ContinuousLinearMap.fst ℝ ℝ C(K, E)).prod
      (ContinuousLinearMap.snd ℝ ℝ C(K, E)))

@[simp]
theorem continuousMapParameterStateCurve_apply
    (mux : ℝ × C(K, E)) (t : K) :
    continuousMapParameterStateCurve (K := K) (E := E) mux t =
      (mux.1, mux.2 t) :=
  rfl

/-- Apply a continuous curve of bounded linear maps pointwise to a continuous
curve of vectors. -/
def continuousMapPointwiseLinearPrimitive
    (A : C(K, E →L[ℝ] F)) (x : C(K, E)) : C(K, F) where
  toFun t := A t (x t)
  continuous_toFun := by
    fun_prop

@[simp]
theorem continuousMapPointwiseLinearPrimitive_apply
    (A : C(K, E →L[ℝ] F)) (x : C(K, E)) (t : K) :
    continuousMapPointwiseLinearPrimitive A x t = A t (x t) :=
  rfl

/-- Pointwise application is linear in the vector-valued curve. -/
def continuousMapPointwiseLinearMap
    (A : C(K, E →L[ℝ] F)) : C(K, E) →ₗ[ℝ] C(K, F) where
  toFun := continuousMapPointwiseLinearPrimitive A
  map_add' x y := by
    ext t
    simp
  map_smul' c x := by
    ext t
    simp

/-- Sup-norm estimate for pointwise application. -/
theorem norm_continuousMapPointwiseLinearPrimitive_le
    (A : C(K, E →L[ℝ] F)) (x : C(K, E)) :
    ‖continuousMapPointwiseLinearPrimitive A x‖ ≤ ‖A‖ * ‖x‖ := by
  exact (ContinuousMap.norm_le
    (f := continuousMapPointwiseLinearPrimitive A x)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).2 fun t ↦
      (A t).le_opNorm (x t) |>.trans <|
        (mul_le_mul_of_nonneg_right
          (ContinuousMap.norm_coe_le_norm A t) (norm_nonneg _)).trans <|
        mul_le_mul_of_nonneg_left
          (ContinuousMap.norm_coe_le_norm x t) (norm_nonneg _)

/-- Pointwise application as a bounded linear operator between curve spaces. -/
def continuousMapPointwiseLinear
    (A : C(K, E →L[ℝ] F)) : C(K, E) →L[ℝ] C(K, F) :=
  (continuousMapPointwiseLinearMap (K := K) A).mkContinuous ‖A‖ fun x ↦ by
    change ‖continuousMapPointwiseLinearPrimitive A x‖ ≤ ‖A‖ * ‖x‖
    exact norm_continuousMapPointwiseLinearPrimitive_le (K := K) A x

@[simp]
theorem continuousMapPointwiseLinear_apply
    (A : C(K, E →L[ℝ] F)) (x : C(K, E)) (t : K) :
    continuousMapPointwiseLinear A x t = A t (x t) :=
  rfl

theorem norm_continuousMapPointwiseLinear_le
    (A : C(K, E →L[ℝ] F)) :
    ‖continuousMapPointwiseLinear A‖ ≤ ‖A‖ := by
  apply ContinuousLinearMap.opNorm_le_bound
      (M := ‖A‖) (continuousMapPointwiseLinear (K := K) A) (norm_nonneg A)
  intro x
  change ‖continuousMapPointwiseLinearPrimitive A x‖ ≤ ‖A‖ * ‖x‖
  exact norm_continuousMapPointwiseLinearPrimitive_le (K := K) A x

/-- Pointwise application is also linear in the operator-valued curve. -/
def continuousMapPointwiseLinearLiftLinear :
    C(K, E →L[ℝ] F) →ₗ[ℝ] (C(K, E) →L[ℝ] C(K, F)) where
  toFun := continuousMapPointwiseLinear
  map_add' A B := by
    ext x t
    simp
  map_smul' c A := by
    ext x t
    simp

/-- The lift from operator-valued curves to operators on curve spaces has
norm at most one. -/
def continuousMapPointwiseLinearLift :
    C(K, E →L[ℝ] F) →L[ℝ] (C(K, E) →L[ℝ] C(K, F)) :=
  (continuousMapPointwiseLinearLiftLinear (K := K) (E := E) (F := F)).mkContinuous
      (1 : ℝ) fun (A : C(K, E →L[ℝ] F)) ↦ by
    change ‖continuousMapPointwiseLinear (K := K) A‖ ≤ 1 * ‖A‖
    simpa only [one_mul] using
      norm_continuousMapPointwiseLinear_le (K := K) (E := E) (F := F) A

@[simp]
theorem continuousMapPointwiseLinearLift_apply
    (A : C(K, E →L[ℝ] F)) :
    continuousMapPointwiseLinearLift (K := K) (E := E) (F := F) A =
      continuousMapPointwiseLinear (K := K) A :=
  rfl

/-- Along a continuous base curve, the derivative of a `C¹` finite-
dimensional map is a continuous operator-valued curve. -/
def continuousMapFDerivCurve
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : C(K, E)) :
    C(K, E →L[ℝ] F) where
  toFun t := fderiv ℝ f (x t)
  continuous_toFun := hf.continuous_fderiv one_ne_zero |>.comp x.continuous

@[simp]
theorem continuousMapFDerivCurve_apply
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : C(K, E)) (t : K) :
    continuousMapFDerivCurve f hf x t = fderiv ℝ f (x t) :=
  rfl

/-- The canonical pointwise derivative candidate for a superposition
operator. -/
def continuousMapSuperpositionFDeriv
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : C(K, E)) :
    C(K, E) →L[ℝ] C(K, F) :=
  continuousMapPointwiseLinear (continuousMapFDerivCurve f hf x)

@[simp]
theorem continuousMapSuperpositionFDeriv_apply
    (f : E → F) (hf : ContDiff ℝ 1 f)
    (x dx : C(K, E)) (t : K) :
    continuousMapSuperpositionFDeriv f hf x dx t =
      fderiv ℝ f (x t) (dx t) :=
  rfl

/-- The derivative candidate varies continuously with the base curve. -/
theorem continuous_continuousMapSuperpositionFDeriv
    (f : E → F) (hf : ContDiff ℝ 1 f) :
    Continuous (continuousMapSuperpositionFDeriv (K := K) f hf) := by
  have hfd : Continuous (fderiv ℝ f) :=
    hf.continuous_fderiv one_ne_zero
  have hcurve : Continuous
      (fun x : C(K, E) ↦ continuousMapFDerivCurve f hf x) := by
    have heq : (fun x : C(K, E) ↦ continuousMapFDerivCurve f hf x) =
        continuousMapSuperposition (K := K) (fderiv ℝ f) hfd := by
      funext x
      ext t
      rfl
    rw [heq]
    exact continuous_continuousMapSuperposition (K := K) (fderiv ℝ f) hfd
  have heq : continuousMapSuperpositionFDeriv (K := K) f hf =
      fun x : C(K, E) ↦
        continuousMapPointwiseLinearLift (K := K) (E := E) (F := F)
          (continuousMapFDerivCurve f hf x) := by
    funext x
    exact (continuousMapPointwiseLinearLift_apply
      (K := K) (E := E) (F := F) (continuousMapFDerivCurve f hf x)).symm
  rw [heq]
  exact (continuousMapPointwiseLinearLift
    (K := K) (E := E) (F := F)).continuous.comp hcurve

/-- A `C¹` finite-dimensional map induces a differentiable superposition
operator on the sup-norm space of continuous maps over a compact domain.
The compactness is used to make continuity of the finite-dimensional
derivative uniform along the range of the base map. -/
theorem hasFDerivAt_continuousMapSuperposition
    (f : E → F) (hf : ContDiff ℝ 1 f) (x : C(K, E)) :
    HasFDerivAt (continuousMapSuperposition (K := K) f hf.continuous)
      (continuousMapSuperpositionFDeriv f hf x) x := by
  rw [hasFDerivAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have hcompact : IsCompact (Set.range x) :=
    isCompact_range x.continuous
  have huniform :
      {p : E × E |
          p.1 ∈ Set.range x →
            dist (fderiv ℝ f p.1) (fderiv ℝ f p.2) < ε} ∈ 𝓤 E :=
    hcompact.uniformContinuousAt_of_continuousAt
      (fderiv ℝ f)
      (fun _ _ ↦ (hf.continuous_fderiv one_ne_zero).continuousAt)
      (Metric.dist_mem_uniformity hε)
  rcases Metric.mem_uniformity_dist.mp huniform with
    ⟨δ, hδ, hδsub⟩
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  have hyx : dist y x < δ := Metric.mem_ball.mp hy
  have hnonneg : 0 ≤ ε * ‖y - x‖ :=
    mul_nonneg hε.le (norm_nonneg _)
  exact (ContinuousMap.norm_le
    (f := continuousMapSuperposition f hf.continuous y -
      continuousMapSuperposition f hf.continuous x -
      continuousMapSuperpositionFDeriv f hf x (y - x)) hnonneg).2 fun t ↦ by
      have hyt : y t ∈ Metric.ball (x t) δ := by
        rw [Metric.mem_ball]
        calc
          dist (y t) (x t) = ‖(y - x) t‖ := by
            simp [dist_eq_norm]
          _ ≤ ‖y - x‖ := ContinuousMap.norm_coe_le_norm (y - x) t
          _ = dist y x := by simp [dist_eq_norm]
          _ < δ := hyx
      have hbound : ∀ z ∈ Metric.ball (x t) δ,
          ‖fderiv ℝ f z - fderiv ℝ f (x t)‖ ≤ ε := by
        intro z hz
        have hzdist : dist (x t) z < δ := by
          simpa only [dist_comm] using (Metric.mem_ball.mp hz)
        have hpair := hδsub hzdist
        have hxdomain : x t ∈ Set.range x := ⟨t, rfl⟩
        have hderivdist := hpair hxdomain
        simpa only [← dist_eq_norm, dist_comm] using hderivdist.le
      have hpoint :=
        (convex_ball (x t) δ).norm_image_sub_le_of_norm_fderiv_le'
          (f := f) (φ := fderiv ℝ f (x t))
          (fun z _ ↦ hf.differentiable one_ne_zero z) hbound
          (Metric.mem_ball_self hδ) hyt
      change ‖f (y t) - f (x t) -
          fderiv ℝ f (x t) (y t - x t)‖ ≤ ε * ‖y - x‖
      exact hpoint.trans <| mul_le_mul_of_nonneg_left
        (ContinuousMap.norm_coe_le_norm (y - x) t) hε.le

/-- One derivative-lifting step for superposition.  It is stated separately
from the concrete finite orders below so that the codomain universe is free
to grow when `fderiv` is itself operator-valued. -/
theorem contDiff_continuousMapSuperposition_succ
    (n : ℕ) (f : E → F) (hf1 : ContDiff ℝ 1 f)
    (hfd : ContDiff ℝ n (fderiv ℝ f))
    (hsuperFd : ContDiff ℝ n
      (continuousMapSuperposition (K := K) (fderiv ℝ f) hfd.continuous)) :
    ContDiff ℝ (n + 1)
      (continuousMapSuperposition (K := K) f hf1.continuous) := by
  have hcandidate : ContDiff ℝ n
      (continuousMapSuperpositionFDeriv (K := K) f hf1) := by
    have heq : continuousMapSuperpositionFDeriv (K := K) f hf1 =
        fun x : C(K, E) ↦
          continuousMapPointwiseLinearLift (K := K) (E := E) (F := F)
            (continuousMapSuperposition (K := K)
              (fderiv ℝ f) hfd.continuous x) := by
      funext x
      ext dx t
      rfl
    rw [heq]
    exact ContDiff.continuousLinearMap_comp
      (continuousMapPointwiseLinearLift
        (K := K) (E := E) (F := F)) hsuperFd
  exact contDiff_succ_iff_hasFDerivAt.mpr
    ⟨continuousMapSuperpositionFDeriv (K := K) f hf1,
      hcandidate,
      fun x ↦ hasFDerivAt_continuousMapSuperposition
        (K := K) f hf1 x⟩

/-- `C¹` superposition on compact continuous-map spaces. -/
theorem contDiff_one_continuousMapSuperposition
    (f : E → F) (hf : ContDiff ℝ 1 f) :
    ContDiff ℝ 1
      (continuousMapSuperposition (K := K) f hf.continuous) := by
  exact contDiff_one_iff_hasFDerivAt.mpr
    ⟨continuousMapSuperpositionFDeriv (K := K) f hf,
      continuous_continuousMapSuperpositionFDeriv (K := K) f hf,
      fun x ↦ hasFDerivAt_continuousMapSuperposition (K := K) f hf x⟩

/-- `C²` superposition on compact continuous-map spaces. -/
theorem contDiff_two_continuousMapSuperposition
    (f : E → F) (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 2
      (continuousMapSuperposition (K := K) f hf.continuous) := by
  have hf' : ContDiff ℝ ((1 : WithTop ℕ∞) + 1) f := by
    norm_num at hf ⊢
    exact hf
  have hfd : ContDiff ℝ 1 (fderiv ℝ f) :=
    (contDiff_succ_iff_fderiv.mp hf').2.2
  have hsuperFd := contDiff_one_continuousMapSuperposition
    (K := K) (fderiv ℝ f) hfd
  have hresult := contDiff_continuousMapSuperposition_succ
    (K := K) 1 f (ContDiff.one_of_succ hf') hfd hsuperFd
  have hdeg : ((1 : ℕ) : WithTop ℕ∞) + 1 = 2 := by norm_num
  rw [hdeg] at hresult
  exact hresult

/-- `C³` superposition on compact continuous-map spaces. -/
theorem contDiff_three_continuousMapSuperposition
    (f : E → F) (hf : ContDiff ℝ 3 f) :
    ContDiff ℝ 3
      (continuousMapSuperposition (K := K) f hf.continuous) := by
  have hf' : ContDiff ℝ ((2 : WithTop ℕ∞) + 1) f := by
    norm_num at hf ⊢
    exact hf
  have hfd : ContDiff ℝ 2 (fderiv ℝ f) :=
    (contDiff_succ_iff_fderiv.mp hf').2.2
  have hsuperFd := contDiff_two_continuousMapSuperposition
    (K := K) (fderiv ℝ f) hfd
  have hresult := contDiff_continuousMapSuperposition_succ
    (K := K) 2 f (ContDiff.one_of_succ hf') hfd hsuperFd
  have hdeg : ((2 : ℕ) : WithTop ℕ∞) + 1 = 3 := by norm_num
  rw [hdeg] at hresult
  exact hresult

/-- `C⁴` superposition on compact continuous-map spaces. -/
theorem contDiff_four_continuousMapSuperposition
    (f : E → F) (hf : ContDiff ℝ 4 f) :
    ContDiff ℝ 4
      (continuousMapSuperposition (K := K) f hf.continuous) := by
  have hf' : ContDiff ℝ ((3 : WithTop ℕ∞) + 1) f := by
    norm_num at hf ⊢
    exact hf
  have hfd : ContDiff ℝ 3 (fderiv ℝ f) :=
    (contDiff_succ_iff_fderiv.mp hf').2.2
  have hsuperFd := contDiff_three_continuousMapSuperposition
    (K := K) (fderiv ℝ f) hfd
  have hresult := contDiff_continuousMapSuperposition_succ
    (K := K) 3 f (ContDiff.one_of_succ hf') hfd hsuperFd
  have hdeg : ((3 : ℕ) : WithTop ℕ∞) + 1 = 4 := by norm_num
  rw [hdeg] at hresult
  exact hresult

/-- At a constant base curve, strict differentiability of the finite-
dimensional map gives differentiability of its superposition operator in the
sup norm.  The crucial uniformity is free here because every point of the
base curve is the same point. -/
theorem hasFDerivAt_continuousMapSuperposition_const
    [Nonempty K]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x₀ : E) :
    HasFDerivAt (continuousMapSuperposition (K := K) f hf.continuous)
      (continuousMapPointwiseLinear
        (ContinuousMap.const K (fderiv ℝ f x₀)))
      (ContinuousMap.const K x₀) := by
  rw [hasFDerivAt_iff_isLittleO]
  apply Asymptotics.IsLittleO.of_bound
  intro ε hε
  have hstrict : HasStrictFDerivAt f (fderiv ℝ f x₀) x₀ :=
    hf.hasStrictFDerivAt one_ne_zero
  have hpair : Tendsto (fun z : E ↦ (z, x₀)) (nhds x₀) (nhds (x₀, x₀)) := by
    exact continuousAt_id.prodMk continuousAt_const
  have hpoint : ∀ᶠ z in nhds x₀,
      ‖f z - f x₀ - fderiv ℝ f x₀ (z - x₀)‖ ≤
        ε * ‖z - x₀‖ :=
    hpair.eventually (hstrict.isLittleO.bound hε)
  rcases mem_nhds_iff.1 hpoint with ⟨U, hUsub, hUopen, hxU⟩
  have hcurves : ∀ᶠ x : C(K, E) in nhds (ContinuousMap.const K x₀),
      Set.MapsTo x Set.univ U :=
    ContinuousMap.eventually_mapsTo
      (f := ContinuousMap.const K x₀) (K := Set.univ) (U := U)
      isCompact_univ hUopen fun _ _ ↦ hxU
  filter_upwards [hcurves] with x hx
  have hnonneg : 0 ≤ ε * ‖x - ContinuousMap.const K x₀‖ :=
    mul_nonneg hε.le (norm_nonneg _)
  exact (ContinuousMap.norm_le
    (f := continuousMapSuperposition f hf.continuous x -
      continuousMapSuperposition f hf.continuous (ContinuousMap.const K x₀) -
      continuousMapPointwiseLinear
        (ContinuousMap.const K (fderiv ℝ f x₀))
        (x - ContinuousMap.const K x₀)) hnonneg).2 fun t ↦ by
      have ht := hUsub (hx (Set.mem_univ t))
      change ‖f (x t) - f x₀ -
          fderiv ℝ f x₀ (x t - x₀)‖ ≤
        ε * ‖x - ContinuousMap.const K x₀‖
      exact ht.trans <| mul_le_mul_of_nonneg_left
        (ContinuousMap.norm_coe_le_norm
          (x - ContinuousMap.const K x₀) t) hε.le

/-- The canonical derivative curve agrees with the constant-coefficient
derivative in the preceding theorem. -/
theorem hasFDerivAt_continuousMapSuperposition_const'
    [Nonempty K]
    (f : E → F) (hf : ContDiff ℝ 1 f) (x₀ : E) :
    HasFDerivAt (continuousMapSuperposition (K := K) f hf.continuous)
      (continuousMapSuperpositionFDeriv f hf (ContinuousMap.const K x₀))
      (ContinuousMap.const K x₀) := by
  have h := hasFDerivAt_continuousMapSuperposition_const
    (K := K) f hf x₀
  apply h.congr_fderiv
  ext dx t
  rfl

end

end ProofProject
