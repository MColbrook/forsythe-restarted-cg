module

public import Mathlib.Analysis.Analytic.CPolynomial
public import Mathlib.Analysis.Analytic.ConvergenceRadius
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section


namespace ProofProject

noncomputable section

open scoped BigOperators

set_option maxHeartbeats 10000000

variable {ι A : Type*} [Fintype ι] [DecidableEq ι]
  [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A]

def freeLiftSummand
    (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) (n : ℕ) :
    (Fin n → ι) → ((ι → A) [×n]→L[ℝ] A) :=
  fun w ↦
    (p n (fun j ↦ Pi.single (w j) 1)) •
      ((ContinuousMultilinearMap.mkPiAlgebraFin ℝ n A).compContinuousLinearMap
        (fun j ↦ ContinuousLinearMap.proj (w j)))

def freeLiftCoeff
    (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) (n : ℕ) :
    (ι → A) [×n]→L[ℝ] A :=
  ∑ w : Fin n → ι, freeLiftSummand p n w

def freeLift
    (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) :
    FormalMultilinearSeries ℝ (ι → A) A :=
  fun n ↦ freeLiftCoeff p n

lemma norm_proj_le_one (i : ι) :
    ‖(ContinuousLinearMap.proj i : (ι → A) →L[ℝ] A)‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  simpa only [one_mul, ContinuousLinearMap.proj_apply] using norm_le_pi_norm x i

lemma norm_freeLiftSummand_le
    (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) (n : ℕ)
    (w : Fin n → ι) :
    ‖freeLiftSummand (A := A) p n w‖ ≤ ‖p n‖ := by
  unfold freeLiftSummand
  have hc : ‖p n (fun j ↦ Pi.single (w j) 1)‖ ≤ ‖p n‖ := by
    calc
      ‖p n (fun j : Fin n ↦
          (Pi.single (w j) (1 : ℝ) : ι → ℝ))‖
          ≤ ‖p n‖ * ∏ j : Fin n,
            ‖(Pi.single (w j) (1 : ℝ) : ι → ℝ)‖ :=
            (p n).le_opNorm (fun j : Fin n ↦
              (Pi.single (w j) (1 : ℝ) : ι → ℝ))
      _ = ‖p n‖ := by
        simp only [Pi.norm_single, norm_one, Finset.prod_const_one, mul_one]
  have hg :
      ‖(ContinuousMultilinearMap.mkPiAlgebraFin ℝ n A).compContinuousLinearMap
          (fun j : Fin n ↦
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ A) (w j)))‖ ≤ 1 := by
    calc
      _ ≤ ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ n A‖ *
              ∏ j, ‖(ContinuousLinearMap.proj (R := ℝ)
                (φ := fun _ : ι ↦ A) (w j) :
                (ι → A) →L[ℝ] A)‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
      _ ≤ 1 * ∏ _j : Fin n, 1 := by
            gcongr
            · simpa using
                (ContinuousMultilinearMap.norm_mkPiAlgebraFin_le
                  (𝕜 := ℝ) (A := A) (n := n))
            · exact norm_proj_le_one (A := A) _
      _ = 1 := by simp
  calc
    ‖(p n (fun j ↦ Pi.single (w j) 1)) •
        ((ContinuousMultilinearMap.mkPiAlgebraFin ℝ n A).compContinuousLinearMap
          (fun j : Fin n ↦ (ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : ι ↦ A) (w j))))‖
        ≤ ‖p n (fun j : Fin n ↦
              (Pi.single (w j) (1 : ℝ) : ι → ℝ))‖ *
            ‖(ContinuousMultilinearMap.mkPiAlgebraFin ℝ n A).compContinuousLinearMap
              (fun j : Fin n ↦ (ContinuousLinearMap.proj (R := ℝ)
                (φ := fun _ : ι ↦ A) (w j)))‖ :=
          ContinuousMultilinearMap.opNorm_smul_le _ _
    _ ≤ ‖p n‖ * 1 := by
      gcongr
    _ = ‖p n‖ := mul_one _

lemma norm_freeLiftCoeff_le
    (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) (n : ℕ) :
    ‖freeLiftCoeff (A := A) p n‖ ≤ (Fintype.card ι : ℝ) ^ n * ‖p n‖ := by
  unfold freeLiftCoeff
  calc
    ‖∑ w : Fin n → ι, freeLiftSummand p n w‖
        ≤ ∑ w : Fin n → ι, ‖freeLiftSummand (A := A) p n w‖ :=
          by
            simpa only using
              (norm_sum_le (Finset.univ : Finset (Fin n → ι))
                (fun w ↦ freeLiftSummand (A := A) p n w))
    _ ≤ ∑ _w : Fin n → ι, ‖p n‖ := by
          exact Finset.sum_le_sum fun w _ ↦
            norm_freeLiftSummand_le (A := A) p n w
    _ = (Fintype.card ι : ℝ) ^ n * ‖p n‖ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num

theorem freeLift_radius_pos
    (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ)
    (hp : 0 < p.radius) :
    0 < (freeLift (A := A) p).radius := by
  obtain ⟨C, r, hC, hr, hbound⟩ := p.le_mul_pow_of_radius_pos hp
  let d : ℝ := max 1 (Fintype.card ι : ℝ)
  let s : NNReal := ⟨(2 * d * r)⁻¹, by positivity⟩
  have hd : 0 < d := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hs : 0 < (s : ℝ) := by
    dsimp only [s]
    exact inv_pos.mpr (mul_pos (mul_pos zero_lt_two hd) hr)
  have hsRadius : (s : ENNReal) ≤ (freeLift (A := A) p).radius := by
    apply (freeLift (A := A) p).le_radius_of_bound C
    intro n
    have hcard : (Fintype.card ι : ℝ) ≤ d := le_max_right _ _
    calc
      ‖freeLift (A := A) p n‖ * (s : ℝ) ^ n
          ≤ ((Fintype.card ι : ℝ) ^ n * ‖p n‖) * (s : ℝ) ^ n := by
            gcongr
            exact norm_freeLiftCoeff_le (A := A) p n
      _ ≤ ((Fintype.card ι : ℝ) ^ n * (C * r ^ n)) * (s : ℝ) ^ n := by
            gcongr
            exact hbound n
      _ ≤ (d ^ n * (C * r ^ n)) * (s : ℝ) ^ n := by
            gcongr
      _ = C * (1 / 2 : ℝ) ^ n := by
            have hbase : d * r * (2 * d * r)⁻¹ = (1 / 2 : ℝ) := by
              field_simp [hd.ne', hr.ne']
            change d ^ n * (C * r ^ n) * (2 * d * r)⁻¹ ^ n =
              C * (1 / 2 : ℝ) ^ n
            rw [show d ^ n * (C * r ^ n) * (2 * d * r)⁻¹ ^ n =
                C * (d * r * (2 * d * r)⁻¹) ^ n by ring]
            rw [hbase]
      _ ≤ C := by
            exact mul_le_of_le_one_right hC.le
              (pow_le_one₀ (by norm_num : 0 ≤ (1 / 2 : ℝ))
                (by norm_num : (1 / 2 : ℝ) ≤ 1))
  exact lt_of_lt_of_le (by simpa using hs) hsRadius

def scalarTuple (x : ι → ℝ) : ι → A :=
  fun i ↦ x i • (1 : A)

lemma list_prod_smul_one (v : List ℝ) :
    (v.map fun r ↦ r • (1 : A)).prod = v.prod • (1 : A) := by
  induction v with
  | nil => simp
  | cons a v ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      simp [Algebra.smul_def, map_mul]

@[simp]
lemma freeLiftSummand_apply
    (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) (n : ℕ)
    (w : Fin n → ι) (m : Fin n → (ι → A)) :
    freeLiftSummand (A := A) p n w m =
      (p n (fun j ↦ Pi.single (w j) 1)) •
        (List.ofFn (fun j ↦ m j (w j))).prod := by
  simp [freeLiftSummand,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply]

lemma multilinear_diagonal_eq_sum_words
    (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) (n : ℕ)
    (x : ι → ℝ) :
    p n (fun _ ↦ x) =
      ∑ w : Fin n → ι,
        (∏ j, x (w j)) *
          p n (fun j ↦ Pi.single (w j) 1) := by
  classical
  calc
    p n (fun _ ↦ x) =
        p n (fun _ : Fin n ↦
          ∑ i : ι, x i • Pi.single (M := fun _ ↦ ℝ) i 1) := by
            congr 1
            funext j
            exact pi_eq_sum_univ' x
    _ = ∑ w : Fin n → ι,
        p n (fun j ↦ x (w j) •
          Pi.single (M := fun _ ↦ ℝ) (w j) 1) := by
            exact (p n).toMultilinearMap.map_sum _
    _ = ∑ w : Fin n → ι,
        (∏ j, x (w j)) *
          p n (fun j ↦ Pi.single (w j) 1) := by
            apply Finset.sum_congr rfl
            intro w hw
            change (p n).toMultilinearMap
                (fun j ↦ x (w j) •
                  Pi.single (M := fun _ ↦ ℝ) (w j) 1) =
              (∏ j, x (w j)) * (p n).toMultilinearMap
                (fun j ↦ Pi.single (M := fun _ ↦ ℝ) (w j) 1)
            simpa only [smul_eq_mul] using
              (p n).toMultilinearMap.map_smul_univ
                (fun j ↦ x (w j))
                (fun j ↦ Pi.single (M := fun _ ↦ ℝ) (w j) 1)

theorem freeLiftCoeff_scalarTuple
    (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ) (n : ℕ)
    (x : ι → ℝ) :
    freeLiftCoeff (A := A) p n
        (fun _ ↦ scalarTuple (A := A) x) =
      (p n (fun _ ↦ x)) • (1 : A) := by
  classical
  rw [multilinear_diagonal_eq_sum_words p n x]
  simp only [freeLiftCoeff, ContinuousMultilinearMap.sum_apply,
    freeLiftSummand_apply, scalarTuple]
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro w hw
  rw [show List.ofFn (fun j : Fin n ↦ x (w j) • (1 : A)) =
        (List.ofFn (fun j : Fin n ↦ x (w j))).map
        (fun r ↦ r • (1 : A)) by
          exact List.ofFn_comp' (fun j : Fin n ↦ x (w j))
            (fun r : ℝ ↦ r • (1 : A))]
  rw [list_prod_smul_one]
  simp only [smul_smul, smul_eq_mul, List.prod_ofFn]
  ring

theorem analyticAt_freeLift_sum [CompleteSpace A]
    (p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ)
    (hp : 0 < p.radius) :
    AnalyticAt ℝ (freeLift (A := A) p).sum 0 :=
  ((freeLift (A := A) p).hasFPowerSeriesOnBall
    (freeLift_radius_pos (A := A) p hp)).analyticAt

theorem eventually_freeLift_sum_scalarTuple [CompleteSpace A]
    {f : (ι → ℝ) → ℝ}
    {p : FormalMultilinearSeries ℝ (ι → ℝ) ℝ}
    (hp : HasFPowerSeriesAt f p 0) :
    ∀ᶠ x in nhds 0,
      (freeLift (A := A) p).sum (scalarTuple (A := A) x) =
        f x • (1 : A) := by
  have hfreeRadius : 0 < (freeLift (A := A) p).radius :=
    freeLift_radius_pos (A := A) p hp.radius_pos
  have hfreeSum : ∀ᶠ y in nhds (0 : ι → A),
      HasSum (fun n ↦ freeLift (A := A) p n (fun _ ↦ y))
        ((freeLift (A := A) p).sum y) := by
    simpa only [zero_add] using
      ((freeLift (A := A) p).hasFPowerSeriesOnBall hfreeRadius).eventually_hasSum
  have hscalarTendsto : Filter.Tendsto (scalarTuple (ι := ι) (A := A))
      (nhds (0 : ι → ℝ)) (nhds (0 : ι → A)) := by
    have hc : Continuous (fun x : ι → ℝ ↦ fun i ↦ x i • (1 : A)) := by
      fun_prop
    change Filter.Tendsto (fun x : ι → ℝ ↦ fun i ↦ x i • (1 : A))
      (nhds (0 : ι → ℝ)) (nhds (0 : ι → A))
    have hz : (fun i ↦ (0 : ι → ℝ) i • (1 : A)) = (0 : ι → A) := by
      ext i
      simp
    rw [← hz]
    exact hc.continuousAt
  have hfreePull := hscalarTendsto.eventually hfreeSum
  have hpSum : ∀ᶠ x in nhds (0 : ι → ℝ),
      HasSum (fun n ↦ p n (fun _ ↦ x)) (f x) := by
    simpa only [zero_add] using hp.eventually_hasSum
  filter_upwards [hfreePull, hpSum] with x hxLift hxScalar
  have hxScalarA :
      HasSum (fun n ↦ (p n (fun _ ↦ x)) • (1 : A))
        (f x • (1 : A)) := hxScalar.smul_const (1 : A)
  have hxLiftA :
      HasSum (fun n ↦ (p n (fun _ ↦ x)) • (1 : A))
        ((freeLift (A := A) p).sum (scalarTuple (A := A) x)) := by
    apply HasSum.congr_fun hxLift
    intro n
    exact (freeLiftCoeff_scalarTuple (A := A) p n x).symm
  exact hxLiftA.unique hxScalarA

end

end ProofProject
