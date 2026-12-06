module

public import RestartedCG.PrescribedVectorFourierStatement
public import RestartedCG.QuarticExamplePeriodicParseval

@[expose] public section


open MeasureTheory Filter
open scoped ENNReal

namespace ForsytheCG

set_option maxHeartbeats 1600000

noncomputable abbrev prescribedPeriodHaar : Measure PrescribedPeriodCircle :=
  @AddCircle.haarAddCircle (2 * Real.pi) prescribedPeriodPositive

private theorem volumeHaar :
    (volume : Measure PrescribedPeriodCircle) = ENNReal.ofReal (2*Real.pi) • prescribedPeriodHaar :=
  AddCircle.volume_eq_smul_haarAddCircle

private theorem haarAC : prescribedPeriodHaar ≪ (volume : Measure PrescribedPeriodCircle) := by
  rw [volumeHaar]
  exact Measure.absolutelyContinuous_smul (by positivity)

theorem prescribedPeriodVolumeAC : (volume : Measure PrescribedPeriodCircle) ≪ prescribedPeriodHaar := by
  rw [volumeHaar]
  exact Measure.smul_absolutelyContinuous

theorem memLpHaar {E : Type} [NormedAddCommGroup E]
    (f : PrescribedPeriodCircle → E) (hf : MemLp f 2 volume) : MemLp f 2 prescribedPeriodHaar := by
  have hScale : ENNReal.ofReal (2*Real.pi) ≠ 0 := by positivity
  apply hf.of_measure_le_smul (c := (ENNReal.ofReal (2*Real.pi))⁻¹)
    (ENNReal.inv_ne_top.mpr hScale)
  rw [volumeHaar,smul_smul,ENNReal.inv_mul_cancel hScale ENNReal.ofReal_ne_top,one_smul]

namespace PrescribedVectorFourierAux

noncomputable def realScalarCoordinate {n : ℕ} (f : PrescribedStateL2 (PeriodicRealVector n))
    (i : Fin n) : PrescribedScalarL2 :=
  let L : PeriodicRealVector n →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  (memLpHaar (L ∘ f) (L.comp_memLp f)).toLp _

theorem realScalarCoordinate_ae {n : ℕ} (f : PrescribedStateL2 (PeriodicRealVector n))
    (i : Fin n) :
    (realScalarCoordinate f i : PrescribedPeriodCircle → ℂ) =ᵐ[prescribedPeriodHaar]
      fun t ↦ ((f t).ofLp i : ℂ) := by
  let L : PeriodicRealVector n →L[ℝ] ℂ :=
    Complex.ofRealCLM.comp (EuclideanSpace.proj i)
  exact MemLp.coeFn_toLp (memLpHaar (L ∘ f) (L.comp_memLp f))

noncomputable def vectorFourierCoeff {n : ℕ}
    (f : PrescribedStateL2 (PeriodicRealVector n)) (k : ℤ) : PeriodicComplexVector n :=
  WithLp.toLp 2 (fun i ↦ fourierCoeff (realScalarCoordinate f i) k)

theorem vectorFourierParseval {n : ℕ}
    (f : PrescribedStateL2 (PeriodicRealVector n)) :
    HasSum (fun k ↦ (2*Real.pi)*‖vectorFourierCoeff f k‖^2) (‖f‖^2) := by
  have hS (s : Finset (Fin n)) : HasSum
      (fun k : ℤ ↦ ∑ i ∈ s, (2*Real.pi)*‖fourierCoeff (realScalarCoordinate f i) k‖^2)
      (∑ i ∈ s, prescribedScalarSquaredL2 (realScalarCoordinate f i)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi hs =>
      simpa only [Finset.sum_insert hi] using (prescribedPeriodicParseval (realScalarCoordinate f i)).add hs
  have hVal (i : Fin n) : prescribedScalarSquaredL2 (realScalarCoordinate f i) =
      ∫ t : PrescribedPeriodCircle, ‖(f t).ofLp i‖^2 := by
    apply integral_congr_ae
    filter_upwards [prescribedPeriodVolumeAC.ae_le (realScalarCoordinate_ae f i)] with t ht
    rw [ht,Complex.norm_real]
  have hIntegrable (i : Fin n) (_hi : i ∈ (Finset.univ : Finset (Fin n))) :
      Integrable (fun t : PrescribedPeriodCircle ↦ ‖(f t).ofLp i‖^2) := by
    let L : PeriodicRealVector n →L[ℝ] ℝ := EuclideanSpace.proj i
    have hMem : MemLp (fun t ↦ (f t).ofLp i) 2 (volume : Measure PrescribedPeriodCircle) :=
      L.comp_memLp f
    have h := hMem.integrable_norm_rpow (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using h
  have hValAll : (∑ i, prescribedScalarSquaredL2 (realScalarCoordinate f i)) = ‖f‖^2 := by
    simp_rw [hVal]
    rw [← integral_finset_sum _ hIntegrable, ← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t ↦ by
      change (∑ i, ‖(f t).ofLp i‖^2) = inner ℝ (f t) (f t)
      rw [real_inner_self_eq_norm_sq,PiLp.norm_sq_eq_of_L2]
  convert hS Finset.univ using 1
  · funext k
    rw [PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
    rfl
  · exact hValAll.symm

theorem vectorFourierReality {n : ℕ} (f : PrescribedStateL2 (PeriodicRealVector n))
    (k : ℤ) (i : Fin n) :
    (vectorFourierCoeff f (-k)).ofLp i = star ((vectorFourierCoeff f k).ofLp i) := by
  apply (prescribedPeriodicFourierReality (realScalarCoordinate f i)).1 _ k
  filter_upwards [realScalarCoordinate_ae f i] with t ht
  rw [ht]
  simp

theorem realOfConj {z : ℂ} (hz : star z = z) : (z.re : ℂ) = z := by
  apply Complex.ext
  · simp
  · have hh := congrArg Complex.im hz
    change -z.im = z.im at hh
    simp only [Complex.ofReal_im]
    linarith only [hh]

theorem vectorCoordinates_memLp {n : ℕ} (f : Fin n → PrescribedScalarL2) :
    MemLp (fun t ↦ ∑ i, (f i t).re • EuclideanSpace.single i (1 : ℝ)) 2 volume := by
  let L (i : Fin n) : ℂ →L[ℝ] PeriodicRealVector n :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))).comp Complex.reCLM
  have hm (i : Fin n) : MemLp (fun t ↦ (f i t).re • EuclideanSpace.single i (1 : ℝ)) 2 volume := by
    rw [volumeHaar]
    exact ((L i).comp_memLp (f i)).smul_measure ENNReal.ofReal_ne_top
  exact memLp_finsetSum Finset.univ (fun i _ ↦ hm i)

noncomputable def vectorL2FromCoordinates {n : ℕ} (f : Fin n → PrescribedScalarL2) :
    PrescribedStateL2 (PeriodicRealVector n) :=
  (vectorCoordinates_memLp f).toLp _

theorem vectorL2FromCoordinates_ae {n : ℕ} (f : Fin n → PrescribedScalarL2) :
    (vectorL2FromCoordinates f : PrescribedPeriodCircle → PeriodicRealVector n) =ᵐ[volume]
      fun t ↦ ∑ i, (f i t).re • EuclideanSpace.single i (1 : ℝ) := by
  exact MemLp.coeFn_toLp (vectorCoordinates_memLp f)

theorem vectorFourierSurjective {n : ℕ} (a : ℤ → PeriodicComplexVector n)
    (hReal : ∀ k i, (a (-k)).ofLp i = star ((a k).ofLp i))
    (hSum : Summable (fun k ↦ ‖a k‖^2)) :
    ∃ f : PrescribedStateL2 (PeriodicRealVector n), vectorFourierCoeff f = a := by
  have hC (i : Fin n) : Summable (fun k ↦ ‖(a k).ofLp i‖^2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖(a k).ofLp j‖) (Finset.mem_univ i)) hSum
  choose f hf using fun i : Fin n ↦ (prescribedPeriodicFourierSurjectivity
    (fun k ↦ (a k).ofLp i) (hC i)).exists
  have hR (i : Fin n) : ∀ᵐ t ∂prescribedPeriodHaar, star (f i t) = f i t := by
    apply (prescribedPeriodicFourierReality (f i)).2
    intro k
    rw [hf,hf,hReal]
  let F := vectorL2FromCoordinates f
  have hCoord (i : Fin n) : realScalarCoordinate F i = f i := by
    apply Lp.ext
    filter_upwards [realScalarCoordinate_ae F i,haarAC.ae_le (vectorL2FromCoordinates_ae f),hR i]
      with t ht hF hrt
    rw [ht,hF,← realOfConj hrt]
    congr 1
    simp [EuclideanSpace.single,Pi.single_apply,mul_ite,Finset.sum_ite_eq',eq_comm]
  refine ⟨F,?_⟩
  funext k
  apply WithLp.ofLp_injective
  funext i
  exact (congrArg (fun y : PrescribedScalarL2 ↦ fourierCoeff y k) (hCoord i)).trans (hf i k)

end PrescribedVectorFourierAux

open PrescribedVectorFourierAux

noncomputable def prescribedVectorFourier (n : ℕ) : PrescribedVectorFourier n := by
  refine ⟨vectorFourierCoeff,?_,vectorFourierParseval,vectorFourierReality,vectorFourierSurjective,?_⟩
  · intro f k i
    exact congrFun (fourierCoeff_congr_ae (realScalarCoordinate_ae f i)) k
  · intro f g h
    have hC (i : Fin n) : realScalarCoordinate f i = realScalarCoordinate g i := by
      have he (k : ℤ) : fourierCoeff (realScalarCoordinate f i) k =
          fourierCoeff (realScalarCoordinate g i) k :=
        congrArg (fun a : ℤ → PeriodicComplexVector n ↦ (a k).ofLp i) h
      let U := (@fourierBasis (2*Real.pi) prescribedPeriodPositive).repr
      apply U.injective
      apply Subtype.ext
      funext k
      simpa only [U,fourierBasis_repr] using he k
    apply Lp.ext
    apply (ae_all_iff.mpr (fun i : Fin n ↦ prescribedPeriodVolumeAC.ae_le ((realScalarCoordinate_ae f i).symm.trans
      ((hC i) ▸ realScalarCoordinate_ae g i)))).mono
    intro t ht
    apply WithLp.ofLp_injective
    funext i
    exact Complex.ofReal_injective (ht i)

end ForsytheCG
