module

public import RestartedCG.QuarticExamplePeriodicParsevalStatement

@[expose] public section


open MeasureTheory
open scoped ENNReal

namespace ForsytheCG

theorem prescribedPeriodicParseval : PrescribedPeriodicParseval := by
  intro f
  unfold prescribedScalarSquaredL2
  rw [AddCircle.volume_eq_smul_haarAddCircle, integral_smul_measure]
  simp only [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * Real.pi), smul_eq_mul]
  exact (hasSum_sq_fourierCoeff f).mul_left (2 * Real.pi)

theorem prescribedPeriodicFourierSurjectivity : PrescribedPeriodicFourierSurjectivity := by
  intro a ha
  let coeffs : lp (fun _ : ℤ ↦ ℂ) 2 := ⟨a, (memℓp_gen_iff (by norm_num)).2 (by simpa using ha)⟩
  let B := (@fourierBasis (2 * Real.pi) prescribedPeriodPositive).repr
  let f := B.symm coeffs
  have hf : ∀ k, fourierCoeff f k = a k := by
    intro k
    rw [← fourierBasis_repr]
    change B (B.symm coeffs) k = _
    rw [B.apply_symm_apply]
  refine ⟨f, hf, ?_⟩
  intro g hg
  apply B.injective
  apply Subtype.ext
  funext k
  have hRepr (u : PrescribedScalarL2) : B u k = fourierCoeff u k :=
    fourierBasis_repr u k
  exact (hRepr g).trans ((hg k).trans ((hf k).symm.trans (hRepr f).symm))

theorem prescribedPeriodicSobolevRealization : PrescribedPeriodicSobolevRealization := by
  intro a ha
  have h₁ : Summable (fun k ↦ ‖a k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
      nlinarith only [mul_nonneg (sq_nonneg (k : ℝ)) (sq_nonneg ‖a k‖)]) ha
  let g (k : ℤ) := (k : ℂ) * Complex.I * a k
  have hnorm (k : ℤ) : ‖g k‖ ^ 2 = (k : ℝ) ^ 2 * ‖a k‖ ^ 2 := by
    simp only [g, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast, mul_pow, sq_abs]
  have h₂ : Summable (fun k ↦ ‖g k‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ by
      rw [hnorm]
      nlinarith only [sq_nonneg ‖a k‖]) ha
  obtain ⟨f, hf, hfUnique⟩ := prescribedPeriodicFourierSurjectivity a h₁
  obtain ⟨f', hf', hf'Unique⟩ := prescribedPeriodicFourierSurjectivity g h₂
  refine ⟨(f, f'), ⟨hf, hf', ?_⟩, ?_⟩
  · have h := (prescribedPeriodicParseval f).add (prescribedPeriodicParseval f')
    simp only [hf, hf', hnorm] at h
    convert h using 1
    funext k
    ring
  · intro q hq
    exact Prod.ext (hfUnique q.1 hq.1) (hf'Unique q.2 hq.2.1)

theorem prescribedPeriodicFourierReality : PrescribedPeriodicFourierReality := by
  intro f
  let conj := Complex.conjCLE.toContinuousLinearMap
  let g : PrescribedScalarL2 := conj.compLp f
  have hg : ∀ᵐ t ∂(@AddCircle.haarAddCircle (2 * Real.pi) prescribedPeriodPositive), g t = star (f t) :=
    conj.coeFn_compLp f
  have hcoeff (k : ℤ) : fourierCoeff g k = star (fourierCoeff f (-k)) := by
    rw [congrFun (fourierCoeff_congr_ae hg) k]
    unfold fourierCoeff
    calc
      _ = ∫ t : PrescribedPeriodCircle, (starRingEnd ℂ) (fourier (- -k) t • f t)
          ∂(@AddCircle.haarAddCircle (2 * Real.pi) prescribedPeriodPositive) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun t ↦ by
          change fourier (-k) t * star (f t) = (starRingEnd ℂ) (fourier (- -k) t * f t)
          rw [neg_neg, fourier_neg, map_mul]
          rfl
      _ = _ := integral_conj
  constructor
  · intro hf k
    have hgf : g = f := by
      apply Lp.ext
      filter_upwards [hg, hf] with t hgt hft
      exact hgt.trans hft
    simpa only [hgf, neg_neg] using hcoeff (-k)
  · intro hreal
    let B := (@fourierBasis (2 * Real.pi) prescribedPeriodPositive).repr
    have hgf : g = f := by
      apply B.injective
      apply Subtype.ext
      funext k
      change B g k = B f k
      rw [show B g k = fourierCoeff g k from fourierBasis_repr g k,
        show B f k = fourierCoeff f k from fourierBasis_repr f k, hcoeff, hreal, star_star]
    filter_upwards [hg] with t ht
    rw [hgf] at ht
    exact ht.symm

end ForsytheCG

#print axioms ForsytheCG.prescribedPeriodicParseval
#print axioms ForsytheCG.prescribedPeriodicFourierSurjectivity
#print axioms ForsytheCG.prescribedPeriodicSobolevRealization
#print axioms ForsytheCG.prescribedPeriodicFourierReality
