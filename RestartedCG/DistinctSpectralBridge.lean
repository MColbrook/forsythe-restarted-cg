module

public import RestartedCG.DistinctSpectralBridgeStatement
public import RestartedCG.CoefficientLimits

@[expose] public section


open scoped BigOperators Topology
open Filter
open Polynomial ProofProject

namespace RestartedCG

noncomputable section

private theorem spectralFibreMass_nonneg {ι J : Type*} [Fintype ι] [DecidableEq J]
    (node : ι → J) (η : ι → ℝ) (j : J) : 0 ≤ spectralFibreMass node η j :=
  Finset.sum_nonneg fun i _ ↦ sq_nonneg (η i)

private theorem spectralFibreMass_weighted_sum {ι J : Type*}
    [Fintype ι] [Fintype J] [DecidableEq J]
    (node : ι → J) (η : ι → ℝ) (f : J → ℝ) :
    (∑ j, spectralFibreMass node η j * f j) = ∑ i, η i ^ 2 * f (node i) := by
  unfold spectralFibreMass
  simp only [Finset.sum_mul]
  calc
    _ = ∑ j : J, ∑ i ∈ Finset.univ.filter (fun i ↦ node i = j), η i ^ 2 * f (node i) := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro i hi
      rw [(Finset.mem_filter.mp hi).2]
    _ = _ := Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _) _

theorem distinctSpectralAggregation.{u,v} : DistinctSpectralAggregation.{u,v} := by
  intro ι J _ _ _ node η η' p H hH hrec
  dsimp only
  have hstep (j : J) : spectralFibreMass node η' j = spectralFibreMass node η j * p j ^ 2 / H := by
    unfold spectralFibreMass
    rw [Finset.sum_mul, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [hrec i, (Finset.mem_filter.mp hi).2]
  refine ⟨fun j ↦ ⟨spectralFibreMass_nonneg node η j, spectralFibreMass_nonneg node η' j⟩,
    ?_, spectralFibreMass_weighted_sum node η, ?_, ?_,
    spectralFibreMass_weighted_sum node η (fun j ↦ p j ^ 2), hstep, ?_⟩
  · intro j
    constructor
    · intro h
      by_contra! hn
      have hz : spectralFibreMass node η j = 0 := by
        unfold spectralFibreMass
        apply Finset.sum_eq_zero
        intro i hi
        rw [hn i (Finset.mem_filter.mp hi).2]
        simp
      exact h.ne' hz
    · rintro ⟨i, hi, hη⟩
      exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (η i))
        ⟨i, by simpa using hi, sq_pos_of_ne_zero hη⟩
  · simpa only [mul_one] using spectralFibreMass_weighted_sum node η (fun _ ↦ 1)
  · simpa only [mul_one] using spectralFibreMass_weighted_sum node η' (fun _ ↦ 1)
  · intro j
    rw [hstep j]
    constructor
    · intro h
      have h' : 0 < spectralFibreMass node η j * p j ^ 2 := (div_pos_iff_of_pos_right hH).1 h
      refine ⟨lt_of_le_of_ne (spectralFibreMass_nonneg node η j) ?_, ?_⟩
      · intro hz
        rw [← hz, zero_mul] at h'
        exact lt_irrefl _ h'
      · intro hz
        rw [hz, zero_pow (by decide), mul_zero] at h'
        exact lt_irrefl _ h'
    · rintro ⟨hw, hp⟩
      exact div_pos (mul_pos hw (sq_pos_of_ne_zero hp)) hH


private theorem krylovResidualPolynomial_natDegree_le {s : ℕ} (c : Fin s → ℝ) :
    (krylovResidualPolynomial c).natDegree ≤ s := by
  unfold krylovResidualPolynomial
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  apply natDegree_sum_le_of_forall_le
  intro j hj
  refine natDegree_mul_le.trans ?_
  simp only [natDegree_C, zero_add, natDegree_X_pow]
  exact Nat.succ_le_of_lt j.isLt

theorem spdDistinctSpectralBlock : SPDDistinctSpectralBlock := by
  intro n s A hA b x y hr hr' hmin
  let J := ↥(distinctEigenvalueNodes hA.isHermitian)
  let node := distinctEigenvalueIndex hA.isHermitian
  let r := residual A b x
  let r' := residual A b y
  let η := spectralCoords hA.isHermitian (normalizedResidual A b x)
  let η' := spectralCoords hA.isHermitian (normalizedResidual A b y)
  let w := spectralFibreMass node η
  let w' := spectralFibreMass node η'
  let N := euclideanNorm r
  let N' := euclideanNorm r'
  have hN : 0 < N := (euclideanNorm_pos_iff r).2 hr
  have hN' : 0 < N' := (euclideanNorm_pos_iff r').2 hr'
  obtain ⟨c, _, hmom, hrec⟩ := minimizer_spectral_block hA b r x y rfl hmin
  let R := krylovResidualPolynomial c
  let H : ℝ := ∑ μ : J, w μ * R.eval (μ : ℝ) ^ 2
  let γ := N / N'
  have hγ : 0 < γ := div_pos hN hN'
  have hunit : (∑ i, η i ^ 2) = 1 := spectralCoords_normalizedResidual_unit hA.isHermitian hr
  have hunit' : (∑ i, η' i ^ 2) = 1 := spectralCoords_normalizedResidual_unit hA.isHermitian hr'
  have hη (i : Fin n) : spectralCoords hA.isHermitian r i = N * η i := by
    have hi := congrFun (spectralCoords_normalizedResidual hA.isHermitian b x) i
    change η i = N⁻¹ * spectralCoords hA.isHermitian r i at hi
    rw [hi]
    field_simp [hN.ne']
  have hη' (i : Fin n) : η' i = γ * R.eval (node i : ℝ) * η i := by
    have hi := congrFun (spectralCoords_normalizedResidual hA.isHermitian b y) i
    change η' i = N'⁻¹ * spectralCoords hA.isHermitian r' i at hi
    rw [hi, hrec i, hη]
    change N'⁻¹ * (R.eval (node i : ℝ) * (N * η i)) = γ * R.eval (node i : ℝ) * η i
    ring
  have hmass (j : Fin s) : (∑ μ : J, w μ * R.eval (μ : ℝ) * (μ : ℝ) ^ (j : ℕ)) = 0 := by
    simp_rw [mul_assoc]
    rw [spectralFibreMass_weighted_sum node η (fun μ ↦ R.eval (μ : ℝ) * (μ : ℝ) ^ (j : ℕ))]
    have hz : N ^ 2 * (∑ i : Fin n, η i ^ 2 * (R.eval (node i : ℝ) * (node i : ℝ) ^ (j : ℕ))) = 0 := by
      calc
        _ = ∑ i : Fin n, spectralCoords hA.isHermitian r i ^ 2 *
            R.eval (hA.isHermitian.eigenvalues i) * hA.isHermitian.eigenvalues i ^ (j : ℕ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          rw [hη]
          change N ^ 2 * (η i ^ 2 * (R.eval (node i : ℝ) * (node i : ℝ) ^ (j : ℕ))) =
            (N * η i) ^ 2 * R.eval (node i : ℝ) * (node i : ℝ) ^ (j : ℕ)
          ring
        _ = 0 := hmom j
    exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero 2 hN.ne')
  have hpow : γ ^ 2 * H = 1 := by
    calc
      _ = γ ^ 2 * ∑ i, η i ^ 2 * R.eval (node i : ℝ) ^ 2 := by
        dsimp only [H, w]
        rw [spectralFibreMass_weighted_sum node η (fun μ ↦ R.eval (μ : ℝ) ^ 2)]
      _ = ∑ i, η' i ^ 2 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        rw [hη' i]
        ring
      _ = 1 := hunit'
  have hH : 0 < H := by
    by_contra! hnonpos
    have hn := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg γ) hnonpos
    rw [hpow] at hn
    exact zero_lt_one.not_ge hn
  have hγ' : γ ^ 2 = 1 / H := (eq_div_iff hH.ne').2 hpow
  have hrec' (i : Fin n) : η' i ^ 2 = η i ^ 2 * R.eval (node i : ℝ) ^ 2 / H := by
    rw [hη' i, mul_pow, mul_pow, hγ']
    ring
  have ha := distinctSpectralAggregation node η η' (fun μ ↦ R.eval (μ : ℝ)) H hH hrec'
  have hγroot : γ = (√H)⁻¹ := by
    have hs : (√H) ^ 2 = H := Real.sq_sqrt hH.le
    have hp : 0 < (√H)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hH)
    have he : γ ^ 2 = ((√H)⁻¹) ^ 2 := by rw [hγ', inv_pow, hs, one_div]
    apply le_antisymm <;> nlinarith
  suffices (∀ μ : J, 0 < (μ : ℝ)) by
    refine ⟨this, ha.1, ha.2.2.2.1.trans hunit, ha.2.2.2.2.1.trans hunit',
      R, krylovResidualPolynomial_eval_zero c, krylovResidualPolynomial_natDegree_le c,
      hmass, hH, ha.2.2.2.2.2.2.1, ha.2.2.2.2.2.2.2, ?_⟩
    intro i
    change η' i = R.eval (node i : ℝ) / √H * η i
    rw [hη' i, hγroot]
    ring
  intro μ
  obtain ⟨i, hi, hval⟩ := Finset.mem_image.mp μ.2
  rw [← hval]
  exact hA.eigenvalues_pos i


theorem monicSpectralNormalization.{u} : MonicSpectralNormalization.{u} := by
  intro J _ s x w w' R hdeg hmom H hH hstep
  have hfull : R.natDegree = s := by
    by_contra hn
    have hlt : R.natDegree < s := lt_of_le_of_ne hdeg hn
    have hz : H = 0 := by
      dsimp only [H]
      calc
        _ = ∑ i, w i * R.eval (x i) * R.eval (x i) := by
          apply Finset.sum_congr rfl
          intro i hi
          ring
        _ = ∑ i, ∑ j ∈ Finset.range s,
            R.coeff j * (w i * R.eval (x i) * (x i) ^ j) := by
          apply Finset.sum_congr rfl
          intro i hi
          nth_rw 2 [R.eval_eq_sum_range' hlt (x i)]
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = ∑ j ∈ Finset.range s, R.coeff j *
            (∑ i, w i * R.eval (x i) * (x i) ^ j) := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
        _ = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [hmom ⟨j, Finset.mem_range.mp hj⟩, mul_zero]
    exact hH.ne' hz
  have hR : R ≠ 0 := by
    intro hz
    apply hH.ne'
    simp [H, hz]
  let κ := R.leadingCoeff⁻¹
  have hκ : κ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hR)
  let P := R * C κ
  have hP : P.Monic := monic_mul_leadingCoeff_inv hR
  have hd : P.natDegree = s := (natDegree_mul_C hκ).trans hfull
  have hc : P.coeff s = 1 := hd ▸ hP.coeff_natDegree
  let a : Fin s → ℝ := fun j ↦ P.coeff j
  have hEval (t : ℝ) : generalMonicEval s a t = κ * R.eval t := by
    have hP' : P.eval t = κ * R.eval t := by simp [P, mul_comm]
    rw [← hP', P.eval_eq_sum_range' (by omega : P.natDegree < s + 1),
      Finset.sum_range_succ, hc, one_mul]
    simp only [generalMonicEval, lowerPolynomialEval, a, add_comm (t ^ s)]
    exact congrArg (fun z : ℝ ↦ z + t ^ s) (Fin.sum_univ_eq_sum_range (fun j ↦ P.coeff j * t ^ j) s)
  have hmon (j : Fin s) :
      (∑ i, w i * generalMonicEval s a (x i) * (x i) ^ (j : ℕ)) = 0 := by
    simp_rw [hEval]
    calc
      _ = κ * ∑ i, w i * R.eval (x i) * (x i) ^ (j : ℕ) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        ring
      _ = 0 := by rw [hmom j, mul_zero]
  let K := ∑ i, w i * generalMonicEval s a (x i) ^ 2
  have hK : K = κ ^ 2 * H := by
    dsimp only [K, H]
    simp_rw [hEval]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  have hKpos : 0 < K := by rw [hK]; exact mul_pos (sq_pos_of_ne_zero hκ) hH
  refine ⟨hfull, a, κ, hκ, hEval, hmon, hK, hKpos, ?_⟩
  intro i
  change w' i = w i * generalMonicEval s a (x i) ^ 2 / K
  rw [hstep, hEval, hK]
  field_simp [hH.ne', hκ]

theorem spdMonicSpectralOrbit : SPDMonicSpectralOrbit := by
  intro n s A hA b x hr hmin J w
  have hb (k : ℕ) := spdDistinctSpectralBlock A hA b (x k) (x (k + 1))
    (hr k) (hr (k + 1)) (hmin k)
  refine ⟨(hb 0).1, fun k μ ↦ ((hb k).2.1 μ).1, fun k ↦ (hb k).2.2.1, ?_⟩
  have hk (k : ℕ) : ∃ a : Fin s → ℝ,
      let H := ∑ μ : J, w k μ * generalMonicEval s a (μ : ℝ) ^ 2
      0 < H ∧
      (∀ μ, w (k + 1) μ = w k μ * generalMonicEval s a (μ : ℝ) ^ 2 / H) ∧
      (∀ j : Fin s, (∑ μ, w k μ * generalMonicEval s a (μ : ℝ) * (μ : ℝ) ^ (j : ℕ)) = 0) ∧
      (∀ μ, 0 < w (k + 1) μ ↔ 0 < w k μ ∧ generalMonicEval s a (μ : ℝ) ≠ 0) := by
    obtain ⟨_, _, _, _, R, _, hdeg, hmom, hH, hstep, hpersist, _⟩ := hb k
    obtain ⟨_, a, κ, hκ, hEval, hMon, _, hK, hStep⟩ :=
      monicSpectralNormalization s (fun μ : J ↦ (μ : ℝ)) (w k) (w (k + 1))
        R hdeg hmom hH hstep
    refine ⟨a, hK, hStep, hMon, ?_⟩
    intro μ
    rw [hpersist, hEval, mul_ne_zero_iff, and_iff_right hκ]
  choose a ha using hk
  let H (k : ℕ) := ∑ μ : J, w k μ * generalMonicEval s (a k) (μ : ℝ) ^ 2
  exact ⟨a, H, fun k ↦ (ha k).1, fun _ ↦ rfl, fun k ↦ (ha k).2.1,
    fun k ↦ (ha k).2.2.1, fun k ↦ (ha k).2.2.2⟩


theorem spdSpectralCoefficientLimits : SPDSpectralCoefficientLimits := by
  intro n s A hA b x hr hmin J w
  obtain ⟨_, hw, hunit, a, H, hpos, hH, hstep, hmom, _⟩ :=
    spdMonicSpectralOrbit A hA b x hr hmin
  have hinj : Function.Injective (fun μ : J ↦ (μ : ℝ)) := Subtype.val_injective
  obtain ⟨hsupport, hlimits⟩ :=
    finiteSpectralOrbitCoefficientLimits s (fun μ : J ↦ (μ : ℝ)) w a H
      hinj hw hunit hpos hH hstep hmom
  exact ⟨hsupport, a, H, hH, hmom, hlimits⟩

theorem positiveNodeMonicSign.{u} : PositiveNodeMonicSign.{u} := by
  intro J _ s x w P hP hdeg hx hw hmom hH
  by_cases hs : s = 0
  · have hd0 := hdeg.trans hs
    have hcoe : P.coeff 0 = 1 := hd0 ▸ hP.coeff_natDegree
    rw [hs, eq_C_of_natDegree_eq_zero hd0, hcoe]
    simp
  have hnoRoot (t : ℝ) (ht : t ≤ 0) : P.eval t ≠ 0 := by
    intro htRoot
    obtain ⟨Q, hQ⟩ := (dvd_iff_isRoot.mpr htRoot : X - C t ∣ P)
    have hQne : Q ≠ 0 := by
      intro h
      apply hP.ne_zero
      simp [hQ, h]
    have hQdeg : Q.natDegree < s := by
      have hd := natDegree_mul (X_sub_C_ne_zero t) hQne
      rw [← hQ, hdeg, natDegree_X_sub_C] at hd
      omega
    have hz : (∑ i, w i * P.eval (x i) * Q.eval (x i)) = 0 := by
      calc
        _ = ∑ i, ∑ j ∈ Finset.range s,
            Q.coeff j * (w i * P.eval (x i) * (x i) ^ j) := by
          apply Finset.sum_congr rfl
          intro i hi
          rw [Q.eval_eq_sum_range' hQdeg, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          ring
        _ = ∑ j ∈ Finset.range s, Q.coeff j *
            (∑ i, w i * P.eval (x i) * (x i) ^ j) := by
          rw [Finset.sum_comm]
          simp only [Finset.mul_sum]
        _ = 0 := by
          apply Finset.sum_eq_zero
          intro j hj
          rw [hmom ⟨j, Finset.mem_range.mp hj⟩, mul_zero]
    have heval (i : J) : P.eval (x i) = (x i - t) * Q.eval (x i) := by
      simp [hQ]
    let f (i : J) := w i * (x i - t) * Q.eval (x i) ^ 2
    have hf (i : J) : 0 ≤ f i := mul_nonneg
      (mul_nonneg (hw i) (sub_nonneg.mpr (ht.trans (hx i).le))) (sq_nonneg _)
    have hsum : (∑ i, f i) = 0 := by
      rw [← hz]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only [f]
      rw [heval]
      ring
    apply hH.ne'
    apply Finset.sum_eq_zero
    intro i hi
    have hfi : f i = 0 := le_antisymm
      (hsum ▸ (Finset.single_le_sum (fun j _ ↦ hf j) hi)) (hf i)
    change w i * (x i - t) * Q.eval (x i) ^ 2 = 0 at hfi
    rcases mul_eq_zero.mp hfi with hz | hz
    · have hwz := (mul_eq_zero.mp hz).resolve_right (sub_pos.mpr (ht.trans_lt (hx i))).ne'
      simp [hwz]
    · have hQz : Q.eval (x i) = 0 := by
        by_contra hn
        exact (pow_ne_zero 2 hn) hz
      simp [heval, hQz]
  let T : ℝ[X] := C ((-1 : ℝ) ^ s) * P.comp (-X)
  have hpow : (-1 : ℝ) ^ s ≠ 0 := pow_ne_zero _ (by norm_num)
  have hTdeg : 0 < T.degree := natDegree_pos_iff_degree_pos.mp (by
    dsimp only [T]
    rw [natDegree_C_mul hpow, natDegree_comp, natDegree_neg, natDegree_X, hdeg, mul_one]
    omega)
  have hTlc : 0 ≤ T.leadingCoeff := by
    dsimp only [T]
    rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_comp (by simp),
      hP.leadingCoeff, leadingCoeff_neg, leadingCoeff_X, hdeg, one_mul, ← sq]
    exact sq_nonneg _
  have hT (t : ℝ) : T.eval t = (-1 : ℝ) ^ s * P.eval (-t) := by
    simp [T, eval_comp]
  have hpos : ∃ t : ℝ, 0 ≤ t ∧ 0 < T.eval t := by
    exact ((Filter.eventually_ge_atTop 0).and
      ((T.tendsto_atTop_of_leadingCoeff_nonneg hTdeg hTlc).eventually_gt_atTop 0)).exists
  have hzero : 0 < T.eval 0 := by
    by_contra! hn
    obtain ⟨t, ht, hTt⟩ := hpos
    obtain ⟨u, hu, hTu⟩ := intermediate_value_Icc ht T.continuous.continuousOn
      (show 0 ∈ Set.Icc (T.eval 0) (T.eval t) from ⟨hn, hTt.le⟩)
    change T.eval u = 0 at hTu
    rw [hT u] at hTu
    exact hnoRoot (-u) (neg_nonpos.mpr hu.1) ((mul_eq_zero.mp hTu).resolve_left hpow)
  simpa only [hT, neg_zero] using hzero

end

end RestartedCG
