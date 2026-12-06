module

public import RestartedCG.CanonicalParityTransferStatement
public import RestartedCG.CanonicalZeroExtension
public import RestartedCG.SupportedWeightReturn

@[expose] public section


open Filter Polynomial ProofProject
open scoped BigOperators Topology

namespace RestartedCG

private theorem tendsto_of_dist_zero {X : Type*} [MetricSpace X] {x y : ℕ → X} {p : X}
    (hx : Tendsto x atTop (𝓝 p)) (hxy : Tendsto (fun n ↦ dist (y n) (x n)) atTop (𝓝 0)) :
    Tendsto y atTop (𝓝 p) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h := hxy.add (tendsto_iff_dist_tendsto_zero.mp hx)
  rw [zero_add] at h
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun _ ↦ dist_triangle _ _ _) h

private theorem asymptoticCloseness_apply {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    (x y : ℕ → X) (F : X → Y) (K : Set X)
    (hK : IsCompact K) (hxK : ∀ n, x n ∈ K)
    (hF : ∀ (p : X) (φ : ℕ → ℕ), StrictMono φ → Tendsto (x ∘ φ) atTop (𝓝 p) →
      ContinuousAt F p)
    (hclose : Tendsto (fun n ↦ dist (y n) (x n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ dist (F (y n)) (F (x n))) atTop (𝓝 0) := by
  by_contra h
  rw [Metric.tendsto_atTop] at h
  simp only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at h
  push Not at h
  obtain ⟨ε, hε, hbad⟩ := h
  obtain ⟨φ, hφ, hφbad⟩ := extraction_of_frequently_atTop (frequently_atTop.2 hbad)
  obtain ⟨p, _, ψ, hψ, hlim⟩ := hK.tendsto_subseq (x := x ∘ φ) (fun n ↦ hxK (φ n))
  let τ := φ ∘ ψ
  have hτ : StrictMono τ := hφ.comp hψ
  have hx : Tendsto (x ∘ τ) atTop (𝓝 p) := hlim
  have hy : Tendsto (y ∘ τ) atTop (𝓝 p) :=
    tendsto_of_dist_zero hx (hclose.comp hτ.tendsto_atTop)
  have hFx := (hF p τ hτ hx).tendsto.comp hx
  have hFy := (hF p τ hτ hx).tendsto.comp hy
  have hδ : Tendsto (fun n ↦ dist (F (y (τ n))) (F (x (τ n)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, dist_self] using hFy.dist hFx
  exact hε.not_ge (le_of_tendsto_of_tendsto' tendsto_const_nhds hδ (fun n ↦ hφbad (ψ n)))

private theorem canonicalPolynomialCoeff_continuousAt {ι : Type*} [Fintype ι]
    (s : ℕ) (lam w : ι → ℝ) (hdet : (finiteMomentGram s lam w).det ≠ 0) (j : ℕ) :
    ContinuousAt (fun v ↦ (canonicalMonicPolynomial s lam v).coeff j) w := by
  have hEq (v : ι → ℝ) :
      (canonicalMonicPolynomial s lam v).coeff j =
      (X ^ s : ℝ[X]).coeff j +
        ∑ i : Fin s, generalMonicCoefficients s lam v i * (X ^ (i : ℕ) : ℝ[X]).coeff j := by
    simp only [canonicalMonicPolynomial, generalMonicPolynomial, coeff_add,
      finsetSum_coeff, coeff_C_mul]
  simp_rw [hEq]
  apply continuousAt_const.add
  apply tendsto_finsetSum
  intro i hi
  exact (((continuous_apply i).continuousAt.comp
    (analyticAt_generalMonicCoefficients s lam hdet).continuousAt).mul continuousAt_const).tendsto

private theorem subsequence_closeness_iff {X : Type*} [MetricSpace X]
    {x y : ℕ → X} (hclose : Tendsto (fun n ↦ dist (y n) (x n)) atTop (𝓝 0))
    (φ : ℕ → ℕ) (hφ : StrictMono φ) (p : X) :
    Tendsto (x ∘ φ) atTop (𝓝 p) ↔ Tendsto (y ∘ φ) atTop (𝓝 p) := by
  constructor
  · intro hx
    exact tendsto_of_dist_zero hx (hclose.comp hφ.tendsto_atTop)
  · intro hy
    apply tendsto_of_dist_zero hy
    simpa only [Function.comp_def, dist_comm] using hclose.comp hφ.tendsto_atTop

theorem canonicalParityTransfer.{u} : CanonicalParityTransfer.{u} := by
  intro ι _ _ S s lam w v Pe Po hs hlam hlamPos hw hsum T mu T' E hOrbit hSupport hClose hPe hPo
  let x (n : ℕ) := w (2 * n)
  let y (n : ℕ) := E (v n)
  let K : Set (ι → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc 0 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hxK (n : ℕ) : x n ∈ K := by
    intro i _
    have hle := Finset.single_le_sum (fun j _ ↦ hw (2 * n) j) (Finset.mem_univ i)
    exact ⟨hw (2 * n) i, hle.trans_eq (hsum (2 * n))⟩
  have hReg (p : ι → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (hp : Tendsto (x ∘ φ) atTop (𝓝 p)) :
      SupportedWeightPhaseRegularity s lam p ∧ SupportedWeightPhaseRegularity s lam (T p) := by
    have hCoord (i : ι) : Tendsto (fun n ↦ x (φ n) i) atTop (𝓝 (p i)) :=
      tendsto_pi_nhds.mp hp i
    have hp_nonneg (i : ι) : 0 ≤ p i :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds (hCoord i) (fun n ↦ hw (2 * φ n) i)
    have hp_sum : (∑ i, p i) = 1 := by
      have hEnd : Tendsto (fun n ↦ ∑ i, x (φ n) i) atTop (𝓝 (∑ i, p i)) :=
        tendsto_finsetSum _ (fun i _ ↦ hCoord i)
      have hEq (n : ℕ) : (∑ i, x (φ n) i) = 1 := hsum (2 * φ n)
      simp only [hEq] at hEnd
      exact tendsto_nhds_unique hEnd tendsto_const_nhds
    obtain ⟨hE, hO⟩ := hSupport p φ hφ hp
    have h := supportedWeightReturnRegularity s lam p hs hlam hlamPos hp_nonneg hp_sum hE hO
    exact ⟨h.1, h.2.1⟩
  have hT (p : ι → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (hp : Tendsto (x ∘ φ) atTop (𝓝 p)) : ContinuousAt T p :=
    (hReg p φ hφ hp).1.map_analytic.continuousAt
  have hOdd := asymptoticCloseness_apply x y T K hK hxK hT hClose
  have hEqOdd (n : ℕ) : T (x n) = w (2 * n + 1) := (hOrbit (2 * n)).symm
  have hLift (n : ℕ) := canonicalZeroExtension S s lam (v n)
  have hLiftT (n : ℕ) : T (y n) = E (T' (v n)) := (hLift n).2.2.2.2.2.2.2.1
  have hLiftP (u : ↥S → ℝ) :
      canonicalMonicPolynomial s lam (E u) = canonicalMonicPolynomial s mu u :=
    (canonicalZeroExtension S s lam u).2.2.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro p φ hφ
    refine ⟨subsequence_closeness_iff hClose φ hφ p, ?_⟩
    simpa only [Function.comp_def, hEqOdd, hLiftT] using subsequence_closeness_iff hOdd φ hφ p
  · intro j
    let F (u : ι → ℝ) := (canonicalMonicPolynomial s lam u).coeff j
    have hF (p : ι → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
        (hp : Tendsto (x ∘ φ) atTop (𝓝 p)) : ContinuousAt F p :=
      canonicalPolynomialCoeff_continuousAt s lam p (hReg p φ hφ hp).1.det_pos.ne' j
    have h := tendsto_of_dist_zero (hPe j) (asymptoticCloseness_apply x y F K hK hxK hF hClose)
    simpa only [F, y, hLiftP] using h
  · intro j
    let F (u : ι → ℝ) := (canonicalMonicPolynomial s lam (T u)).coeff j
    have hF (p : ι → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
        (hp : Tendsto (x ∘ φ) atTop (𝓝 p)) : ContinuousAt F p := by
      exact (canonicalPolynomialCoeff_continuousAt s lam (T p)
        (hReg p φ hφ hp).2.det_pos.ne' j).comp (hT p φ hφ hp)
    have hPo' : Tendsto (fun n ↦ F (x n)) atTop (𝓝 (Po.coeff j)) := by
      simpa only [F, hEqOdd] using hPo j
    have h := tendsto_of_dist_zero hPo' (asymptoticCloseness_apply x y F K hK hxK hF hClose)
    change Tendsto (fun n ↦ (canonicalMonicPolynomial s lam (T (y n))).coeff j)
      atTop (𝓝 (Po.coeff j)) at h
    simpa only [hLiftT, hLiftP] using h

/-- Each canonical monic coefficient is continuous at an invertible Gram matrix. -/
theorem canonicalCoeffContinuousAt {ι : Type*} [Fintype ι]
    (s : ℕ) (lam w : ι → ℝ) (hdet : (finiteMomentGram s lam w).det ≠ 0) (j : ℕ) :
    ContinuousAt (fun v ↦ (canonicalMonicPolynomial s lam v).coeff j) w :=
  canonicalPolynomialCoeff_continuousAt s lam w hdet j

end RestartedCG
