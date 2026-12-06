module

public import RestartedCG.CanonicalRestrictionDefectStatement
public import RestartedCG.CanonicalZeroExtension
public import RestartedCG.FiniteAffineWeightChart
public import RestartedCG.FiniteRestrictionDefect
public import RestartedCG.FiniteProbabilityRestriction
public import RestartedCG.LipschitzExtensionNearCompact

@[expose] public section


open Filter Set Polynomial ProofProject ForsytheCG
open scoped BigOperators Topology

namespace RestartedCG

private theorem dist_le_weightDistance {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    dist f g ≤ weightDistance f g := by
  apply (dist_pi_le_iff (Finset.sum_nonneg (fun i _ ↦ abs_nonneg (f i - g i)))).2
  intro i
  rw [Real.dist_eq]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (f j - g j)) (Finset.mem_univ i)

private theorem weightDistance_le_card_mul_dist {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    weightDistance f g ≤ (Fintype.card ι : ℝ) * dist f g := by
  calc
    _ ≤ ∑ i : ι, dist f g := Finset.sum_le_sum fun i _ ↦ by
      rw [← Real.dist_eq]
      exact dist_le_pi_dist _ _ i
    _ = _ := by simp

theorem canonicalRestrictionDefect.{u} : CanonicalRestrictionDefect.{u} := by
  intro ι _ _ S p s lam w K C θ hC hθ hθ1 T H mu T' W D G m r hw hsum hOrbit hm hK hNear hR
  let E := extendWeightsByZero S
  let F := T ∘ T
  let a (n : ℕ) (i : ι) := if i ∈ S then w n i / m n else 0
  have hE (n : ℕ) : E (r n) = a n := by
    funext i
    by_cases hi : i ∈ S <;> simp [E, extendWeightsByZero, r, a, hi]
  have hNorm (n : ℕ) := finiteProbabilityRestriction ι S (w n) (hw n) (hsum n) (hm n).1
  obtain ⟨_, _, hWD, _, _, _⟩ := finiteAffineWeightChart p
  have hRec (n : ℕ) : W (D (r n)) = r n := by
    apply hWD
    have he := (canonicalZeroExtension S s lam (r n)).1 (fun _ ↦ (1 : ℝ))
    simp only [mul_one] at he
    have ha : (∑ i, a n i) = 1 := (hNorm n).2.1
    change (∑ i, E (r n) i) = ∑ i : ↥S, r n i at he
    rw [← he, hE, ha]
  refine ⟨hRec, ?_⟩
  have hReg (z : ι → ℝ) (hz : z ∈ K) : ContDiffAt ℝ 1 F z := by
    obtain ⟨hd₀, hd₁, hH₀, hH₁⟩ := hR z hz
    have hT : AnalyticAt ℝ T z := analyticAt_generalMonicSquaredWeightMap s lam hd₀ hH₀
    have hT' : AnalyticAt ℝ T (T z) := analyticAt_generalMonicSquaredWeightMap s lam hd₁ hH₁
    exact (hT'.comp hT).contDiffAt
  obtain ⟨U, L, F₀, hU, hKU, hLip, hEq⟩ :=
    lipschitzExtensionNearCompact (ι → ℝ) F K hK hReg
  obtain ⟨Q, hQ, hKQ, hQU⟩ := exists_compact_between hK hU hKU
  obtain ⟨δ, hδ, hδU⟩ := hQ.exists_thickening_subset_open hU hQU
  have hOmit (n : ℕ) : weightDistance (w n) (a n) ≤ (2 * C) * θ ^ n := by
    have hExact : weightDistance (w n) (a n) = 2 * (1 - m n) := (hNorm n).2.2.2
    rw [hExact, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hm n).2 (by norm_num)
  have hDecay : Tendsto (fun n : ℕ ↦ (2 * C) * θ ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := 2 * C)).mul (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hNear (interior Q) isOpen_interior hKQ).and (hDecay.eventually_lt_const hδ))
  let b (n : ℕ) := w (N + n)
  let C' := C * θ ^ N
  let L' := (Fintype.card ι : ℝ) * (L : ℝ)
  have hL' : 0 ≤ L' := mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)
  have hC' : 0 ≤ C' := mul_nonneg hC (pow_nonneg hθ.le _)
  have hComp (n : ℕ) : weightDistance (F (b n)) (F (a (N + n))) ≤
      L' * weightDistance (b n) (a (N + n)) := by
    obtain ⟨hx, hxδ⟩ := hN (N + n) (Nat.le_add_right N n)
    have hbQ : b n ∈ Q := interior_subset hx
    have haU : a (N + n) ∈ U := by
      apply hδU
      refine Metric.mem_thickening_iff.mpr ⟨b n, hbQ, ?_⟩
      rw [dist_comm]
      exact ((dist_le_weightDistance _ _).trans (hOmit (N + n))).trans_lt hxδ
    rw [hEq (hQU hbQ), hEq haU]
    calc
      _ ≤ (Fintype.card ι : ℝ) * dist (F₀ (b n)) (F₀ (a (N + n))) :=
        weightDistance_le_card_mul_dist _ _
      _ ≤ (Fintype.card ι : ℝ) * ((L : ℝ) * dist (b n) (a (N + n))) :=
        mul_le_mul_of_nonneg_left (hLip.dist_le_mul _ _) (Nat.cast_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (dist_le_weightDistance _ _) hL'
  have hm' (n : ℕ) : 0 < (∑ i ∈ S, b n i) ∧ 1 - (∑ i ∈ S, b n i) ≤ C' * θ ^ n := by
    simpa only [b, m, C', pow_add, mul_assoc] using hm (N + n)
  have hOrbit' (n : ℕ) : b (n + 1) = F (b n) := by
    simpa only [b, F, Function.comp_def, Nat.add_assoc] using hOrbit (N + n)
  have hDef (n : ℕ) : weightDistance (F (a (N + n))) (a (N + n + 1)) ≤
      (2 * C' * (L' + θ)) * θ ^ n := by
    have hd := finiteRestrictionDefect ι S F b C' L' θ hC' hL' hθ.le
      (fun n ↦ hw (N + n)) (fun n ↦ hsum (N + n)) hOrbit' hm' hComp
    simpa only [b, a, m, Nat.add_assoc] using hd.2.2.2 n
  have hMonicLift (z : ↥S → ℝ) : T (E z) = E (T' z) := by
    obtain ⟨_, _, _, hP, _, hH, _, _, _⟩ := canonicalZeroExtension S s lam z
    funext i
    by_cases hi : i ∈ S
    · change E z i * (canonicalMonicPolynomial s lam (E z)).eval (lam i) ^ 2 / H (E z) = E (T' z) i
      simp only [E, H, extendWeightsByZero, hP, hH, dif_pos hi]
      rfl
    · simp [T, generalMonicSquaredWeightMap, E, extendWeightsByZero, hi]
  refine ⟨N, 2 * C' * (L' + θ), mul_nonneg (mul_nonneg (by norm_num) hC')
    (add_nonneg hL' hθ.le), fun n ↦ ?_⟩
  have hLift (j : ℕ) : E (T' (T' (r j))) = F (a j) := by
    change E (T' (T' (r j))) = T (T (a j))
    rw [← hE, hMonicLift, hMonicLift]
  have hG (j : ℕ) : G (D (r j)) = D (T' (T' (r j))) := by
    change D (T' (T' (W (D (r j))))) = _
    rw [hRec]
  rw [hG]
  refine le_trans ?_ (hDef n)
  apply (dist_pi_le_iff (Finset.sum_nonneg (fun i _ ↦ abs_nonneg _))).2
  intro i
  have h1 := congrFun (hLift (N + n)) (i.val.val)
  have h2 := congrFun (hE (N + n + 1)) (i.val.val)
  simp only [E, extendWeightsByZero, dif_pos i.val.property] at h1 h2
  change dist (T' (T' (r (N + n))) i.val) (r (N + n + 1) i.val) ≤ _
  rw [h1, h2, Real.dist_eq]
  exact Finset.single_le_sum (fun j _ ↦ abs_nonneg (F (a (N + n)) j - a (N + n + 1) j))
    (Finset.mem_univ i.val.val)

end RestartedCG
