module
public import Krylov.HermitianChart
public import Krylov.HermitianRegular
public import RestartedCG.FiniteProbabilityRestriction
public import RestartedCG.FiniteRestrictionDefect
public import RestartedCG.LipschitzExtensionNearCompact
public import RestartedCG.LocalCompactWeightShadow
public import RestartedCG.RestrictionCloseness

/-! # Geometric errors in the restriction to a spectral face

The finite probability and compact Lipschitz estimates in `compact_defect`
are adapted from `RestartedCG.canonicalRestrictionDefect`, with the
Hermitian minimum-residual map and its zero-extension identity.
-/
@[expose] public section
noncomputable section
open Filter Set RestartedCG ForsytheCG
open scoped BigOperators Topology
namespace ForsytheKrylov.Hermitian.Map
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

theorem compact_defect {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (p : ↥S) (s : ℕ) (lam : ι → ℝ) (w : ℕ → ι → ℝ)
    (K : Set (ι → ℝ)) (C θ : ℝ) (hC : 0 ≤ C) (hθ : 0 < θ) (hθ1 : θ < 1) :
    let T := Map.T s lam
    let mu := fun i : ↥S => lam i
    let T' := Map.T s mu
    let W := reconstructUnitWeights p
    let D := weightCoordinatesWithout p
    let G := D ∘ T' ∘ T' ∘ W
    let m := fun n => ∑ i ∈ S, w n i
    let r := fun n (i : S) => w n i / m n
    (∀ n i, 0 ≤ w n i) → (∀ n, (∑ i, w n i) = 1) → (∀ n, w (n+1)=T (T (w n))) →
    (∀ n, 0 < m n ∧ 1-m n ≤ C*θ^n) → IsCompact K →
    (∀ U, IsOpen U → K ⊆ U → ∀ᶠ n in atTop, w n ∈ U) →
    (∀ z ∈ K, ContDiffAt ℝ 1 (T ∘ T) z) →
    (∀ n, W (D (r n))=r n) ∧ ∃ (N : ℕ) (B : ℝ), 0 ≤ B ∧
      ∀ n, dist (G (D (r (N+n)))) (D (r (N+n+1))) ≤ B * θ^n := by
  intro T mu T' W D G m r hw hsum hOrbit hm hK hNear hR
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
  obtain ⟨U, L, F₀, hU, hKU, hLip, hEq⟩ :=
    lipschitzExtensionNearCompact (ι → ℝ) F K hK hR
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
  have hMonicLift (z : ↥S → ℝ) : T (E z) = E (T' z) := (zero_extension s S lam z).2.2.2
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


/-- An approximate orbit in the retained affine chart is followed by an
exact positive two-restart orbit with the same geometric error rate. -/
theorem exact_chart {ι : Type} [Fintype ι] [DecidableEq ι]
    (p : ι) [Nonempty {i : ι // i≠p}] (s : ℕ) (lam : ι → ℝ) (hn : ∀ i, lam i≠0)
    (u : ℕ → {i : ι // i≠p} → ℝ) (K : Set ({i : ι // i≠p} → ℝ)) (C θ : ℝ)
    (hC : 0 ≤ C) (hθ : 0 < θ) (hθ1 : θ < 1) :
    let W := reconstructUnitWeights p
    let D := weightCoordinatesWithout p
    let T := Map.T s lam
    let H := Map.H s lam
    let P := Map.P s lam
    let G := D ∘ T ∘ T ∘ W
    IsCompact K → (∀ U, IsOpen U → K ⊆ U → ∀ᶠ n in atTop, u n ∈ U) →
    (∀ a ∈ K, regular s lam (W a) ∧ regular s lam (T (W a)) ∧
      0 < H (W a) ∧ H (T (W a))=H (W a) ∧
      (∀ i, (P (W a) i*P (T (W a)) i)^2=(H (W a))^2) ∧
      (∀ i, W a i ≠ 0 → P (W a) i*P (T (W a)) i=H (W a))) →
    (∀ n i, 0 < W (u n) i) →
    (∀ i, Tendsto (fun n => W (u (n+1)) i/W (u n) i) atTop (𝓝 1)) →
    (∀ n, dist (G (u n)) (u (n+1)) ≤ C * θ^n) →
    ∃ (v : ℕ → ι → ℝ) (N : ℕ) (B : ℝ), 0 ≤ B ∧
      (∀ n, v (n+1)=T (T (v n))) ∧
      (∀ n, (∑ i, v n i)=1 ∧ (∑ i, T (v n) i)=1 ∧ 0 < H (v n) ∧ 0 < H (T (v n)) ∧
        ∀ i, 0 < v n i ∧ 0 < T (v n) i) ∧
      (∀ n, dist (v n) (W (u (N+n))) ≤ B*θ^n) := by
  intro W D T H P G hK hNear hdata hpos hrat hdef
  obtain ⟨hsum,_,hwd,hWa,_,k,hLip⟩ := finiteAffineWeightChart p
  let O := {v | 0 < H (W v) ∧ 0 < H (T (W v))}
  have hopen : K ⊆ interior O := by
    intro a ha
    obtain ⟨hd,hd',hh,he,_⟩ := hdata a ha
    have h0 : AnalyticAt ℝ (H ∘ W) a := (H_analytic hd).comp (hWa a)
    have h1 : AnalyticAt ℝ ((H ∘ T) ∘ W) a := ((H_analytic hd').comp (T_analytic hd hh.ne')).comp (hWa a)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [h0.continuousAt.eventually_const_lt hh,h1.continuousAt.eventually_const_lt (he ▸ hh)] with z hz hz'
    exact ⟨hz,hz'⟩
  have hreg (a) (ha : a ∈ K) : ContDiffAt ℝ 1 G a ∧ G a=a ∧ (fderiv ℝ G a-1)^3=0 := by
    obtain ⟨hd,hd',hh,he,habs,hcore⟩ := hdata a ha
    exact chart_cube p a hn hd hd' hh.ne' he habs hcore
  obtain ⟨z,N,B,hB,hclose,hweights,hin⟩ := localCompactWeightShadow ι {i : ι // i≠p}
    G W u K (interior O) k C θ hK isOpen_interior hopen hNear hreg hLip hsum hpos hrat hC hθ hθ1 hdef
  let v := fun n => W (G^[n] z)
  have ho n : 0 < H (v n) ∧ 0 < H (T (v n)) := (show (G^[n]) z ∈ O from interior_subset (hin n))
  have hv (n) : v (n+1)=T (T (v n)) := by
    change W (G^[n+1] z)=_
    rw [Function.iterate_succ_apply']
    exact hwd _ (T_sum (ho n).2.ne')
  refine ⟨v,N,(k:ℝ)*B,mul_nonneg (NNReal.coe_nonneg _) hB,hv,?_,?_⟩
  · intro n
    refine ⟨(hweights n).1,T_sum (ho n).1.ne',(ho n).1,(ho n).2,fun i => ⟨(hweights n).2 i,?_⟩⟩
    have hw := (hweights (n+1)).2 i
    change 0 < v (n+1) i at hw
    rw [hv n] at hw
    change 0 < T (v n) i * P (T (v n)) i ^2 / H (T (v n)) at hw
    exact pos_of_mul_pos_left ((div_pos_iff_of_pos_right (ho n).2).mp hw) (sq_nonneg _)
  · intro n
    apply (dist_pi_le_iff (mul_nonneg (mul_nonneg (NNReal.coe_nonneg _) hB) (pow_nonneg hθ.le _))).2
    intro i
    rw [mul_assoc]
    exact ((hLip i).dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left (hclose n) (NNReal.coe_nonneg _))
end ForsytheKrylov.Hermitian.Map
