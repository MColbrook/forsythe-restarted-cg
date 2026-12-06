module

public import RestartedCG.CanonicalSpectralRestrictionShadowStatement
public import RestartedCG.CanonicalRestrictionDefect
public import RestartedCG.CanonicalRetainedFaceShadow
public import RestartedCG.CanonicalLimitPhases
public import RestartedCG.CompactSequenceClusterSet
public import RestartedCG.RestrictionCloseness
public import RestartedCG.CanonicalZeroExtension
public import RestartedCG.FiniteAffineWeightChart

@[expose] public section


open Filter Set Polynomial ProofProject
open scoped BigOperators Topology

namespace RestartedCG

private theorem compactUnitBox {ι : Type*} [Fintype ι] :
    IsCompact (Set.pi (Set.univ : Set ι) (fun _ ↦ Set.Icc (0 : ℝ) 1)) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

private theorem probability_mem_unitBox {ι : Type*} [Fintype ι] (u : ι → ℝ)
    (hn : ∀ i, 0 ≤ u i) (hm : (∑ i, u i) = 1) :
    u ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) := by
  intro i _
  exact ⟨hn i, (Finset.single_le_sum (fun j _ ↦ hn j) (Finset.mem_univ i)).trans_eq hm⟩

private theorem tendsto_close_of_tendsto {E : Type*} [MetricSpace E]
    {f g : ℕ → E} {p : E} (hf : Tendsto f atTop (𝓝 p))
    (h : Tendsto (fun n ↦ dist (f n) (g n)) atTop (𝓝 0)) :
    Tendsto g atTop (𝓝 p) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hd := h.add (tendsto_iff_dist_tendsto_zero.mp hf)
  rw [zero_add] at hd
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hd
  rw [dist_comm (f n) (g n)]
  exact dist_triangle _ _ _

theorem canonicalSpectralRestrictionShadow : CanonicalSpectralRestrictionShadow := by
  intro ι _ _ S p s lam w Pe Po h C θ hNE T H P q mu T' m r hs hlam hlPos hh hC hθ hθ1 hw hSum
    hOrb hSupp hLimH hPe hPo hLevel hSQ hpQ hPos hRatio hm
  let ev (n : ℕ) := w (2 * n)
  let K := {z | MapClusterPt z atTop ev}
  let box : Set (ι → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc 0 1)
  have hBox : IsCompact box := compactUnitBox
  have hevBox (n : ℕ) : ev n ∈ box := probability_mem_unitBox _ (hw (2 * n)) (hSum (2 * n))
  obtain ⟨hK, _, _, hNear, hSub, _⟩ := compactSequenceClusterSet _ ev box hBox hevBox
  have hPhases (z) (hz : z ∈ K) :
      SupportedWeightPhaseRegularity s lam z ∧ SupportedWeightPhaseRegularity s lam (T z) ∧
        P z = Pe ∧ P (T z) = Po ∧ H z = h ∧ H (T z) = h := by
    obtain ⟨φ, hφ, hφz⟩ := (hSub z).1 hz
    have hZ := canonicalLimitPhases s lam w Pe Po h hs hlam hlPos hw hSum hOrb hSupp hLimH hPe hPo
      z φ hφ hφz
    exact ⟨hZ.1, hZ.2.1, hZ.2.2.2⟩
  have hData₀ (z) (hz : z ∈ K) : (finiteMomentGram s lam z).det ≠ 0 ∧
      (finiteMomentGram s lam (T z)).det ≠ 0 ∧ H z ≠ 0 ∧ H (T z) ≠ 0 := by
    obtain ⟨h0, h1, _⟩ := hPhases z hz
    exact ⟨h0.det_pos.ne', h1.det_pos.ne', h0.monic_energy_pos.ne', h1.monic_energy_pos.ne'⟩
  have hOrb₀ (n : ℕ) : ev (n + 1) = T (T (ev n)) := by
    change w (2 * (n + 1)) = T (T (w (2 * n)))
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, hOrb (2 * n + 1), hOrb (2 * n)]
  obtain ⟨hRec, N₀, B₀, hB₀, hDef⟩ :=
    canonicalRestrictionDefect S p s lam ev K C θ hC hθ hθ1
      (fun n ↦ hw (2 * n)) (fun n ↦ hSum (2 * n)) hOrb₀ hm hK hNear hData₀
  let W := reconstructUnitWeights p
  let D := weightCoordinatesWithout p
  let E := extendWeightsByZero S
  let G := D ∘ T' ∘ T' ∘ W
  let x (n : ℕ) := D (r (N₀ + n))
  let K' := {z | MapClusterPt z atTop x}
  have hPosFace (n : ℕ) (i : ↥S) : 0 < W (x n) i := by
    have hr₀ : W (x n) = r (N₀ + n) := hRec (N₀ + n)
    rw [hr₀]
    exact div_pos (hPos _ i i.property) (hm _).1
  obtain ⟨hWsum, _, _, hW, _, _⟩ := finiteAffineWeightChart p
  have hBox' : IsCompact (Set.pi Set.univ (fun _ : {i : ↥S // i ≠ p} ↦ Set.Icc (0 : ℝ) 1)) :=
    compactUnitBox
  have hxBox (n : ℕ) : x n ∈ Set.pi Set.univ (fun _ ↦ Set.Icc (0 : ℝ) 1) := by
    have hb := probability_mem_unitBox (W (x n)) (fun i ↦ (hPosFace n i).le) (hWsum (x n))
    intro i hi
    have hEq : W (x n) i.val = x n i := dif_neg i.property
    exact hEq ▸ hb i.val (Set.mem_univ _)
  obtain ⟨hK', _, _, hNear', hSub', _⟩ := compactSequenceClusterSet _ x _ hBox' hxBox
  have hRatio₀ (i : ↥S) : Tendsto (fun n ↦ r (n + 1) i / r n i) atTop (𝓝 1) :=
    restrictionRetainsRatioOne S ev C θ hC hθ.le hθ1
      (fun n ↦ hw (2 * n)) (fun n ↦ hSum (2 * n)) hm hPos hRatio i
  have hShift (N : ℕ) : Tendsto (fun n : ℕ ↦ N + n) atTop atTop := by
    simpa only [Nat.add_comm N] using tendsto_add_atTop_nat N
  have hRat (i : ↥S) : Tendsto (fun n ↦ W (x (n + 1)) i / W (x n) i) atTop (𝓝 1) := by
    have hRec₀ (n : ℕ) : W (x n) = r (N₀ + n) := hRec (N₀ + n)
    simp only [hRec₀, ← Nat.add_assoc]
    exact (hRatio₀ i).comp (hShift N₀)
  have hNormClose : Tendsto (fun n ↦ dist (E (r n)) (ev n)) atTop (𝓝 0) := by
    apply restrictionClosenessExtends S ev r C θ hC hθ.le hθ1
      (fun n ↦ hw (2 * n)) (fun n ↦ hSum (2 * n)) hm
    simpa only [r, m, ev, dist_self] using (tendsto_const_nhds (x := (0 : ℝ)))
  have hEc : Continuous E := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ S
    · simpa only [E, extendWeightsByZero, dif_pos hi] using
        (continuous_apply (⟨i, hi⟩ : ↥S) : Continuous fun v : ↥S → ℝ ↦ v ⟨i, hi⟩)
    · simpa only [E, extendWeightsByZero, dif_neg hi] using
        (continuous_const : Continuous fun _ : ↥S → ℝ ↦ (0 : ℝ))
  have hLift (u) (hu : u ∈ K') :
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (ev ∘ ψ) atTop (𝓝 (E (W u))) := by
    obtain ⟨φ, hφ, hLim⟩ := (hSub' u).1 hu
    let ψ (n : ℕ) := N₀ + φ n
    have hψ : StrictMono ψ := fun _ _ h ↦ Nat.add_lt_add_left (hφ h) N₀
    have hIn : Tendsto (fun n ↦ E (r (ψ n))) atTop (𝓝 (E (W u))) := by
      have h := (hEc.continuousAt.tendsto.comp ((hW u).continuousAt.tendsto.comp hLim))
      have he (n : ℕ) : W (x (φ n)) = r (ψ n) := hRec (N₀ + φ n)
      change Tendsto (fun n ↦ E (W (x (φ n)))) atTop (𝓝 (E (W u))) at h
      simpa only [he] using h
    exact ⟨ψ, hψ, tendsto_close_of_tendsto hIn (hNormClose.comp hψ.tendsto_atTop)⟩
  have hTlift (a : ↥S → ℝ) : T (E a) = E (T' a) := by
    obtain ⟨_, _, _, hP, _, hH, _, _, _⟩ := canonicalZeroExtension S s lam a
    funext i
    by_cases hi : i ∈ S
    · change E a i * (P (E a)).eval (lam i) ^ 2 / H (E a) = E (T' a) i
      simp only [P, H, E, hP, hH, extendWeightsByZero, dif_pos hi]
      rfl
    · simp [T, generalMonicSquaredWeightMap, E, extendWeightsByZero, hi]
  let J : Finset ↥S := Finset.univ.filter (fun i : ↥S ↦ q i = h)
  let pJ : ↥J := ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpQ⟩⟩
  have hData (u) (hu : u ∈ K') :
      (∀ i ∉ J, W u i = 0) ∧
      (finiteMomentGram s mu (W u)).det ≠ 0 ∧
      (finiteMomentGram s mu (T' (W u))).det ≠ 0 ∧
      0 < canonicalMonicEnergy s mu (W u) ∧
      canonicalMonicEnergy s mu (T' (W u)) = canonicalMonicEnergy s mu (W u) ∧
      (∀ i ∈ J, (canonicalMonicPolynomial s mu (W u)).eval (mu i) *
        (canonicalMonicPolynomial s mu (T' (W u))).eval (mu i) = canonicalMonicEnergy s mu (T' (W u))) ∧
      (∀ i ∉ J, ((canonicalMonicPolynomial s mu (W u)).eval (mu i) *
        (canonicalMonicPolynomial s mu (T' (W u))).eval (mu i)) ^ 2 =
        canonicalMonicEnergy s mu (W u) * canonicalMonicEnergy s mu (T' (W u))) := by
    obtain ⟨ψ, hψ, hLim⟩ := hLift u hu
    have hEven : E (W u) ∈ K := MapClusterPt.of_comp hψ.tendsto_atTop hLim.mapClusterPt
    obtain ⟨hEvenPhase, hOddPhase, hPE, hPO, hHE, hHO⟩ := hPhases _ hEven
    have hLevelU (i : ↥S) (hi : i ∉ J) : W u i = 0 := by
      have hiEq : E (W u) i = W u i := dif_pos i.property
      have hn : 0 ≤ E (W u) i :=
        le_of_tendsto_of_tendsto' tendsto_const_nhds (tendsto_pi_nhds.mp hLim i) (fun n ↦ hw _ _)
      by_contra hne
      have hPos' : 0 < E (W u) i := lt_of_le_of_ne hn (fun hz ↦ hne (hiEq.symm.trans hz.symm))
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hLevel _ ψ hψ hLim i hPos'⟩)
    obtain ⟨_, hg, _, hp, _, hh₀, _, _, _⟩ := canonicalZeroExtension S s lam (W u)
    obtain ⟨_, hg', _, hp', _, hh₁, _, _, _⟩ := canonicalZeroExtension S s lam (T' (W u))
    have hd₀ := hEvenPhase.det_pos.ne'
    have hd₁ := hOddPhase.det_pos.ne'
    rw [hTlift] at hd₁ hPO hHO
    have hCoreH₀ : canonicalMonicEnergy s mu (W u) = h := hh₀.symm.trans hHE
    have hCoreH₁ : canonicalMonicEnergy s mu (T' (W u)) = h := hh₁.symm.trans hHO
    have hCoreP₀ : canonicalMonicPolynomial s mu (W u) = Pe := hp.symm.trans hPE
    have hCoreP₁ : canonicalMonicPolynomial s mu (T' (W u)) = Po := hp'.symm.trans hPO
    refine ⟨hLevelU, hg ▸ hd₀, hg' ▸ hd₁, hCoreH₀ ▸ hh, hCoreH₁.trans hCoreH₀.symm, ?_, ?_⟩
    · intro i hi
      rw [hCoreP₀, hCoreP₁, hCoreH₁]
      exact (Finset.mem_filter.mp hi).2
    · intro i hi
      rw [hCoreP₀, hCoreP₁, hCoreH₀, hCoreH₁, ← pow_two]
      exact hSQ i i.property
  obtain ⟨v, N₁, B, hB, hVr, hVpos, hVclose⟩ :=
    canonicalRetainedFaceShadow J pJ s mu x K' B₀ θ hNE hK' hNear' hData
      hPosFace hRat hB₀ hθ hθ1 hDef
  let N := N₀ + N₁
  have hNearRestr (n : ℕ) : dist (v n) (r (N + n)) ≤ B * θ ^ n := by
    have he : W (x (N₁ + n)) = r (N + n) := by
      simpa only [Nat.add_assoc, N] using hRec (N₀ + (N₁ + n))
    have hh := hVclose n
    change dist (v n) (W (x (N₁ + n))) ≤ B * θ ^ n at hh
    rwa [he] at hh
  refine ⟨v, N, B, hB, hVr, hVpos, hNearRestr, ?_⟩
  have hClose' : Tendsto (fun n ↦ dist (v n) (r (N + n))) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ ↦ dist_nonneg) hNearRestr
    simpa only [mul_zero] using (tendsto_const_nhds (x := B)).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ1)
  have hm' (n : ℕ) : 0 < (∑ i ∈ S, ev (N + n) i) ∧
      1 - (∑ i ∈ S, ev (N + n) i) ≤ (C * θ ^ N) * θ ^ n := by
    simpa only [ev, m, pow_add, mul_assoc] using hm (N + n)
  exact restrictionClosenessExtends S (fun n ↦ ev (N + n)) v (C * θ ^ N) θ
    (mul_nonneg hC (pow_nonneg hθ.le N)) hθ.le hθ1 (fun n ↦ hw _) (fun n ↦ hSum _)
    hm' hClose'

end RestartedCG
