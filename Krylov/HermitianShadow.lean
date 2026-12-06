module
public import Krylov.HermitianFaceRestriction
public import Krylov.HermitianFace
public import RestartedCG.CompactSequenceClusterSet
public import RestartedCG.CanonicalSpectralRestrictionShadow

/-! # Exact tracking after geometrically decaying residual weights are omitted

The passage between full and restricted cluster sets uses the finite
affine weight chart and the restriction estimates of the Forsythe
verification. The return derivative and the analytic map here are for
the minimum residual problem.
-/
@[expose] public section
noncomputable section
open Filter Set Polynomial RestartedCG
open scoped BigOperators Topology
namespace ForsytheKrylov.Hermitian.Map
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

theorem shadow_given_mass {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι)
    (p : ↥S) [Nonempty {i : ↥S // i≠p}] (s : ℕ) (lam : ι → ℝ) (hn : ∀ i, lam i≠0)
    (ev : ℕ → ι → ℝ) (C θ : ℝ) (hC : 0 ≤ C) (hθ : 0 < θ) (hθ1 : θ < 1) :
    let mu := fun i : ↥S => lam i
    let T := Map.T s lam
    let T' := Map.T s mu
    let m := fun n => ∑ i ∈ S, ev n i
    let r := fun n (i : S) => ev n i / m n
    (∀ n i, 0 ≤ ev n i) → (∀ n, (∑ i, ev n i)=1) → (∀ n, ev (n+1)=T (T (ev n))) →
    (∀ n, 0 < m n ∧ 1-m n ≤ C*θ^n) →
    (∀ n i, i∈S → 0<ev n i) → (∀ i∈S, Tendsto (fun n => ev (n+1) i/ev n i) atTop (𝓝 1)) →
    (∀ a ∈ closure (range ev), ContDiffAt ℝ 1 (T ∘ T) a) →
    (∀ (a : ι → ℝ) (φ : ℕ → ℕ), StrictMono φ → Tendsto (ev ∘ φ) atTop (𝓝 a) →
      regular s lam a ∧ regular s lam (T a) ∧ 0 < H s lam a ∧ H s lam (T a)=H s lam a ∧
      (∀ i ∈ S, (P s lam a i*P s lam (T a) i)^2=(H s lam a)^2) ∧
      (∀ i ∈ S, a i ≠ 0 → P s lam a i*P s lam (T a) i=H s lam a)) →
    ∃ (v : ℕ → ↥S → ℝ) (N : ℕ) (B : ℝ), 0 ≤ B ∧
      (∀ n, v (n+1)=T' (T' (v n))) ∧
      (∀ n, (∑ i, v n i)=1 ∧ (∑ i, T' (v n) i)=1 ∧ 0 < H s mu (v n) ∧ 0 < H s mu (T' (v n)) ∧
        ∀ i, 0 < v n i ∧ 0 < T' (v n) i) ∧
      (∀ n, dist (v n) (r (N+n)) ≤ B*θ^n) ∧
      Tendsto (fun n => dist (extendWeightsByZero S (v n)) (ev (N+n))) atTop (𝓝 0) := by
  intro mu T T' m r hw hSum hOrbit hm hPos hRatio hR hPhases
  let K := closure (range ev)
  have hbox : K ⊆ Icc (0 : ι → ℝ) 1 := by
    apply closure_minimal _ isClosed_Icc
    rintro _ ⟨n,rfl⟩
    exact ⟨hw n,fun i => (Finset.single_le_sum (fun j _ => hw n j) (Finset.mem_univ i)).trans_eq (hSum n)⟩
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset isClosed_closure hbox
  have hNear (U) (_ : IsOpen U) (hKU : K ⊆ U) : ∀ᶠ n in atTop, ev n ∈ U :=
    Eventually.of_forall fun n => hKU (subset_closure (mem_range_self n))
  obtain ⟨hRec,N₀,B₀,hB₀,hDef⟩ := compact_defect S p s lam ev K C θ hC hθ hθ1
    hw hSum hOrbit hm hK hNear hR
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
      (fun n ↦ hw n) (fun n ↦ hSum n) hm hPos hRatio i
  have hShift (N : ℕ) : Tendsto (fun n : ℕ ↦ N + n) atTop atTop := by
    simpa only [Nat.add_comm N] using tendsto_add_atTop_nat N
  have hRat (i : ↥S) : Tendsto (fun n ↦ W (x (n + 1)) i / W (x n) i) atTop (𝓝 1) := by
    have hRec₀ (n : ℕ) : W (x n) = r (N₀ + n) := hRec (N₀ + n)
    simp only [hRec₀, ← Nat.add_assoc]
    exact (hRatio₀ i).comp (hShift N₀)
  have hNormClose : Tendsto (fun n ↦ dist (E (r n)) (ev n)) atTop (𝓝 0) := by
    apply restrictionClosenessExtends S ev r C θ hC hθ.le hθ1
      (fun n ↦ hw n) (fun n ↦ hSum n) hm
    simpa only [r, m, dist_self] using (tendsto_const_nhds (x := (0 : ℝ)))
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
  have hData (a) (ha : a ∈ K') : regular s mu (W a) ∧ regular s mu (T' (W a)) ∧
      0 < H s mu (W a) ∧ H s mu (T' (W a))=H s mu (W a) ∧
      (∀ i, (P s mu (W a) i*P s mu (T' (W a)) i)^2=(H s mu (W a))^2) ∧
      (∀ i, W a i ≠ 0 → P s mu (W a) i*P s mu (T' (W a)) i=H s mu (W a)) := by
    obtain ⟨φ,hφ,ht⟩ := hLift a ha
    obtain ⟨hd,hd',hh,he,habs,hplus⟩ := hPhases _ φ hφ ht
    obtain ⟨hr,hp,hH,hT⟩ := zero_extension s S lam (W a)
    obtain ⟨hr',hp',hH',_⟩ := zero_extension s S lam (T' (W a))
    change T (E (W a))=E (T' (W a)) at hT
    rw [hT] at hd' he habs hplus
    refine ⟨hr.mp hd,hr'.mp hd',hH ▸ hh,hH'.symm.trans (he.trans hH),?_,?_⟩
    · intro i
      rw [←hp i,←hp' i,←hH]
      exact habs i i.property
    · intro i hi
      rw [←hp i,←hp' i,←hH]
      exact hplus i i.property (by simpa [E,extendWeightsByZero,i.property] using hi)
  obtain ⟨v,N₁,B,hB,hVr,hVpos,hVclose⟩ := exact_chart p s mu (fun i => hn i) x K' B₀ θ hB₀ hθ hθ1
    hK' hNear' hData hPosFace hRat hDef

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
    simpa only [m, pow_add, mul_assoc] using hm (N + n)
  exact restrictionClosenessExtends S (fun n ↦ ev (N + n)) v (C * θ ^ N) θ
    (mul_nonneg hC (pow_nonneg hθ.le N)) hθ.le hθ1 (fun n ↦ hw _) (fun n ↦ hSum _)
    hm' hClose'

end ForsytheKrylov.Hermitian.Map
