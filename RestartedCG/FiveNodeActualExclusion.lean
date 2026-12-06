module

public import RestartedCG.FiveNodeActualExclusionStatement
public import RestartedCG.FiniteDualPointwiseCommonSubsequenceLimits
public import RestartedCG.FiniteOrthogonalSimpleRealRoots
public import RestartedCG.FiveNodeDualLimitInterval
public import RestartedCG.FiveNodeTestInterval
public import RestartedCG.FiveNodeUniformLogSign
public import RestartedCG.FiveNodePotentialExclusion

@[expose] public section


open Polynomial Filter Set Finset
open scoped Topology

namespace RestartedCG

set_option maxHeartbeats 1200000 in
theorem fiveNodeActualExclusion : FiveNodeActualExclusion := by
  classical
  intro J A α l u g h M β Pe Po P K w ν H X D DX Q q d hJA hJ hl hu hg hh hM huβ hβα hA
    hFactor hQA hPeα hPoα hEndpoint hPdeg hPedeg hPodeg hPe hPo hqConv hHlim hH hErr hK hW hν hOrth
    hDualW hDualν hStepW hStepK hStepν hWA φ v hφ hV
  have hX : X.card = J.card + A.card := Finset.card_union_of_disjoint hJA
  have hdX : d < X.card := by dsimp only [d]; omega
  have hd : 0 < d := Nat.succ_pos _
  have hXne : X.Nonempty := nonempty_of_mem (mem_union_left A hl)
  have hJQ (x : ℝ) (hx : x ∈ J) : Q.eval x = h := by
    have hD : D.eval x = 0 := Lagrange.eval_nodal_at_node (v := id) hx
    have he := congrArg (eval x) hFactor
    change (Q - C h).eval x = (D * (Polynomial.X - C α)).eval x at he
    have h0 : (D * (Polynomial.X - C α)).eval x = 0 := by rw [eval_mul, hD, zero_mul]
    rw [eval_sub, eval_C, h0] at he
    exact sub_eq_zero.mp he
  have hQα : Q.eval α = h := by
    have he := congrArg (eval α) hFactor
    change (Q - C h).eval α = (D * (Polynomial.X - C α)).eval α at he
    have h0 : (D * (Polynomial.X - C α)).eval α = 0 := by
      rw [eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero]
    rw [eval_sub, eval_C, h0] at he
    exact sub_eq_zero.mp he
  have hQn (x : ℝ) (hx : x ∈ insert α J) : Q.eval x = h := by
    rcases mem_insert.mp hx with rfl | hx
    · exact hQα
    · exact hJQ _ hx
  have hQ' (ha : α ∈ J) : Q.derivative.eval α = 0 := by
    have he := congrArg (fun p : ℝ[X] ↦ p.derivative.eval α) hFactor
    change (Q - C h).derivative.eval α = (D * (Polynomial.X - C α)).derivative.eval α at he
    have hD : D.eval α = 0 := Lagrange.eval_nodal_at_node (v := id) ha
    simpa only [derivative_sub, derivative_C, sub_zero, derivative_mul, derivative_X,
      eval_add, eval_mul, eval_one, eval_sub, eval_X, eval_C, sub_self, mul_zero, zero_mul, zero_add, hD] using he
  have hDg : 0 ≤ D.eval g := by
    have he := congrArg (eval g) hFactor
    change (Q - C h).eval g = (D * (Polynomial.X - C α)).eval g at he
    rw [eval_sub, eval_C, hQA g hg, eval_mul, eval_sub, eval_X, eval_C] at he
    have hng : g - α < 0 := sub_neg.mpr ((hA g hg).trans_lt hβα)
    have hp : D.eval g * (g-α) < 0 := by rw [← he]; linarith
    exact (pos_of_mul_neg_left hp hng.le).le
  have hRaw := finiteDualPointwiseCommonSubsequenceLimits J A 1 id w P K Pe Po H h hJA
    (by omega) Function.injective_id.injOn hh (fun n ↦ (hH n).1.ne') hK
    (fun n x hx ↦ ⟨(hW n x hx).1.le, (hW n x hx).2⟩) hDualW hStepW hHlim
    (fun x _ ↦ tendsto_eval_of_tendsto_coefficient 3 _ _ _ x (fun n ↦ hPdeg _) hPedeg hPe tendsto_const_nhds)
    (fun x _ ↦ tendsto_eval_of_tendsto_coefficient 3 _ _ _ x (fun n ↦ hPdeg _) hPodeg hPo tendsto_const_nhds)
    hWA (fun x hx ↦ by simpa only [Q, eval_mul, id_eq] using hJQ x hx)
  have hLoc (R : ℝ[X]) (v' : ℝ → ℝ) (b : ℕ)
      (hv : ∀ i, 0 ≤ v' i) (hR : IsMonicOfDegree R 1)
      (hrec : ∀ x ∈ J, v' x * (if b = 0 then Pe else Po).eval x =
        h * R.eval x / D.derivative.eval x) :
      ∀ z, (Lagrange.nodal A id * R).IsRoot z → z ≤ β := by
    have hsign := hEndpoint (decide (b = 0))
    have hs : (if b = 0 then Pe else Po).eval l * D.derivative.eval l ≤ 0 ∧
        0 ≤ (if b = 0 then Pe else Po).eval u * D.derivative.eval u := by simpa using hsign
    obtain ⟨θ, hθ, hp, hbound⟩ := fiveNodeDualLimitIntervalOnFiniteSets J A id l u v' _ R h β
      Function.injective_id.injOn hl hu hh hR hv hrec hs.1 hs.2 huβ hA
    exact hbound
  have hDeg (R : ℝ[X]) (hR : IsMonicOfDegree R 1) : (Lagrange.nodal A id * R).natDegree = d := by
    rw [natDegree_mul (Lagrange.nodal_ne_zero (s := A) (v := id)) hR.monic.ne_zero,
      Lagrange.natDegree_nodal, hR.natDegree_eq]
  have hCommon (ψ : ℕ → ℕ) (hψ : StrictMono ψ) : ∃ (ζ : ℕ → ℕ) (R : ℝ[X]),
      StrictMono ζ ∧ R.natDegree ≤ d ∧ (∀ z, R.IsRoot z → z ≤ β) ∧
      tendstoPolynomialCoefficients (fun n ↦ K (ψ (ζ n))) R ∧
      tendstoPolynomialCoefficients (fun n ↦ K (ψ (ζ n)+1)) R := by
    obtain ⟨ζ, v', R, b, hζ, _, _, _, hv, hR, hCoeff, hNext, hRec⟩ := hRaw ψ hψ
    exact ⟨ζ, Lagrange.nodal A id * R, hζ, (hDeg R hR).le, hLoc R v' b hv hR hRec, hCoeff, hNext⟩
  have hReal (n : ℕ) := finiteOrthogonalSimpleRealRoots X (ν n) (K n) d (hK n) hdX (hν n) (hOrth n)
  have hUpper (n : ℕ) (x : ℝ) (hx : (K n).IsRoot x) : x ≤ X.max' hXne := by
    obtain ⟨S, _, _, hroots, hInside, _⟩ := hReal n
    obtain ⟨a, ha, b, hb, hab⟩ := hInside x ((hroots x).mp hx)
    exact hab.2.le.trans (Finset.le_max' X b hb)
  obtain ⟨r₀, hr₀, hTest⟩ := fiveNodeTestInterval 3 d α β (X.max' hXne) P K Pe Po
    hβα hPeα hPoα hPdeg hPedeg hPodeg hPe hPo (fun n ↦ (hK n).natDegree_eq.le) hUpper
    (fun ψ hψ ↦ by
      obtain ⟨ζ, R, hζ, hR, hRoots, hCoeff, _⟩ := hCommon ψ hψ
      exact ⟨ζ, R, hζ, hR, hCoeff, hRoots⟩)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hTest
  have hQpos : ∀ᶠ z in 𝓝 α, 0 < Q.eval z :=
    ((Q.hasDerivAt α).continuousAt.tendsto : Tendsto Q.eval (𝓝 α) (𝓝 (Q.eval α))).eventually_const_lt
      (hQα ▸ hh)
  obtain ⟨r₁, hr₁, hQr⟩ := Metric.mem_nhds_iff.mp hQpos
  let r := min (α-β) (min r₀ r₁)
  have hr : 0 < r := lt_min (sub_pos.mpr hβα) (lt_min hr₀ hr₁)
  have hr₀' : r ≤ r₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hr₁' : r ≤ r₁ := (min_le_right _ _).trans (min_le_right _ _)
  have hRight (z : ℝ) (hz : z ∈ Metric.ball α r) : β < z := by
    have hl := (abs_lt.mp (show |z-α| < r from hz)).1
    have hr' : r ≤ α-β := min_le_left _ _
    linarith only [hl, hr']
  let U := Metric.ball α r \ (X : Set ℝ)
  have hU (z : ℝ) (hz : z ∈ U) : z ∉ X ∧ Q.eval z > 0 ∧ 0 < DX.eval z * D.eval z := by
    have hApos : 0 < (Lagrange.nodal A id).eval z := by
      rw [Lagrange.eval_nodal]
      exact Finset.prod_pos fun x hx ↦ sub_pos.mpr ((hA x hx).trans_lt (hRight z hz.1))
    have hDne : D.eval z ≠ 0 := Lagrange.eval_nodal_not_at_node
      (fun x hx he ↦ hz.2 (he ▸ mem_union_left A hx))
    have hDcomp : DX.eval z = D.eval z * (Lagrange.nodal A id).eval z := by
      simp only [DX, D, X, Lagrange.eval_nodal, Finset.prod_union hJA]
    refine ⟨hz.2, hQr (Metric.ball_subset_ball hr₁' hz.1), ?_⟩
    rw [hDcomp, mul_right_comm]
    exact mul_pos (mul_self_pos.mpr hDne) hApos
  have hQdeg : Q.natDegree ≤ 6 := (show Q.natDegree ≤ Pe.natDegree + Po.natDegree from natDegree_mul_le).trans (by omega)
  have hqdeg (n : ℕ) : (q n).natDegree ≤ 6 := (show (q n).natDegree ≤ (P n).natDegree + (P (n+1)).natDegree from natDegree_mul_le).trans (by
    have h0 := hPdeg n; have h1 := hPdeg (n+1); omega)
  have hqEval (z : ℝ) : Tendsto (fun k ↦ (q k).eval z) atTop (𝓝 (Q.eval z)) :=
    tendsto_eval_of_tendsto_coefficient 6 q Q _ z hqdeg hQdeg hqConv tendsto_const_nhds
  have hSplits (n : ℕ) : IsMonicOfDegree (K n) d ∧ (K n).Splits ∧ (K n).roots.Nodup := by
    obtain ⟨S, hS, hfac, _, _, _⟩ := hReal n
    refine ⟨hK n, ?_, ?_⟩
    · rw [hfac]
      exact Splits.prod fun x _ ↦ Splits.X_sub_C x
    · rw [hfac, roots_prod_X_sub_C]
      exact S.nodup
  have hPdegree (n : ℕ) : (P n).degree < X.card :=
    (degree_le_of_natDegree_le (hPdeg n)).trans_lt (by exact_mod_cast (show 3 < X.card by omega))
  have hLog := ForsytheCG.fiveNodeUniformLogSign X J U P K ν H Q h d N hd hh hHlim (fun n ↦ (hH n).1)
    hPdegree hSplits (fun n x hx ↦ (hν n x hx).le) hOrth hDualν hStepν hU
    (fun n hn z hz ↦ hN n hn z (Metric.ball_subset_ball hr₀' hz.1))
    (fun z _ ↦ by simpa only [q, eval_mul] using hqEval z) (fun ψ hψ ↦ by
      obtain ⟨ζ, R, hζ, hR, hRoots, hCoeff, hNext⟩ := hCommon ψ hψ
      exact ⟨ζ, R, hζ, hR, fun z hz he ↦ (hRight z hz.1).not_ge (hRoots z he), hCoeff, hNext⟩)
  have hNZq : ∀ᶠ n in atTop, ∀ x ∈ insert g (insert α J), (q n).eval x ≠ 0 := by
    apply (eventually_all_finset _).mpr
    intro x hx
    have hQx : Q.eval x ≠ 0 := by
      rcases mem_insert.mp hx with he | hx
      · rw [he, hQA g hg]; exact neg_ne_zero.mpr hh.ne'
      · rw [hQn x hx]; exact hh.ne'
    exact (hqEval x).eventually (isClosed_singleton.isOpen_compl.mem_nhds hQx)
  have hNZ : ∀ᶠ n in atTop, ∀ x ∈ insert g (insert α J), (q n).eval x ≠ 0 ∧ (K n).eval x ≠ 0 := by
    filter_upwards [hNZq, eventually_ge_atTop N] with k hk hN' x hx
    refine ⟨hk x hx, ?_⟩
    by_cases hαx : x = α
    · subst x
      exact fun he ↦ (lt_irrefl α) ((hN k hN' α (Metric.mem_ball_self hr₀)).2 α he)
    · have hxX : x ∈ X := by
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_union_right J hg
        · exact mem_union_left A ((mem_insert.mp hx).resolve_left hαx)
      have hp : (P k).eval x ≠ 0 := fun he ↦ hk x hx (by simp [q, he])
      intro hzero
      have he := hDualW k x hxX
      rw [hzero, mul_zero, zero_div] at he
      exact (mul_ne_zero (hW k x hxX).1.ne' hp) he
  have hLog' : ∀ᶠ k in atTop, ∀ z ∈ Metric.ball α r, z ∉ X →
      Q.eval z ≠ 0 ∧ (q k).eval z ≠ 0 ∧ (K k).eval z ≠ 0 ∧ (K (k+1)).eval z ≠ 0 ∧
      Real.log (h * ((q k).eval z * (K k).eval z / (H (k+1) * (K (k+1)).eval z)) / Q.eval z) / D.eval z ≤ 0 := by
    filter_upwards [eventually_ge_atTop N] with k hk z hz hzX
    obtain ⟨hneg, hroots⟩ := hN k hk z (Metric.ball_subset_ball hr₀' hz)
    obtain ⟨hneg', hroots'⟩ := hN (k+1) (by omega) z (Metric.ball_subset_ball hr₀' hz)
    refine ⟨(hU z ⟨hz, hzX⟩).2.1.ne', ?_, fun he ↦ (lt_irrefl z) (hroots z he),
      fun he ↦ (lt_irrefl z) (hroots' z he), ?_⟩
    · rw [show (q k).eval z = (P k).eval z * (P (k+1)).eval z from eval_mul]
      exact mul_ne_zero hneg.ne hneg'.ne
    · simpa only [ForsytheCG.fiveNodeReturnRatio, q, eval_mul, D] using hLog k hk z ⟨hz, hzX⟩
  obtain ⟨ψ, v', R, b, hψ, _, _, hCv, hv, hR, hCoeff, _, hRec⟩ := hRaw φ hφ
  have hθ := hLoc R v' b hv hR hRec
  let Klim := Lagrange.nodal A id * R
  have hgRoot : Klim.IsRoot g := by
    change (Lagrange.nodal A id * R).eval g = 0
    rw [eval_mul, show (Lagrange.nodal A id).eval g = 0 from Lagrange.eval_nodal_at_node (v := id) hg, zero_mul]
  have hnonroot (x : ℝ) (hx : x ∈ insert α J) : Klim.eval x ≠ 0 := by
    rcases mem_insert.mp hx with he | hx
    · rw [he]
      exact fun he ↦ hβα.not_ge (hθ α he)
    · have hV' : 0 < v' x := by
        have he := tendsto_nhds_unique (hCv x (mem_union_left A hx)) ((hV x hx).1.comp hψ.tendsto_atTop)
        exact he ▸ (hV x hx).2
      have hp : (if b = 0 then Pe else Po).eval x ≠ 0 := by
        have he : Pe.eval x * Po.eval x = h := by simpa only [Q, eval_mul] using hJQ x hx
        by_cases hb : b = 0
        · rw [if_pos hb]
          exact (mul_ne_zero_iff.mp (he ▸ hh.ne')).1
        · rw [if_neg hb]
          exact (mul_ne_zero_iff.mp (he ▸ hh.ne')).2
      have hR' : R.eval x ≠ 0 := fun hz ↦ by
        have he := hRec x hx
        simp only [id_eq] at he
        rw [hz, mul_zero, zero_div] at he
        exact (mul_ne_zero hV'.ne' hp) he
      have hA' : (Lagrange.nodal A id).eval x ≠ 0 := Lagrange.eval_nodal_not_at_node
        (fun y hy he ↦ Finset.disjoint_left.mp hJA hx (he ▸ hy))
      simpa only [Klim, eval_mul] using mul_ne_zero hA' hR'
  exact fiveNodePotentialExclusion X J α g h M r Q q K H hJ hh hM hr hDg (hQA g hg) hQn hQ' hHlim
    (hErr.mono fun k hk ↦ ⟨(hH k).1, (hH k).2, hk⟩) hNZ
    (Eventually.of_forall fun n x hx ↦ hStepK n x (by
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_union_right J hg
      · exact mem_union_left A hx)) hLog' (fun n ↦ (hK n).natDegree_eq.le.trans hdX.le)
    (φ ∘ ψ) Klim (hφ.comp hψ) ((hDeg R hR).le.trans hdX.le) hCoeff hgRoot hnonroot

end RestartedCG
