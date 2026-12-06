module

public import RestartedCG.FiveNodePotentialExclusionStatement
public import RestartedCG.FiveNodePotentialError
public import RestartedCG.FiveNodeTestInterval
public import RestartedCG.FiveNodeHermite
public import RestartedCG.FiveNodePotential

@[expose] public section


open Polynomial Filter Set
open scoped Topology

namespace RestartedCG

theorem fiveNodePotentialExclusion : FiveNodePotentialExclusion := by
  classical
  intro X J α g h M r Q q K H D hJ hh hM hr hDg hQg hQn hQ' hHlim hC hNonzero hTrans hSign hKdeg
    φ Klim hφ hKlim hCoeff hg hNodes
  have hCs : ∀ᶠ k in atTop, H k ≤ h ∧ (q k - Q).natDegree ≤ 5 ∧
      ∀ i : ℕ, |(q k - Q).coeff i| ≤ M * (h - H k) := hC.mono (fun _ hk ↦ hk.2)
  obtain ⟨I, a, b, C, hC₀, ha1, hProps, hRem⟩ :=
    fiveNodePotentialError J α g h M Q q H hJ hh hM hQg hQn hQ' hHlim hCs
  let S := insert α J
  let L (f : ℝ → ℝ) := (I f).eval g
  let B (k : ℕ) (x : ℝ) := Real.log ((K k).eval x)
  let ell (k : ℕ) (x : ℝ) := Real.log ((q k).eval x / Q.eval x)
  let ξ (k : ℕ) := fiveNodeXi h (H (k+1)) (q k).eval Q.eval (B k) (B (k+1))
  have hL (f : ℝ → ℝ) : L f = (∑ x ∈ S, a x * f x) + b * deriv f α := (hProps f).2.2.2
  have hShift := tendsto_add_atTop_nat 1
  have hOpen : ∀ᶠ z in 𝓝[≠] α, z ∈ Metric.ball α r ∧ z ∉ X := by
    have hBall : ∀ᶠ z in 𝓝[≠] α, z ∈ Metric.ball α r :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds α hr)
    have hErase : IsClosed ((X.erase α : Finset ℝ) : Set ℝ) := (X.erase α).finite_toSet.isClosed
    have hn : α ∈ (((X.erase α : Finset ℝ) : Set ℝ)ᶜ) := by simp
    have he : ∀ᶠ z in 𝓝[≠] α, z ∈ (((X.erase α : Finset ℝ) : Set ℝ)ᶜ) :=
      nhdsWithin_le_nhds (hErase.isOpen_compl.mem_nhds hn)
    have hp : ∀ᶠ z in 𝓝[≠] α, z ∈ ({α} : Set ℝ)ᶜ := self_mem_nhdsWithin
    filter_upwards [hBall, he, hp] with z hz he hp
    exact ⟨hz, fun hx ↦ he (Finset.mem_erase.mpr ⟨hp, hx⟩)⟩
  have hHq : ∀ᶠ k in atTop, 0 < H k ∧ H k ≤ h ∧ 0 < H (k+1) ∧ H (k+1) ≤ h ∧ (q k).eval g ≠ 0 := by
    filter_upwards [hC, hShift.eventually hC, hNonzero] with k hk hk' hn
    exact ⟨hk.1, hk.2.1, hk'.1, hk'.2.1, (hn g (Finset.mem_insert_self _ _)).1⟩
  have hMain : ∀ᶠ k in atTop,
      L (ξ k) = L (fun z ↦ Real.log ((q k).eval z / Q.eval z)) + Real.log (h / H (k+1)) +
        L (B k) - L (B (k+1)) ∧ L (ξ k) ≤ 0 ∧
        B (k+1) g - B k g = Real.log (|(q k).eval g| / H (k+1)) := by
    filter_upwards [hHq, hTrans, hNonzero, hShift.eventually hNonzero, hSign] with k hHk ht hn hn' hs
    have hH₁ : H (k+1) ≠ 0 := hHk.2.2.1.ne'
    have hLoc (x : ℝ) (hx : x ∈ insert g (insert α J)) := hn x hx
    have hLoc' (x : ℝ) (hx : x ∈ insert g (insert α J)) := hn' x hx
    have hα : α ∈ insert g (insert α J) := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hQα : Q.eval α ≠ 0 := by rw [hQn α (Finset.mem_insert_self _ _)]; exact hh.ne'
    have hEll : DifferentiableAt ℝ (ell k) α :=
      (((q k).hasDerivAt α).differentiableAt.div (Q.hasDerivAt α).differentiableAt hQα).log
        (div_ne_zero (hLoc α hα).1 hQα)
    have hB : DifferentiableAt ℝ (B k) α := ((K k).hasDerivAt α).differentiableAt.log (hLoc α hα).2
    have hB' : DifferentiableAt ℝ (B (k+1)) α :=
      ((K (k+1)).hasDerivAt α).differentiableAt.log (hLoc' α hα).2
    have hXi := ((hEll.hasDerivAt.add_const (Real.log (h / H (k+1)))).add hB.hasDerivAt).sub hB'.hasDerivAt
    have hXi' : HasDerivAt (ξ k) (deriv (ell k) α + deriv (B k) α - deriv (B (k+1)) α) α := hXi
    have hLin : L (ξ k) = L (ell k) + Real.log (h / H (k+1)) + L (B k) - L (B (k+1)) := by
      rw [hL (ξ k), hXi'.deriv, hL (ell k), hL (B k), hL (B (k+1))]
      have haSum : (∑ x ∈ S, a x) = 1 := ha1
      simp only [ξ, fiveNodeXi, Pi.add_apply, Pi.sub_apply, ell, mul_sub,
        mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, haSum, one_mul]
      ring
    have hTransport (x : ℝ) (hx : x ∈ insert g J) :
        B (k+1) x = Real.log ((q k).eval x) + B k x - Real.log (H (k+1)) := by
      have hnx : x ∈ insert g (insert α J) := by
        simpa only [Finset.mem_insert] using (show x = g ∨ x = α ∨ x ∈ J from
          (Finset.mem_insert.mp hx).imp id Or.inr)
      change Real.log ((K (k+1)).eval x) = _
      rw [ht x hx, Real.log_div (mul_ne_zero (hLoc x hnx).1 (hLoc x hnx).2) hH₁,
        Real.log_mul (hLoc x hnx).1 (hLoc x hnx).2]
    have hxZero (x : ℝ) (hx : x ∈ J) : ξ k x = 0 := by
      have hnx : x ∈ insert g (insert α J) := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx)
      simp only [ξ, fiveNodeXi, Pi.add_apply, Pi.sub_apply]
      rw [hTransport x (Finset.mem_insert_of_mem hx), hQn x (Finset.mem_insert_of_mem hx),
        Real.log_div (hLoc x hnx).1 hh.ne', Real.log_div hh.ne' hH₁]
      ring
    have hxSign : ∀ᶠ z in 𝓝[≠] α, ξ k z / D.eval z ≤ 0 := by
      filter_upwards [hOpen] with z hz
      obtain ⟨hqz, hqk, hkz, hk'z, hs'⟩ := hs z hz.1 hz.2
      have hEq : ξ k z = Real.log (h * ((q k).eval z * (K k).eval z / (H (k+1) * (K (k+1)).eval z)) / Q.eval z) := by
        simp only [ξ, fiveNodeXi, Pi.add_apply, Pi.sub_apply, B]
        have hNum := mul_ne_zero hqk hkz
        have hDen := mul_ne_zero hH₁ hk'z
        have hDiv := div_ne_zero hNum hDen
        rw [Real.log_div hqk hqz, Real.log_div hh.ne' hH₁,
          Real.log_div (mul_ne_zero hh.ne' hDiv) hqz, Real.log_mul hh.ne' hDiv,
          Real.log_div hNum hDen, Real.log_mul hqk hkz, Real.log_mul hH₁ hk'z]
        ring
      rw [hEq]
      exact hs'
    have hI := hProps (ξ k)
    have hIp := fiveNodeHermite J α (ξ k) (I (ξ k)) (by simpa only [hJ] using hI.1) hxZero
      (fun x hx ↦ hI.2.1 x (Finset.mem_insert_of_mem hx)) (hI.2.1 α (Finset.mem_insert_self _ _))
      hXi'.continuousAt (fun ha ↦ by rw [hI.2.2.1 ha, hXi'.deriv]; exact hXi') hxSign
    obtain ⟨_, _, _, _, _, _, hNonpos⟩ := hIp
    refine ⟨hLin, hNonpos g hDg, ?_⟩
    rw [hTransport g (Finset.mem_insert_self _ _), Real.log_div
      (abs_ne_zero.mpr hHk.2.2.2.2) hH₁, Real.log_abs]
    ring
  have hMono := fiveNodePotentialMonotone L h g C Q.eval H (fun k ↦ (q k).eval) B
    hh hC₀ hHlim hHq hMain hRem
  have hKconv (x : ℝ) : Tendsto (fun n ↦ (K (φ n)).eval x) atTop (𝓝 (Klim.eval x)) :=
    tendsto_eval_of_tendsto_coefficient X.card (K ∘ φ) Klim (fun _ ↦ x) x
      (fun n ↦ hKdeg _) hKlim hCoeff tendsto_const_nhds
  have hKder (x : ℝ) : Tendsto (fun n ↦ (K (φ n)).derivative.eval x) atTop (𝓝 (Klim.derivative.eval x)) := by
    apply tendsto_eval_of_tendsto_coefficient X.card (fun n ↦ (K (φ n)).derivative) Klim.derivative
      (fun _ ↦ x) x (fun n ↦ (natDegree_derivative_le _).trans (Nat.sub_le _ _ |>.trans (hKdeg _)))
      ((natDegree_derivative_le _).trans (Nat.sub_le _ _ |>.trans hKlim)) _ tendsto_const_nhds
    intro i
    simp only [coeff_derivative]
    exact (hCoeff (i+1)).mul_const _
  have hg0 : Klim.eval g = 0 := hg
  have hKg : Tendsto (fun n ↦ (K (φ n)).eval g) atTop (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨by simpa only [hg0] using hKconv g, (hφ.tendsto_atTop.eventually hNonzero).mono
      (fun n hn ↦ (hn g (Finset.mem_insert_self _ _)).2)⟩
  have hgBot : Tendsto (fun n ↦ B (φ n) g) atTop atBot := Real.tendsto_log_nhdsNE_zero.comp hKg
  have hBs (x : ℝ) (hx : x ∈ S) : Tendsto (fun n ↦ B (φ n) x) atTop (𝓝 (Real.log (Klim.eval x))) :=
    (Real.continuousAt_log (hNodes x hx)).tendsto.comp (hKconv x)
  have hBder : Tendsto (fun n ↦ deriv (B (φ n)) α) atTop (𝓝 (Klim.derivative.eval α / Klim.eval α)) := by
    apply ((hKder α).div (hKconv α) (hNodes α (Finset.mem_insert_self _ _))).congr'
    filter_upwards [hφ.tendsto_atTop.eventually hNonzero] with n hn
    exact (((K (φ n)).hasDerivAt α).log
      (hn α (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).2).deriv.symm
  have hSum := tendsto_finsetSum S (fun x hx ↦ (hBs x hx).const_mul (a x))
  have hBound := ((Real.continuousAt_log hh.ne').tendsto.comp (hHlim.comp hφ.tendsto_atTop)).add
    (hSum.add (hBder.const_mul b))
  have hBound' := hBound.congr (f₂ := fun n ↦ Real.log (H (φ n)) + L (B (φ n)))
    (fun n ↦ by rw [hL]; rfl)
  let m := Real.log h + ((∑ x ∈ S, a x * Real.log (Klim.eval x)) +
    b * (Klim.derivative.eval α / Klim.eval α)) + 1
  have hm : ∀ᶠ n in atTop, Real.log (H (φ n)) + L (B (φ n)) ≤ m := by
    apply hBound'.eventually_le_const
    exact lt_add_of_pos_right _ zero_lt_one
  exact fiveNodePotentialContradiction L g m H B φ hφ hMono hgBot hm

end RestartedCG
