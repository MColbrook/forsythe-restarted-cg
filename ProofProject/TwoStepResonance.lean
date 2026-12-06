module

public import ProofProject.TwoStepFactorLimits

@[expose] public section


/-!
# The fixed resonant quartic for restart two
-/

namespace ProofProject

noncomputable section

open scoped BigOperators Topology
open Filter

variable {ι : Type*} [Fintype ι]

def twoStepLimitPolynomial (a b : ℝ) : Polynomial ℝ :=
  Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X + Polynomial.C b

@[simp]
theorem twoStepLimitPolynomial_eval (a b t : ℝ) :
    (twoStepLimitPolynomial a b).eval t = twoStepLimitEval a b t := by
  simp [twoStepLimitPolynomial, twoStepLimitEval]

theorem twoStepLimitPolynomial_isMonicOfDegree (a b : ℝ) :
    Polynomial.IsMonicOfDegree (twoStepLimitPolynomial a b) 2 := by
  exact Polynomial.isMonicOfDegree_add_add_two _ _

def twoStepResonancePolynomial (aE bE aO bO h : ℝ) : Polynomial ℝ :=
  twoStepLimitPolynomial aE bE * twoStepLimitPolynomial aO bO - Polynomial.C h

theorem twoStepResonancePolynomial_isMonicOfDegree (aE bE aO bO h : ℝ) :
    Polynomial.IsMonicOfDegree (twoStepResonancePolynomial aE bE aO bO h) 4 := by
  unfold twoStepResonancePolynomial
  apply ((twoStepLimitPolynomial_isMonicOfDegree aE bE).mul
    (twoStepLimitPolynomial_isMonicOfDegree aO bO)).sub
  rw [Polynomial.natDegree_C]
  norm_num

def twoStepResonantValues (lam : ι → ℝ) (aE bE aO bO h : ℝ) : Finset ℝ :=
  (Finset.univ.filter fun i ↦
    twoStepLimitEval aE bE (lam i) * twoStepLimitEval aO bO (lam i) = h).image lam

theorem twoStepResonantValues_card_le_four
    (lam : ι → ℝ) (aE bE aO bO h : ℝ) :
    (twoStepResonantValues lam aE bE aO bO h).card ≤ 4 := by
  let p := twoStepResonancePolynomial aE bE aO bO h
  have hpdeg : p.natDegree = 4 :=
    (twoStepResonancePolynomial_isMonicOfDegree aE bE aO bO h).natDegree_eq
  have hpne : p ≠ 0 :=
    (twoStepResonancePolynomial_isMonicOfDegree aE bE aO bO h).monic.ne_zero
  have hsubset : twoStepResonantValues lam aE bE aO bO h ⊆ p.roots.toFinset := by
    intro t ht
    rw [twoStepResonantValues, Finset.mem_image] at ht
    obtain ⟨i, hi, rfl⟩ := ht
    have hiEq := (Finset.mem_filter.mp hi).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hpne]
    unfold Polynomial.IsRoot p twoStepResonancePolynomial
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      twoStepLimitPolynomial_eval]
    exact sub_eq_zero.mpr hiEq
  calc
    (twoStepResonantValues lam aE bE aO bO h).card ≤ p.roots.toFinset.card :=
      Finset.card_le_card hsubset
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ = 4 := hpdeg

theorem twoStepOrbit_evenCluster_active_resonant
    {lam : ι → ℝ} {y : ℕ → ι → ℝ}
    (hblock : ∀ k, IsTwoStepSpectralBlock lam (y k) (y (k + 1)))
    {aE bE aO bO h : ℝ}
    (hq : ∀ t : ℝ, Tendsto
      (fun k ↦ twoBlockProduct lam (spectralWeight (y k))
        (spectralWeight (y (k + 1))) t)
      atTop (𝓝 (twoStepLimitEval aE bE t * twoStepLimitEval aO bO t)))
    (hH : Tendsto (twoStepOrbitEnergy lam y) atTop (𝓝 h))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {yStar : ι → ℝ}
    (hyStar : Tendsto (fun n ↦ y (2 * φ n)) atTop (𝓝 yStar)) :
    activeSpectralValues lam yStar ⊆ twoStepResonantValues lam aE bE aO bO h := by
  let ψ : ℕ → ℕ := fun n ↦ 2 * φ n
  have hψ : StrictMono ψ := hφ.const_mul (by omega)
  obtain ⟨hzStar, hcycle⟩ := twoStepOrbit_cluster_is_twoCycle hblock hψ hyStar
  let zStar := twoStepSignedMap lam yStar
  change Tendsto (fun n ↦ y (ψ n + 1)) atTop (𝓝 zStar) at hzStar
  have hynot := twoStepOrbit_cluster_not_atMostTwo hblock hψ hyStar
  have hyunit : ∑ i, yStar i ^ 2 = 1 :=
    sum_sq_eq_one_of_tendsto (fun n ↦ (hblock (ψ n)).1) hyStar
  have hydet := twoMomentDet_ne_zero_of_not_atMostTwo hyunit hynot
  have hznot : ¬ HasAtMostTwoActiveSpectralValues lam zStar := by
    intro hzsmall
    apply hynot
    rcases hzsmall with ⟨u, v, huv⟩
    refine ⟨u, v, fun i hi ↦ ?_⟩
    have hzi : zStar i ≠ 0 := by
      intro hzero
      have hc := congrFun hcycle i
      change twoStepSignedMap lam zStar i = yStar i at hc
      have hzmap : twoStepSignedMap lam zStar i = 0 := by
        simp [twoStepSignedMap, hzero]
      rw [hzmap] at hc
      exact hi hc.symm
    exact huv i hzi
  have hzunit : ∑ i, zStar i ^ 2 = 1 :=
    sum_sq_eq_one_of_tendsto
      (fun n ↦ isTwoStepSpectralBlock_unit (hblock (ψ n))) hzStar
  have hzdet := twoMomentDet_ne_zero_of_not_atMostTwo hzunit hznot
  have hyEnergyLim := tendsto_twoMonicEnergy_spectralWeight hyStar lam hydet
  have hzEnergyLim := tendsto_twoMonicEnergy_spectralWeight hzStar lam hzdet
  have hHy : twoMonicEnergy lam (spectralWeight yStar) = h := by
    exact tendsto_nhds_unique hyEnergyLim (hH.comp hψ.tendsto_atTop)
  have hHz : twoMonicEnergy lam (spectralWeight zStar) = h := by
    have hshift := hH.comp ((tendsto_add_atTop_nat 1).comp hψ.tendsto_atTop)
    exact tendsto_nhds_unique hzEnergyLim hshift
  intro t ht
  rw [activeSpectralValues, Finset.mem_image] at ht
  obtain ⟨i, hi, rfl⟩ := ht
  rw [twoStepResonantValues, Finset.mem_image]
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
  have hyi : yStar i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hprodCycle := twoCycle_product_eq_on_active hyunit hynot hcycle hyi
  have hprodLim := (hq (lam i)).comp hψ.tendsto_atTop
  have hprodActual : Tendsto
      (fun n ↦ twoBlockProduct lam (spectralWeight (y (ψ n)))
        (spectralWeight (y (ψ n + 1))) (lam i)) atTop
      (𝓝 (twoMonicEval lam (spectralWeight yStar) (lam i) *
        twoMonicEval lam (spectralWeight zStar) (lam i))) := by
    unfold twoBlockProduct
    exact (tendsto_twoMonicEval_spectralWeight hyStar lam hydet i).mul
      (tendsto_twoMonicEval_spectralWeight hzStar lam hzdet i)
  have hqlimit := tendsto_nhds_unique hprodActual hprodLim
  have hh : 0 < h := by
    rw [← hHy]
    exact twoMonicEnergy_pos_of_not_atMostTwo hyunit hynot
  calc
    twoStepLimitEval aE bE (lam i) * twoStepLimitEval aO bO (lam i) =
        twoMonicEval lam (spectralWeight yStar) (lam i) *
          twoMonicEval lam (spectralWeight zStar) (lam i) := hqlimit.symm
    _ = Real.sqrt (twoMonicEnergy lam (spectralWeight yStar)) *
          Real.sqrt (twoMonicEnergy lam (spectralWeight zStar)) := hprodCycle
    _ = Real.sqrt h * Real.sqrt h := by rw [hHy, hHz]
    _ = h := by nlinarith [Real.sq_sqrt hh.le]

end

end ProofProject
