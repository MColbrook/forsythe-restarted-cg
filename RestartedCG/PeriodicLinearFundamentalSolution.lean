module

public import RestartedCG.PeriodicLinearFundamentalSolutionStatement
public import RestartedCG.LinearODEFiniteInterval

@[expose] public section


namespace ForsytheCG

open Set

theorem linearODEUniqueOn {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : ℝ → E →L[ℝ] E) (S : ℝ) (x₀ : E) (hA : Continuous A) (hS : 0 < S)
    (f g : ℝ → E) (hf : ContinuousOn f (Icc 0 S)) (hg : ContinuousOn g (Icc 0 S))
    (hf0 : f 0 = x₀) (hg0 : g 0 = x₀)
    (hdf : ∀ t ∈ Ioo (0 : ℝ) S, HasDerivAt f (A t (f t)) t)
    (hdg : ∀ t ∈ Ioo (0 : ℝ) S, HasDerivAt g (A t (g t)) t) :
    EqOn f g (Icc (0 : ℝ) S) := by
  obtain ⟨x, _, _, _, hUnique⟩ := linearODEFiniteInterval E A S x₀ hA hS
  intro t ht
  exact (hUnique f hf hf0 hdf ht).trans (hUnique g hg hg0 hdg ht).symm

/-- Fundamental operators on a finite interval, including both endpoints. -/
theorem linearFundamentalSolutionOn {B : Type} [NormedRing B] [NormedAlgebra ℝ B]
    [CompleteSpace B] (A : ℝ → B) (S : ℝ) (hA : Continuous A) (hS : 0 < S) :
    ∃ X Y : ℝ → B, Continuous X ∧ Continuous Y ∧ X 0 = 1 ∧ Y 0 = 1 ∧
      (∀ t ∈ Icc 0 S, HasDerivAt X (A t * X t) t) ∧
      (∀ t ∈ Icc 0 S, HasDerivAt Y (-(Y t * A t)) t) ∧
      ∀ t ∈ Icc 0 S, X t * Y t = 1 ∧ Y t * X t = 1 := by
  let left (t : ℝ) : B →L[ℝ] B := ContinuousLinearMap.mul ℝ B (A t)
  let right (t : ℝ) : B →L[ℝ] B := (ContinuousLinearMap.mul ℝ B).flip (A t)
  have hLeft : Continuous left := (ContinuousLinearMap.mul ℝ B).continuous.comp hA
  have hRight : Continuous right := ((ContinuousLinearMap.mul ℝ B).flip).continuous.comp hA
  obtain ⟨X, hX, hX0, hDX, _⟩ := linearODEFiniteInterval B left S 1 hLeft hS
  obtain ⟨Y, hY, hY0, hDY, _⟩ :=
    linearODEFiniteInterval B (fun t ↦ -(right t)) S 1 hRight.neg hS
  have hdX (t : ℝ) (ht : t ∈ Icc (0 : ℝ) S) : HasDerivAt X (A t * X t) t := hDX t ht
  have hdY (t : ℝ) (ht : t ∈ Icc (0 : ℝ) S) : HasDerivAt Y (-(Y t * A t)) t := hDY t ht
  have hYX : EqOn (fun t ↦ Y t * X t) (fun _ ↦ 1) (Icc (0 : ℝ) S) := by
    apply linearODEUniqueOn (fun _ ↦ 0) S 1 continuous_const hS
      (fun t ↦ Y t * X t) (fun _ ↦ 1) (hY.mul hX).continuousOn continuousOn_const
      (by simp only [hY0, hX0, one_mul]) rfl
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) S := ⟨ht.1.le, ht.2.le⟩
      change HasDerivAt (Y * X) (0 : B) t
      simpa only [neg_mul, mul_assoc, neg_add_cancel] using (hdY t ht').mul (hdX t ht')
    · intro t _
      change HasDerivAt (fun _ : ℝ ↦ (1 : B)) 0 t
      exact hasDerivAt_const t (1 : B)
  have hXY : EqOn (fun t ↦ X t * Y t) (fun _ ↦ 1) (Icc (0 : ℝ) S) := by
    let bracket (t : ℝ) := left t - right t
    have hBracket : Continuous bracket := hLeft.sub hRight
    apply linearODEUniqueOn bracket S 1 hBracket hS
      (fun t ↦ X t * Y t) (fun _ ↦ 1) (hX.mul hY).continuousOn continuousOn_const
      (by simp only [hY0, hX0, one_mul]) rfl
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) S := ⟨ht.1.le, ht.2.le⟩
      change HasDerivAt (X * Y) (A t * (X t * Y t) - (X t * Y t) * A t) t
      simpa only [mul_assoc, mul_neg, sub_eq_add_neg] using
        (hdX t ht').mul (hdY t ht')
    · intro t _
      change HasDerivAt (fun _ : ℝ ↦ (1 : B)) (A t * 1 - 1 * A t) t
      simpa only [mul_one, one_mul, sub_self] using hasDerivAt_const t (1 : B)
  exact ⟨X,Y,hX,hY,hX0,hY0,hdX,hdY,fun t ht ↦ ⟨hXY ht,hYX ht⟩⟩

theorem periodicLinearFundamentalSolution : PeriodicLinearFundamentalSolution := by
  intro B _ _ _ A T hA hT hPer
  let S := 2 * T + 1
  have hS : 0 < S := by dsimp [S]; positivity
  let left (t : ℝ) : B →L[ℝ] B := ContinuousLinearMap.mul ℝ B (A t)
  have hLeft : Continuous left := (ContinuousLinearMap.mul ℝ B).continuous.comp hA
  obtain ⟨X,Y,hX,hY,hX0,hY0,hdX,hdY,hInverse⟩ := linearFundamentalSolutionOn A S hA hS
  have hShift : EqOn (fun t ↦ X (t + T)) (fun t ↦ X t * X T) (Icc (0 : ℝ) T) := by
    apply linearODEUniqueOn left T (X T) hLeft hT
      (fun t ↦ X (t + T)) (fun t ↦ X t * X T)
      (hX.comp (continuous_id.add continuous_const)).continuousOn
      (hX.mul continuous_const).continuousOn (by simp only [zero_add])
      (by simp only [hX0, one_mul])
    · intro t ht
      have ht' : t + T ∈ Icc (0 : ℝ) S := by
        change 0 ≤ t + T ∧ t + T ≤ 2 * T + 1
        constructor <;> linarith [ht.1, ht.2]
      have h := (hdX (t + T) ht').scomp t
        (show HasDerivAt (fun z : ℝ ↦ z + T) 1 t from (hasDerivAt_id t).add_const T)
      change HasDerivAt (fun u ↦ X (u + T)) (A t * X (t + T)) t
      simpa only [Function.comp_def, one_smul, hPer t] using h
    · intro t ht
      have ht' : t ∈ Icc (0 : ℝ) S := by
        change 0 ≤ t ∧ t ≤ 2 * T + 1
        constructor <;> linarith [ht.1, ht.2]
      change HasDerivAt (fun u ↦ X u * X T) (A t * (X t * X T)) t
      simpa only [mul_assoc] using (hdX t ht').mul_const (X T)
  exact ⟨X, Y, hX, hY, hX0, hY0, hdX, hdY,
    hInverse, fun _ ht ↦ hShift ht⟩

end ForsytheCG
