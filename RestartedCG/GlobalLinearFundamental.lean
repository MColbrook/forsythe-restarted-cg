module

public import RestartedCG.GlobalLinearFundamentalStatement
public import RestartedCG.PeriodicLinearFundamentalSolution

@[expose] public section


open Filter Set
open scoped Topology

namespace ForsytheCG

private theorem linearODEUniqueSymm {E : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : ℝ → E →L[ℝ] E) (r : ℝ) (x₀ : E) (hA : Continuous A) (hr : 0 < r)
    (f g : ℝ → E) (hf0 : f 0 = x₀) (hg0 : g 0 = x₀)
    (hf : Continuous f) (hg : Continuous g)
    (hdf : ∀ t, |t| ≤ r → HasDerivAt f (A t (f t)) t)
    (hdg : ∀ t, |t| ≤ r → HasDerivAt g (A t (g t)) t) :
    ∀ t, |t| ≤ r → f t = g t := by
  intro t ht
  by_cases h : 0 ≤ t
  · exact linearODEUniqueOn A r x₀ hA hr f g hf.continuousOn hg.continuousOn
      hf0 hg0 (fun u hu ↦ hdf u (by rw [abs_of_pos hu.1]; exact hu.2.le))
      (fun u hu ↦ hdg u (by rw [abs_of_pos hu.1]; exact hu.2.le)) ⟨h,le_of_abs_le ht⟩
  · let rev := fun x : ℝ ↦ -A (-x)
    have hRev : Continuous rev := (hA.comp continuous_neg).neg
    have hflip (p : ℝ → E) (hp : ∀ x, |x| ≤ r → HasDerivAt p (A x (p x)) x)
        (u : ℝ) (hu : u ∈ Ioo 0 r) :
        HasDerivAt (fun x ↦ p (-x)) (rev u (p (-u))) u := by
      have hU : |-u| ≤ r := by rw [abs_neg,abs_of_pos hu.1]; exact hu.2.le
      simpa only [rev,Function.comp_def,neg_one_smul,ContinuousLinearMap.neg_apply] using
        (hp (-u) hU).scomp u ((hasDerivAt_id u).neg)
    have hInv : -t ∈ Icc 0 r := ⟨by linarith,by rwa [abs_of_neg (lt_of_not_ge h)] at ht⟩
    simpa only [neg_neg] using linearODEUniqueOn rev r x₀ hRev hr
      (fun x ↦ f (-x)) (fun x ↦ g (-x)) (hf.comp continuous_neg).continuousOn
      (hg.comp continuous_neg).continuousOn (by simpa only [neg_zero] using hf0)
      (by simpa only [neg_zero] using hg0) (hflip f hdf) (hflip g hdg) hInv

set_option maxHeartbeats 1900000 in
theorem globalLinearFundamental : GlobalLinearFundamental := by
  intro B _ _ _ A hA
  classical
  let r (n : ℕ) : ℝ := n+1
  have hr (n) : 0 < r n := by dsimp [r]; positivity
  have hLocal (n : ℕ) : ∃ (f g : ℝ → B), Continuous f ∧ Continuous g ∧
      f 0 = 1 ∧ g 0 = 1 ∧ ∀ t, |t| ≤ r n →
        HasDerivAt f (A t*f t) t ∧ HasDerivAt g (-(g t*A t)) t ∧
        f t*g t = 1 ∧ g t*f t = 1 := by
    let R := r n
    let A' := fun u : ℝ ↦ A (u-R)
    obtain ⟨f,g,hf,hg,_,_,hdf,hdg,hinv⟩ :=
      linearFundamentalSolutionOn A' (2*R) (hA.comp (continuous_id.sub continuous_const))
        (mul_pos (by norm_num) (hr n))
    have hR : R ∈ Icc 0 (2*R) := ⟨(hr n).le,by linarith [hr n]⟩
    let x := fun t : ℝ ↦ f (t+R)*g R
    let y := fun t : ℝ ↦ f R*g (t+R)
    refine ⟨x,y,(hf.comp (continuous_id.add continuous_const)).mul continuous_const,
      continuous_const.mul (hg.comp (continuous_id.add continuous_const)),?_,?_,?_⟩
    · simpa only [x,zero_add] using (hinv R hR).1
    · simpa only [y,zero_add] using (hinv R hR).1
    · intro t ht
      have hs : t+R ∈ Icc 0 (2*R) := by
        obtain ⟨hlo,hhi⟩ := abs_le.mp ht
        change -R ≤ t at hlo
        change t ≤ R at hhi
        exact ⟨by linarith,by linarith⟩
      have hTrans := (hasDerivAt_id t).add_const R
      have hA' : A' (t+R) = A t := by simp only [A',add_sub_cancel_right]
      have hx := ((hdf (t+R) hs).scomp t hTrans).mul_const (g R)
      have hy := ((hdg (t+R) hs).scomp t hTrans).const_mul (f R)
      refine ⟨?_,?_,?_,?_⟩
      · simpa only [x,Function.comp_def,id_eq,one_smul,hA',mul_assoc] using hx
      · simpa only [y,Function.comp_def,id_eq,one_smul,hA',mul_neg,mul_assoc] using hy
      · change f (t+R)*g R*(f R*g (t+R)) = _
        calc
          _ = f (t+R)*((g R*f R)*g (t+R)) := by simp only [mul_assoc]
          _ = 1 := by rw [(hinv R hR).2,one_mul,(hinv (t+R) hs).1]
      · change f R*g (t+R)*(f (t+R)*g R) = _
        calc
          _ = f R*((g (t+R)*f (t+R))*g R) := by simp only [mul_assoc]
          _ = 1 := by rw [(hinv (t+R) hs).2,one_mul,(hinv R hR).1]
  choose x y hx hy hx0 hy0 hxy using hLocal
  have hAgree (i j : ℕ) (t : ℝ) (hi : |t| ≤ r i) (hj : |t| ≤ r j) :
      x i t = x j t ∧ y i t = y j t := by
    have ordered (a b : ℕ) (hab : a ≤ b) (ha : |t| ≤ r a) :
        x a t = x b t ∧ y a t = y b t := by
      have hh : r a ≤ r b := by dsimp [r]; gcongr
      let L := fun u : ℝ ↦ ContinuousLinearMap.mul ℝ B (A u)
      let R := fun u : ℝ ↦ -(ContinuousLinearMap.mul ℝ B).flip (A u)
      have hL : Continuous L := (ContinuousLinearMap.mul ℝ B).continuous.comp hA
      have hR : Continuous R := (((ContinuousLinearMap.mul ℝ B).flip).continuous.comp hA).neg
      exact ⟨linearODEUniqueSymm L (r a) 1 hL (hr a) (x a) (x b) (hx0 a) (hx0 b)
          (hx a) (hx b) (fun u hu ↦ (hxy a u hu).1)
          (fun u hu ↦ (hxy b u (hu.trans hh)).1) t ha,
        linearODEUniqueSymm R (r a) 1 hR (hr a) (y a) (y b) (hy0 a) (hy0 b)
          (hy a) (hy b) (fun u hu ↦ (hxy a u hu).2.1)
          (fun u hu ↦ (hxy b u (hu.trans hh)).2.1) t ha⟩
    rcases le_total i j with h | h
    · exact ordered i j h hi
    · exact ⟨(ordered j i h hj).1.symm,(ordered j i h hj).2.symm⟩
  let n (t : ℝ) : ℕ := ⌈|t|⌉₊
  have hn (t : ℝ) : |t| < r (n t) :=
    (Nat.le_ceil _).trans_lt (by dsimp [r]; linarith)
  let X := fun t ↦ x (n t) t
  let Y := fun t ↦ y (n t) t
  refine ⟨X,Y,hx0 _,hy0 _,?_,?_,fun t ↦ (hxy (n t) t (hn t).le).2.2⟩
  · intro t
    have he : X =ᶠ[𝓝 t] x (n t) :=
      Filter.eventually_of_mem
        (IsOpen.mem_nhds (isOpen_lt continuous_abs continuous_const) (hn t))
        (fun u hu ↦ (hAgree (n u) (n t) u (hn u).le (le_of_lt hu)).1)
    exact ((hxy (n t) t (hn t).le).1).congr_of_eventuallyEq he
  · intro t
    have he : Y =ᶠ[𝓝 t] y (n t) :=
      Filter.eventually_of_mem
        (IsOpen.mem_nhds (isOpen_lt continuous_abs continuous_const) (hn t))
        (fun u hu ↦ (hAgree (n u) (n t) u (hn u).le (le_of_lt hu)).2)
    exact ((hxy (n t) t (hn t).le).2.1).congr_of_eventuallyEq he

end ForsytheCG
