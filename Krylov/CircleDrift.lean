module
public import Krylov.PhaseDrift

/-! The lift of an exact circle rotation and its local Euler error. -/
@[expose] public section
noncomputable section
open Filter Finset
open scoped Topology
namespace KrylovAnalysis.CircleDrift

abbrev Circle := AddCircle (2*Real.pi)
def rotate (t : ℝ) (x : Circle) := x+(t:Circle)
def lift (a x : ℝ) := x+(a+a^2)
def euler (a x : ℝ) := x+a

theorem local_error (a x : ℝ) :
    ((lift a x : ℝ) : Circle) = rotate (a+a^2) x ∧
    lift a x - euler a x = a^2 ∧ HasDerivAt (fun y => lift a y-euler a y) 0 x := by
  refine ⟨by simp [lift,rotate],by unfold lift euler; ring,?_⟩
  have h : (fun y => lift a y-euler a y) = fun _ : ℝ => a^2 := by
    funext y; unfold lift euler; ring
  rw [h]; exact hasDerivAt_const _ _

theorem phases (N : ℕ) (hN : 1 ≤ N) (q : ℝ) (hq : 0 < q) (hq' : q ≤ 1/2) (x : Circle) :
    let a := fun k : ℕ => ((N+k : ℕ):ℝ)^(-q)
    let nominal := fun k => rotate (∑ j ∈ range k, a j) x
    let actual := fun k => rotate (∑ j ∈ range k, (a j+(a j)^2)) x
    (∀ k, actual (k+1)=rotate (a k+(a k)^2) (actual k)) ∧
    ∀ φ : ℝ, ∃ i : ℕ → ℕ, StrictMono i ∧
      Tendsto (fun k => actual (i k)-nominal (i k)) atTop (𝓝 (φ:Circle)) := by
  intro a nominal actual
  refine ⟨fun k => by simp [actual,rotate,sum_range_succ,add_assoc],?_⟩
  intro φ
  obtain ⟨_,_,_,hh⟩ := powerStepPhaseDrift N hN q hq hq'
  obtain ⟨i,hi,m,hm⟩ := hh φ
  refine ⟨i,hi,?_⟩
  have hz := (AddCircle.continuous_mk' (2*Real.pi)).continuousAt.tendsto.comp hm
  have hmper (k : ℕ) : (((m k : ℝ)*(2*Real.pi) : ℝ) : Circle) = 0 := by
    rw [← nsmul_eq_mul,AddCircle.coe_nsmul,AddCircle.coe_period,smul_zero]
  have h : Tendsto (fun k => actual (i k)-nominal (i k)-(φ:Circle)) atTop (𝓝 0) := by
    simpa [actual,nominal,rotate,a,Function.comp_def,hmper,sub_eq_add_neg,add_assoc,add_left_comm,add_comm] using hz
  simpa using h.add_const (φ:Circle)

end KrylovAnalysis.CircleDrift
