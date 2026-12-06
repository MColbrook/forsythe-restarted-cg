module

public import Mathlib

@[expose] public section

namespace KrylovAnalysis.Mixed
open Set Metric

private theorem segment_estimate {f : ℝ → ℝ} (center r c : ℝ)
    (der : ∀ x : ℝ, |x-center| ≤ r → ∃ v : ℝ, HasDerivAt f v x ∧ |v| ≤ c)
    {x y : ℝ} (hx : |x-center| ≤ r) (hy : |y-center| ≤ r) :
    |f x-f y| ≤ c * |x-y| := by
  let S := Icc (center-r) (center+r)
  have eq (t : ℝ) : t ∈ S ↔ |t-center| ≤ r := by
    simp only [S,mem_Icc,abs_le]; constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  let v (t : ℝ) := if h : t ∈ S then Classical.choose (der t ((eq t).1 h)) else 0
  have hv (t : ℝ) (ht : t ∈ S) : HasDerivAt f (v t) t ∧ |v t| ≤ c := by
    simpa only [v,dite_eq_left ht] using Classical.choose_spec (der t ((eq t).1 ht))
  exact (convex_Icc (center-r) (center+r)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hv t ht).1.hasDerivWithinAt) (fun t ht => (hv t ht).2) ((eq y).2 hy) ((eq x).2 hx)

/-- A preconditioned map with both component partials bounded by e on a
two-dimensional square is 2e-Lipschitz in the supremum norm. The strict
radius inequality puts the unique fixed point in the open square. -/
theorem square_fixed_point (g : ℝ × ℝ → ℝ × ℝ) (a q R e d : ℝ)
    (hR : 0 ≤ R) (he : 0 ≤ e) (hc : 2*e < 1) (hdr : 2*e*R+d < R)
    (hcenter : dist (g (a,q)) (a,q) ≤ d)
    (hA : ∀ x y : ℝ, |x-a| ≤ R → |y-q| ≤ R →
      (∃ v : ℝ, HasDerivAt (fun t => (g (t,y)).1) v x ∧ |v| ≤ e) ∧
      (∃ v : ℝ, HasDerivAt (fun t => (g (t,y)).2) v x ∧ |v| ≤ e))
    (hQ : ∀ x y : ℝ, |x-a| ≤ R → |y-q| ≤ R →
      (∃ v : ℝ, HasDerivAt (fun t => (g (x,t)).1) v y ∧ |v| ≤ e) ∧
      (∃ v : ℝ, HasDerivAt (fun t => (g (x,t)).2) v y ∧ |v| ≤ e)) :
    ∃! z : ℝ × ℝ, dist z (a,q) ≤ R ∧ g z=z := by
  let S := closedBall (a,q) R
  have mem (z : ℝ × ℝ) : z ∈ S ↔ |z.1-a| ≤ R ∧ |z.2-q| ≤ R := by
    simp only [S,mem_closedBall,Prod.dist_eq,Real.dist_eq,max_le_iff]
  let K : NNReal := ⟨2*e,by positivity⟩
  have diff : ∀ x ∈ S, ∀ y ∈ S, dist (g x) (g y) ≤ (2*e)*dist x y := by
    intro x hx y hy
    obtain ⟨ax,qx⟩ := (mem x).1 hx
    obtain ⟨ay,qy⟩ := (mem y).1 hy
    have sa := segment_estimate a R e (fun t ht => (hA t x.2 ht qx).1) ax ay
    have sq := segment_estimate q R e (fun t ht => (hQ y.1 t ay ht).1) qx qy
    have ta := segment_estimate a R e (fun t ht => (hA t x.2 ht qx).2) ax ay
    have tq := segment_estimate q R e (fun t ht => (hQ y.1 t ay ht).2) qx qy
    have da : |x.1-y.1| ≤ dist x y := le_max_left _ _
    have dq : |x.2-y.2| ≤ dist x y := le_max_right _ _
    have step (u v w : ℝ) (l : |u-v| ≤ e*|x.1-y.1|) (r : |v-w| ≤ e*|x.2-y.2|) :
        |u-w| ≤ 2*e*dist x y := by
      calc
        _ ≤ |u-v|+|v-w| := abs_sub_le _ _ _
        _ ≤ e*dist x y + e*dist x y :=
          add_le_add (l.trans (mul_le_mul_of_nonneg_left da he)) (r.trans (mul_le_mul_of_nonneg_left dq he))
        _ = _ := by ring
    exact max_le (step _ _ _ sa sq) (step _ _ _ ta tq)
  have centerIn : (a,q) ∈ S := mem_closedBall_self hR
  have maps : MapsTo g S S := by
    intro z hz
    apply (dist_triangle _ (g (a,q)) _).trans
    have l := diff z hz (a,q) centerIn
    have zR : dist z (a,q) ≤ R := hz
    exact (add_le_add (l.trans (mul_le_mul_of_nonneg_left zR (by positivity))) hcenter).trans hdr.le
  have lip : LipschitzOnWith K g S := lipschitzOnWith_iff_dist_le_mul.mpr diff
  have contract : ContractingWith K (maps.restrict g S S) :=
    ⟨hc,lipschitzOnWith_iff_restrict.mp lip⟩
  obtain ⟨z,hz,fix,_⟩ := contract.exists_fixedPoint' isClosed_closedBall.isComplete maps centerIn (edist_ne_top _ _)
  refine ⟨z,⟨hz,fix⟩,?_⟩
  intro w hw
  have bound := diff w hw.1 z hz
  rw [hw.2,fix] at bound
  apply dist_eq_zero.mp
  nlinarith [dist_nonneg (x:=w) (y:=z)]

end KrylovAnalysis.Mixed
