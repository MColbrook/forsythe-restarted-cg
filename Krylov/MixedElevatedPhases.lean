module

public import Krylov.MixedReflected

@[expose] public section
namespace KrylovAnalysis.Mixed
open Quartic Filter
open scoped Topology BigOperators

/-- Simultaneous continuation of both signed phases through adjoining an
arbitrary finite number of ordered positive pairs. The distant branch
near each right-hand root is included in the enlarged core. -/
theorem elevatedPhases {m : Nat} (p r : Fin m → ℝ) (pp : ∀ j, 0<p j)
    (pr : ∀ j,p j<r j) (gap : ∀ i j,i<j → r i<p j)
    (a q : ℝ) (ha : aOK a) (hq : qOK q)
    (A : ℝ×ℝ → ℝ) (aa : ContinuousAt A (0,q)) (av : A (0,q)= -a)
    (x : Fin 6 → ℝ×ℝ → ℝ) (z : Fin m → ℝ×ℝ → ℝ)
    (xv : ∀ i,x i (0,q)= -branch true (chosen i) q)
    (xa : ∀ i,AnalyticAt ℝ (x i) (0,q))
    (xe : ∀ i,∀ᶠ v in 𝓝 ((0:ℝ),q),boundedSheet p r v.1 v.2 (x i v)=1)
    (zv : ∀ j,z j (0,q)=r j) (za : ∀ j,AnalyticAt ℝ (z j) (0,q))
    (ze : ∀ j,∀ᶠ v in 𝓝 ((0:ℝ),q), 0<v.1 →
      boundedSheet p r v.1 v.2 (z j v/v.1)=1 ∧ r j<z j v) :
    let u := ((0:ℝ),q)
    ∀ᶠ v in 𝓝 u, 0<v.1 →
        (∀ i,boundedSheet p r v.1 v.2 (x i v)=1) ∧
        (∀ j,boundedSheet p r v.1 v.2 (z j v/v.1)=1) ∧
        ∀ first : Bool, let b := if first then p else r
          (∀ i, 0 < x i v*boundedMass (fun j => x j v) (fun j => z j v/v.1)
            (fun j => b j/v.1) (reflectedPhase first v.2) (A v) i) ∧
          ∀ i, 0 < z i v/v.1*farMass (fun j => x j v) (fun j => z j v/v.1)
            (fun j => b j/v.1) (reflectedPhase first v.2) (A v) i := by
  classical
  intro u
  have zeq (i) : z i u=r i := zv i
  have x_eq : (fun i => x i u) = fun i => -branch true (chosen i) q := funext xv
  have zr (i) : 0<z i u := by rw [zeq]; exact (pp i).trans (pr i)
  have zpos (i) : ∀ᶠ v in 𝓝 u, 0<z i v :=
    continuousAt_const.eventually_lt (za i).continuousAt (zr i)
  have pairZ (i j : Fin m) (hj : i<j) : ∀ᶠ v in 𝓝 u,z i v<z j v :=
    (za i).continuousAt.eventually_lt (za j).continuousAt (by rw [zeq,zeq]; exact (gap i j hj).trans (pr j))
  have xlev := Filter.eventually_all.mpr xe
  have zlev := Filter.eventually_all.mpr ze
  have signs (first : Bool) : ∀ᶠ v in 𝓝 u, 0<v.1 →
      let b := if first then p else r
      (∀ i, 0 < x i v*boundedMass (fun j => x j v) (fun j => z j v/v.1)
        (fun j => b j/v.1) (reflectedPhase first v.2) (A v) i) ∧
      ∀ i, 0 < z i v/v.1*farMass (fun j => x j v) (fun j => z j v/v.1)
        (fun j => b j/v.1) (reflectedPhase first v.2) (A v) i := by
    let b := if first then p else r
    have bp (j) : 0<b j := by cases first; exact (pp j).trans (pr j); exact pp j
    have br (j) : b j≤r j := by cases first; exact le_rfl; exact (pr j).le
    have pb (j) : p j≤b j := by cases first; exact (pr j).le; exact le_rfl
    obtain ⟨inj,hpos⟩ := reflectedPhase_sign first a q ha hq
    have positive (i) : 0 < x i u*((x i u-A u)*reflectedPhase first u.2 (x i u)/
        nodalDerivative (fun j => x j u) i) := by
      rw [x_eq,xv,av]
      exact hpos i
    have ci (i) := (reflectedPhase_continuous first).continuousAt.comp
      (continuousAt_snd.prodMk (xa i).continuousAt)
    have bounded (i) := boundedSign_persists Prod.fst A (fun v i => x i v) (fun v j => z j v) b
      (fun v => reflectedPhase first v.2) u i rfl continuousAt_fst aa
      (fun j => (xa j).continuousAt) (fun j => (za j).continuousAt) (ci i) (x_eq ▸ inj) (positive i) bp zr
    have far (i : Fin m) : ∀ᶠ v in 𝓝 u, 0<v.1 → 0<z i v/v.1*
        farMass (fun j => x j v) (fun j => z j v/v.1) (fun j => b j/v.1) (reflectedPhase first v.2) (A v) i := by
      have small (f : ℝ×ℝ → ℝ) (hf : ContinuousAt f u) : ∀ᶠ v in 𝓝 u,v.1*f v < z i v :=
        (continuousAt_fst.mul hf).eventually_lt (za i).continuousAt (by simpa [u] using zr i)
      have old := Filter.eventually_all.mpr fun j => small (x j) (xa j).continuousAt
      have quad := Filter.eventually_all.mpr fun j => small (fun v => -phaseNodes first v.2 j)
        (((phaseNodes_continuous first j).comp continuous_snd).neg.continuousAt)
      have order (j : Fin m) : ∀ᶠ v in 𝓝 u, j≠i →
          (b j<z i v ∧ z j v<z i v) ∨ (z i v<b j ∧ z i v<z j v) := by
        rcases lt_trichotomy j i with hj|rfl|hj
        · have bleft : b j<z i u := by rw [zeq]; exact (br j).trans_lt ((gap j i hj).trans (pr i))
          filter_upwards [continuousAt_const.eventually_lt (za i).continuousAt bleft,pairZ j i hj] with v v1 v2 _
          exact Or.inl ⟨v1,v2⟩
        · exact Filter.Eventually.of_forall fun _ hn => (hn rfl).elim
        · have bright : z i u<b j := by rw [zeq]; exact (gap i j hj).trans_le (pb j)
          filter_upwards [(za i).continuousAt.eventually_lt continuousAt_const bright,pairZ i j hj] with v v1 v2 _
          exact Or.inr ⟨v1,v2⟩
      filter_upwards [old,quad,small A aa,zpos i,ze i,Filter.eventually_all.mpr order] with v ov qv av' zp ev ord ep
      have scale {y : ℝ} (less : v.1*y<z i v) : y<z i v/v.1 :=
        (lt_div_iff₀ ep).mpr ((mul_comm y v.1).trans_lt less)
      have saved := (ev ep).2
      have near : b i/v.1<z i v/v.1 := div_lt_div_of_pos_right ((br i).trans_lt saved) ep
      have value : 0<reflectedPhase first v.2 (z i v/v.1) := by
        unfold reflectedPhase
        exact Finset.prod_pos fun j _ => by linarith only [scale (qv j)]
      apply mul_pos (div_pos zp ep)
      apply positive_farMass _ _ _ _ _ _ (fun j => scale (ov j)) (scale av') value near
      intro j hj
      exact (ord j hj).imp (fun h => ⟨div_lt_div_of_pos_right h.1 ep,div_lt_div_of_pos_right h.2 ep⟩)
        (fun h => ⟨div_lt_div_of_pos_right h.1 ep,div_lt_div_of_pos_right h.2 ep⟩)
    filter_upwards [Filter.eventually_all.mpr bounded,Filter.eventually_all.mpr far] with v v1 v2 ep
    exact ⟨fun i => v1 i ep.ne', fun j => v2 j ep⟩
  filter_upwards [xlev,zlev,Filter.eventually_all.mpr signs] with v xE zE s ep
  exact ⟨xE,fun j => ((zE j) ep).1,fun first => s first ep⟩

#print axioms elevatedPhases

end KrylovAnalysis.Mixed
