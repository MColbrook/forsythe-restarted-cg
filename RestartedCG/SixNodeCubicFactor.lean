module

public import RestartedCG.SixNodeCubicFactorStatement
public import RestartedCG.SixNodeGeometry
public import RestartedCG.FiniteOrthogonalSimpleRealRoots

@[expose] public section


open Polynomial
open scoped BigOperators

namespace RestartedCG

set_option maxHeartbeats 2000000 in
theorem sixNodeCubicFactor : SixNodeCubicFactor := by
  classical
  intro e P S w he J D hSJ hN hP hw hOrth hD
  obtain ⟨R, hc, hFact, hRootR, _, hSeparate⟩ :=
    finiteOrthogonalSimpleRealRoots S w P 3 hP hN hw hOrth
  let t (i : Fin 3) : ℝ := (R.orderIsoOfFin hc i).val
  have ht (i : Fin 3) : t i ∈ R := (R.orderIsoOfFin hc i).property
  have htMono : StrictMono t := fun _ _ h ↦ (R.orderIsoOfFin hc).strictMono h
  let gap (i : Fin 3) : Fin 3 := if t i < e 1 then 0 else if t i < e 3 then 1 else 2
  let L (i : Fin 3) : Fin 6 := ⟨2 * i.val, by omega⟩
  let U (i : Fin 3) : Fin 6 := ⟨2 * i.val + 1, by omega⟩
  have hL0 : L 0 = 0 := Fin.ext (by rfl)
  have hL1 : L 1 = 2 := Fin.ext (by rfl)
  have hL2 : L 2 = 4 := Fin.ext (by rfl)
  have hU0 : U 0 = 1 := Fin.ext (by rfl)
  have hU1 : U 1 = 3 := Fin.ext (by rfl)
  have hU2 : U 2 = 5 := Fin.ext (by rfl)
  have hPlaces (i : Fin 3) : t i ∈ Set.Ioo (e (L (gap i))) (e (U (gap i))) := by
    have h := sixNodeNegativeNodalGaps e (t i) he (hD _ ((hRootR _).2 (ht i)))
    rcases h with h | h | h
    · simpa only [gap, if_pos h.2, hL0, hU0] using h
    · have h₁ : ¬t i < e 1 :=
        ((he (show (1 : Fin 6) < 2 from by decide)).trans h.1).not_gt
      simpa only [gap, if_neg h₁, if_pos h.2, hL1, hU1] using h
    · have h₁ : ¬t i < e 1 :=
        ((he (show (1 : Fin 6) < 4 from by decide)).trans h.1).not_gt
      have h₃ : ¬t i < e 3 :=
        ((he (show (3 : Fin 6) < 4 from by decide)).trans h.1).not_gt
      simpa only [gap, if_neg h₁, if_neg h₃, hL2, hU2] using h
  have hGapMono : StrictMono gap := by
    intro i j hij
    by_contra! hRev
    have htij := htMono hij
    obtain h | h := lt_or_eq_of_le hRev
    · have hNode : U (gap j) ≤ L (gap i) := by
        change 2 * (gap j).val + 1 ≤ 2 * (gap i).val
        change (gap j).val < (gap i).val at h
        omega
      exact (((hPlaces j).2.trans_le (he.monotone hNode)).trans (hPlaces i).1).not_gt htij
    · obtain ⟨z, hz, hzi, hzj⟩ := hSeparate (t i) (ht i) (t j) (ht j) htij
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp (hSJ hz)
      have hlo : L (gap i) < k := he.lt_iff_lt.mp ((hPlaces i).1.trans hzi)
      have hhi : k < U (gap i) := he.lt_iff_lt.mp (hzj.trans (by simpa only [h] using (hPlaces j).2))
      change 2 * (gap i).val < k.val at hlo
      change k.val < 2 * (gap i).val + 1 at hhi
      omega
  have h01 := hGapMono (show (0 : Fin 3) < 1 from by decide)
  have h12 := hGapMono (show (1 : Fin 3) < 2 from by decide)
  change (gap 0).val < (gap 1).val at h01
  change (gap 1).val < (gap 2).val at h12
  have hg0 : gap 0 = 0 := Fin.ext (by omega)
  have hg1 : gap 1 = 1 := Fin.ext (by omega)
  have hg2 : gap 2 = 2 := Fin.ext (by omega)
  have ht0 : t 0 ∈ Set.Ioo (e 0) (e 1) := by simpa only [hg0, hL0, hU0] using hPlaces 0
  have ht1 : t 1 ∈ Set.Ioo (e 2) (e 3) := by simpa only [hg1, hL1, hU1] using hPlaces 1
  have ht2 : t 2 ∈ Set.Ioo (e 4) (e 5) := by simpa only [hg2, hL2, hU2] using hPlaces 2
  refine ⟨t 0, ht0, t 1, ht1, t 2, ht2, ?_⟩
  have hR : R = Finset.univ.image t := by
    ext z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := (R.orderIsoOfFin hc).surjective ⟨z, hz⟩
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
    · rintro hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact ht i
  rw [hFact, hR, Finset.prod_image (fun _ _ _ _ h ↦ htMono.injective h)]
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  change (X - C (t 0)) * ((X - C (t 1)) * (X - C (t 2))) = _
  ring

end RestartedCG
