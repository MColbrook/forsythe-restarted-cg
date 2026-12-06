module

public import RestartedCG.CanonicalPersistentSupportBoundsStatement
public import RestartedCG.CanonicalMultiplierLimits
public import RestartedCG.CompactSequenceClusterSet
public import RestartedCG.GeometricOmittedWeightMass

@[expose] public section


open Filter Set Polynomial ProofProject
open scoped BigOperators Topology

namespace RestartedCG

theorem canonicalPersistentSupportBounds.{u} : CanonicalPersistentSupportBounds.{u} := by
  intro ι _ _ S s lam w Pe Po h T H P q hh he ho hw hs hOrb hH hec hoc hLevel hRet hPos hOmit
  let ev (n : ℕ) := w (2 * n)
  let a (n : ℕ) (i : ι) :=
    ((P (w (2 * n))).eval (lam i) * (P (w (2 * n + 1))).eval (lam i)) ^ 2 /
      (H (w (2 * n)) * H (w (2 * n + 1)))
  let α (i : ι) := q i ^ 2 / (h * h)
  obtain ⟨hUpd, hLim⟩ := canonicalMultiplierLimits s lam w Pe Po h hh he ho hOrb hH hec hoc
  let K := {u | MapClusterPt u atTop ev}
  let B : Set (ι → ℝ) := Set.pi Set.univ (fun _ ↦ Set.Icc 0 1)
  have hB : IsCompact B := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hev (n : ℕ) : ev n ∈ B := by
    intro i _
    have hb := Finset.single_le_sum (fun j _ ↦ hw (2 * n) j) (Finset.mem_univ i)
    exact ⟨hw (2 * n) i, hb.trans_eq (hs (2 * n))⟩
  obtain ⟨_, _, hKB, _, hSub, hConst⟩ := compactSequenceClusterSet _ ev B hB hev
  have hSupport (u) (φ : ℕ → ℕ) (hφ : StrictMono φ)
      (hLim' : Tendsto (ev ∘ φ) atTop (𝓝 u)) (i : ι) (hi : 0 < u i) : i ∈ S := by
    by_contra hout
    rcases hOmit i hout with hz | ⟨_, hne⟩
    · have h0 : ∀ᶠ n in atTop, ev (φ n) i = 0 := hφ.tendsto_atTop.eventually hz
      have hcoord : Tendsto (fun n ↦ ev (φ n) i) atTop (𝓝 (u i)) :=
        tendsto_pi_nhds.mp hLim' i
      have hzero : Tendsto (fun n ↦ ev (φ n) i) atTop (𝓝 0) := by
        apply tendsto_const_nhds.congr'
        exact h0.mono (fun _ hz ↦ hz.symm)
      exact hi.ne' (tendsto_nhds_unique hcoord hzero)
    · exact hne (by rw [hLevel u φ hφ hLim' i hi])
  have hOmitData (i : ι) (hi : i ∉ S) :
      (∀ᶠ n in atTop, ev n i = 0) ∨
        ((∀ n, 0 < ev n i) ∧ Tendsto (fun n ↦ ev n i) atTop (𝓝 0) ∧
          Tendsto (fun n ↦ a n i) atTop (𝓝 (α i)) ∧ α i ≠ 1) := by
    rcases hOmit i hi with hz | ⟨hp, hn⟩
    · exact Or.inl hz
    · refine Or.inr ⟨hp, ?_, hLim i, ?_⟩
      · apply hConst (fun u ↦ u i) 0 (continuous_apply i)
        intro u hu
        obtain ⟨φ, hφ, hφu⟩ := (hSub u).1 hu
        have hNonneg : 0 ≤ u i := (hKB hu i (Set.mem_univ _)).1
        exact le_antisymm (not_lt.mp (fun hp' ↦ hi (hSupport u φ hφ hφu i hp'))) hNonneg
      · intro heq
        have ha : q i ^ 2 = h * h :=
          (div_eq_iff (mul_ne_zero hh.ne' hh.ne')).1 heq |>.trans (one_mul _)
        exact hn (by simpa only [pow_two] using ha)
  refine ⟨?_, geometricOmittedWeightMass S ev a α (fun n i ↦ hw _ i) (fun n ↦ hs _) hUpd hOmitData,
    hSupport⟩
  intro i hi
  have hRatio (n : ℕ) : w (2 * (n + 1)) i / w (2 * n) i = a n i := by
    rw [hUpd n i, mul_comm, mul_div_cancel_right₀ _ (hPos n i hi).ne']
  rw [show (fun n ↦ w (2 * (n + 1)) i / w (2 * n) i) = fun n ↦ a n i from funext hRatio]
  have hα : α i = 1 := by
    change q i ^ 2 / (h * h) = 1
    rw [hRet i hi, pow_two, div_self (mul_ne_zero hh.ne' hh.ne')]
  rw [← hα]
  exact hLim i

end RestartedCG
