module

public import RestartedCG.AnalyticInsertionJetStatement

@[expose] public section


namespace RestartedCG

open Filter ProofProject
open scoped Topology

theorem analyticInsertionJet : AnalyticInsertionJet := by
  intro E _ _ F p₀ hF
  let zeroFace (x : E × ℝ) : E × ℝ := (x.1, 0)
  let defect (x : E × ℝ) := F x - F (zeroFace x)
  have hFace : AnalyticAt ℝ zeroFace (p₀, (0 : ℝ)) := analyticAt_fst.prod analyticAt_const
  have hF' : AnalyticAt ℝ F (zeroFace (p₀, (0 : ℝ))) := hF
  have hDef : AnalyticAt ℝ defect (p₀, (0 : ℝ)) := hF.sub (hF'.comp hFace)
  have hDefZero : ∀ᶠ p in 𝓝 p₀, defect (p, 0) = 0 :=
    Eventually.of_forall fun _ ↦ sub_self _
  obtain ⟨J, hJ, hEq⟩ := exists_analyticAt_eq_coordinate_mul_of_eventually_face_zero_at hDef hDefZero
  have hIdent : ∀ᶠ x in 𝓝 (p₀, (0 : ℝ)), F x = F (x.1, 0) + x.2 * J x := by
    filter_upwards [hEq] with x hx
    exact (sub_eq_iff_eq_add.mp hx).trans (add_comm _ _)
  refine ⟨J, hJ, hIdent, ?_⟩
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hIdent
  have hAtFace : Tendsto (fun p : E ↦ (p, (0 : ℝ))) (𝓝 p₀) (𝓝 (p₀, (0 : ℝ))) :=
    continuousAt_id.prodMk continuousAt_const
  filter_upwards [hU, hAtFace.eventually hJ.eventually_analyticAt] with p hp hJp
  have hLine : AnalyticAt ℝ (fun r : ℝ ↦ J (p, r)) 0 := by
    have hSlice : AnalyticAt ℝ (fun r : ℝ ↦ (p, r)) 0 := analyticAt_const.prod analyticAt_id
    exact hJp.comp hSlice
  have hDeriv := (((hasDerivAt_id (x := (0 : ℝ))).mul hLine.differentiableAt.hasDerivAt).const_add
    (F (p, 0)))
  have hDeriv' : HasDerivAt (fun r : ℝ ↦ F (p, 0) + r * J (p, r)) (J (p, 0)) 0 := by
    simpa only [Pi.mul_apply, id_eq, one_mul, zero_mul, add_zero] using hDeriv
  refine hDeriv'.congr_of_eventuallyEq ?_
  filter_upwards [hV] with r hr
  exact hUV ⟨hp, hr⟩

end RestartedCG
