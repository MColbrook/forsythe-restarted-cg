module

public import RestartedCG.GenericWeightedReturnCompactDomainStatement

@[expose] public section


namespace RestartedCG

theorem genericWeightedReturnCompactDomain : GenericWeightedReturnCompactDomain := by
  intro m raw g K hK hLoc
  classical
  choose r C N hr hC hN hLocal using fun y : K ↦ hLoc y y.2
  let U (y : K) := Metric.ball (y : ℝ × GenericWeightedState m) (r y)
  have hcover : K ⊆ ⋃ i, U i := by
    intro y hy
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩,
      Metric.mem_ball_self (hr ⟨y, hy⟩)⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover U (fun _ ↦ Metric.isOpen_ball) hcover
  let C₀ := ∑ i ∈ T, C i
  let N₀ := max 1 (T.sup N)
  refine ⟨C₀, N₀, Finset.sum_nonneg (fun i _ ↦ hC i), le_max_left _ _, ?_⟩
  intro n hn y hy
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hT hy)
  obtain ⟨hiT, hiy⟩ := Set.mem_iUnion.mp hi
  have hni : N i ≤ n := (Finset.le_sup hiT).trans ((le_max_right _ _).trans hn)
  have hci : C i ≤ C₀ := Finset.single_le_sum (fun j _ ↦ hC j) hiT
  have hBall : y ∈ Metric.closedBall (i : ℝ × GenericWeightedState m) (r i) :=
    Metric.ball_subset_closedBall hiy
  obtain ⟨hA, hv, hd⟩ := hLocal i n hni y hBall
  have hiRow := div_le_div_of_nonneg_right hci (sq_nonneg (n : ℝ))
  exact ⟨hA, hv.trans hiRow, hd.trans hiRow⟩

end RestartedCG
