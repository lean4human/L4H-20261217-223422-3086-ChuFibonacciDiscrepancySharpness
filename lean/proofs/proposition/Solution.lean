-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Combinatorics.ExtremalDensity.ChuFibonacciSharpness

/- The root construction follows the Trureturing contributors (Apache-2.0),
   ChuFibonacciSharpness.lean, lines 530 and 548–562 at the revision above. -/
private theorem chuSharpnessRootExists :
    ∃ α : ℝ, α ∈ Set.Ioo 0 1 ∧ α ^ 2 * (2 - α) = 1 / 2 := by
  let threshold (t : ℝ) : ℝ := t ^ 2 * (2 - t)
  have hcont : Continuous threshold :=
    (continuous_id.pow 2).mul (continuous_const.sub continuous_id)
  have hhalf : (1 / 2 : ℝ) ∈ Set.Icc (threshold 0) (threshold 1) := by
    norm_num [threshold]
  obtain ⟨t, ht, he⟩ :=
    intermediate_value_Icc (zero_le_one (α := ℝ)) hcont.continuousOn hhalf
  have htIoo : t ∈ Set.Ioo 0 1 := by
    constructor
    · refine lt_of_le_of_ne ht.1 ?_
      intro h
      subst t
      norm_num [threshold] at he
    · refine lt_of_le_of_ne ht.2 ?_
      intro h
      subst t
      norm_num [threshold] at he
  exact ⟨t, htIoo, he⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  -- The pinned claim and its disproof are at lines 599–603.
  refine D5.S3.Combinatorics.ExtremalDensity.ChuFibonacciSharpness.result ?_
  unfold D5.S3.Combinatorics.ExtremalDensity.ChuFibonacciSharpness.claim
  -- The infima use the same domain and ratios. Proof irrelevance identifies the
  -- two choices from the same root predicate (upstream lines 244–258, 567–571).
  with_unfolding_all change ChuBeta = 1 - Classical.choose chuSharpnessRootExists
  have hroot := Classical.choose_spec chuSharpnessRootExists
  exact h _ hroot.1 hroot.2
