import CatchUp.Earlier.DeficitWinningBound
import CatchUp.ExactSumResiduals

/-!
# The reply two below the maximum

After the opening picks `1, N - 2`, the first player can avoid losing for every
`N ≥ 6`. The proof uses the exact-sum residual criterion from
`CatchUp.ExactSumResiduals`. Write `N = m + 4`. Taking the exact deficit
`m + 1` leaves only two possible larger winning openings, `m + 3` and `m + 4`.
The second branch allows a later opening inside the lower interval at `m - 1`.
-/

namespace CatchUp

private def twoUpper (m : ℕ) : Finset ℕ :=
  Finset.Icc 2 m ∪ {m + 3, m + 4}

/-- Apply the exact-sum criterion to a pair with distinguished counter `c`. -/
private theorem nonloss_of_pair {S : Finset ℕ} {d : ℕ} (a c : ℕ)
    (h : a ∈ S ∧ c ∈ S ∧ 0 < a ∧ 0 < c ∧ a ≠ c ∧ a + c = d)
    (hupper : ∀ w ∈ S \ {a, c}, c < w →
      (afterOpening (S \ {a, c}) w).value ≠ .loss) :
    (⟨S, d⟩ : Position).value ≠ .loss := by
  obtain ⟨ha, hc, haPos, hcPos, hac, hsum⟩ := h
  apply Position.value_ne_loss_of_exact_sum_residuals S {a, c} d c (by simp)
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    omega
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact Finset.mem_singleton.mp hx ▸ hc
  · simp [hac, hsum]
  · exact hupper

private theorem nonloss_of_check (p : Position)
    (h : CatchUpSearch.CanAvoidLossClassifier.check .p1 ⟨p, .p1⟩ = true) :
    p.value ≠ .loss := by
  have hs := (CatchUpSearch.CanAvoidLossClassifier.check_eq_true_iff .p1 ⟨p, .p1⟩).mp h
  simpa using (can_avoid_loss_iff_value .p1 ⟨p, .p1⟩).mp hs

private theorem smaller_upper_nonloss (m : ℕ) (hm : 7 ≤ m) :
    (afterOpening (twoUpper m) (m + 3)).value ≠ .loss := by
  apply nonloss_of_pair 3 m
  · simp [twoUpper]
    omega
  intro w hw hlarge
  have heq : w = m + 4 := by simp [twoUpper] at hw; omega
  subst w
  apply nonloss_of_pair 5 (m - 1)
  · simp [twoUpper]
    omega
  intro w hw hlarge
  simp [twoUpper] at hw
  omega

private theorem larger_upper_nonloss (m : ℕ) (hm : 6 ≤ m) :
    (afterOpening (twoUpper m) (m + 4)).value ≠ .loss := by
  apply nonloss_of_pair 4 m
  · simp [twoUpper]
    omega
  intro w hw hlarge
  have heq : w = m + 3 := by simp [twoUpper] at hw; omega
  subst w
  by_cases hsmall : m ≤ 8
  · interval_cases m <;> apply nonloss_of_check <;> decide +kernel
  apply nonloss_of_pair 5 (m - 2)
  · simp [twoUpper]
    omega
  intro u hu hlarge'
  have heq : u = m - 1 := by simp [twoUpper] at hu; omega
  subst u
  apply nonloss_of_pair 2 (m - 3)
  · simp [twoUpper]
    omega
  intro v hv hlarge''
  simp [twoUpper] at hv
  omega

/-- For every `N ≥ 6`, the lower pair-deletion position at `b = N - 2` is nonlosing. -/
theorem pair_deletion_position_third_from_top_value_ne_loss (N : ℕ) (hN : 6 ≤ N) :
    (pairDeletionPosition N 1 (N - 2)).value ≠ .loss := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 4 := ⟨N - 4, by omega⟩
  have hm : 2 ≤ m := by omega
  apply pair_deletion_position_value_ne_loss_of_upper_residuals _ _ (by omega) (by omega)
  intro w hw
  have hset : (((Finset.Icc 1 (m + 4)).erase 1).erase (m + 4 - 2)).erase
      (m + 4 - 2 - 1) = twoUpper m := by
    ext x
    simp [twoUpper]
    omega
  rw [hset]
  have hcases : w = m + 3 ∨ w = m + 4 := by
    rw [Finset.mem_Icc] at hw
    omega
  rcases hcases with rfl | rfl
  · by_cases h : 7 ≤ m
    · exact smaller_upper_nonloss m h
    · interval_cases m <;> apply nonloss_of_check <;> decide +kernel
  · by_cases h : 6 ≤ m
    · exact larger_upper_nonloss m h
    · interval_cases m <;> apply nonloss_of_check <;> decide +kernel

/-- For every legal opening pair `1, N - 2`, the only losing size is five. -/
theorem valueAux_one_third_from_top_ne_loss_iff (N : ℕ) (hN : 4 ≤ N) :
    valueAux (((Finset.Icc 1 N).erase 1).erase (N - 2)) 1 (N - 2) false ≠ .loss ↔
      N ≠ 5 := by
  rw [← Position.value_eq_value_aux _ _ _ (by omega)]
  change (pairDeletionPosition N 1 (N - 2)).value ≠ .loss ↔ N ≠ 5
  by_cases h : 6 ≤ N
  · exact iff_of_true (pair_deletion_position_third_from_top_value_ne_loss N h) (by omega)
  · interval_cases N <;> rw [← Position.eval_eq_value] <;> decide +kernel

end CatchUp
