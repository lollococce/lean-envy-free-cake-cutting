import LeanCake.Tools

/-!
# Theorem 1: cut-and-choose (two agents)

Agent 0 cuts the cake at a point x where she values the left part [0,x] at exactly 1/2
(this x exists by the intermediate value theorem). Agent 1 takes whichever part she prefers;
agent 0 gets the other one. Nobody envies anybody.

We also prove that envy-freeness implies proportionality for complete allocations.
-/

open MeasureTheory Set
open scoped ENNReal

namespace Cake

/-- **Cut and choose.** For any two valuations, there is a knife position x ∈ [0,1] that agent 0
considers a fair halving, and an envy-free allocation that gives the two sides of the cut
[0,x] and (x,1] to the two agents. -/
theorem cut_and_choose (v : Fin 2 → Valuation) :
    ∃ x ∈ cake, (v 0).μ (cake ∩ Iic x) = 1 / 2 ∧
      ∃ A : Allocation 2, EnvyFree v A ∧
        (A.piece = ![cake \ Iic x, cake ∩ Iic x] ∨ A.piece = ![cake ∩ Iic x, cake \ Iic x]) := by
  obtain ⟨x, hx, hL⟩ := exists_cut (v 0).μ (S := cake) subset_rfl (c := 1 / 2)
    (by rw [(v 0).cake_eq_one]; exact ENNReal.half_le_self)
  have hR : (v 0).μ (cake \ Iic x) = 1 / 2 := by
    have h := measure_split (v 0).μ cake x
    rw [hL, (v 0).cake_eq_one] at h
    have h2 : (1 : ℝ≥0∞) / 2 + 1 / 2 = 1 := ENNReal.add_halves 1
    exact (ENNReal.add_right_inj (a := 1 / 2) (by simp)).1 (h.trans h2.symm)
  have hP := isPartition_split cake measurableSet_cake x
  refine ⟨x, hx, hL, ?_⟩
  by_cases h : (v 1).μ (cake \ Iic x) ≤ (v 1).μ (cake ∩ Iic x)
  · refine ⟨⟨![cake \ Iic x, cake ∩ Iic x], hP.swap⟩, ?_, Or.inl rfl⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hL, hR, h]
  · refine ⟨⟨![cake ∩ Iic x, cake \ Iic x], hP⟩, ?_, Or.inr rfl⟩
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hL, hR, (not_le.1 h).le]

/-- Two agents: an envy-free allocation always exists. -/
theorem exists_envyFree_two (v : Fin 2 → Valuation) : ∃ A : Allocation 2, EnvyFree v A := by
  obtain ⟨-, -, -, A, hA, -⟩ := cut_and_choose v
  exact ⟨A, hA⟩

/-- The values of all pieces of an allocation add up to 1, for every agent. -/
lemma sum_piece_eq_one {n : ℕ} (w : Valuation) (A : Allocation n) :
    ∑ j, w.μ (A.piece j) = 1 := by
  rw [← w.cake_eq_one, ← A.isPartition.2.2, measure_iUnion A.isPartition.2.1 A.isPartition.1,
    tsum_fintype]

/-- For allocations of the whole cake, envy-free implies proportional. -/
theorem EnvyFree.proportional {n : ℕ} {v : Fin n → Valuation} {A : Allocation n}
    (h : EnvyFree v A) : Proportional v A := by
  intro i
  have h1 : (1 : ℝ≥0∞) ≤ n * (v i).μ (A.piece i) := by
    calc (1 : ℝ≥0∞) = ∑ j, (v i).μ (A.piece j) := (sum_piece_eq_one (v i) A).symm
      _ ≤ ∑ _j : Fin n, (v i).μ (A.piece i) := Finset.sum_le_sum fun j _ => h i j
      _ = n * (v i).μ (A.piece i) := by simp
  rw [ENNReal.inv_le_iff_le_mul (by simp) (by simp)]
  exact h1

end Cake
