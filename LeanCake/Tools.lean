import LeanCake.Basic

/-!
# Tools: partitions, splitting a piece, choosing favourite pieces
-/

open MeasureTheory Set
open scoped ENNReal

namespace Cake

variable {ι : Type*}

lemma IsPartition.subset {S : Set ℝ} {P : ι → Set ℝ} (h : IsPartition S P) (i : ι) :
    P i ⊆ S := by
  rw [← h.2.2]; exact subset_iUnion _ i

/-- Pieces of a partition of a measurable set are measured additively: the pieces of two
partitions of disjoint sets can be merged index-wise. -/
lemma IsPartition.union {S T : Set ℝ} {P Q : ι → Set ℝ} (hP : IsPartition S P)
    (hQ : IsPartition T Q) (hST : Disjoint S T) :
    IsPartition (S ∪ T) (fun i => P i ∪ Q i) := by
  refine ⟨fun i => (hP.1 i).union (hQ.1 i), ?_, ?_⟩
  · intro i j hij
    simp only [Function.onFun]
    refine Disjoint.union_left (Disjoint.union_right (hP.2.1 hij) ?_)
      (Disjoint.union_right ?_ (hQ.2.1 hij))
    · exact hST.mono (hP.subset i) (hQ.subset j)
    · exact hST.symm.mono (hQ.subset i) (hP.subset j)
  · rw [iUnion_union_distrib, hP.2.2, hQ.2.2]

/-- Relabelling the pieces of a partition by a permutation gives a partition. -/
lemma IsPartition.comp_perm {S : Set ℝ} {P : ι → Set ℝ} (h : IsPartition S P)
    (σ : Equiv.Perm ι) : IsPartition S (P ∘ σ) := by
  refine ⟨fun i => h.1 (σ i), fun i j hij => h.2.1 (σ.injective.ne hij), ?_⟩
  rw [← h.2.2]
  exact σ.surjective.iUnion_comp P

/-- A measurable set split by a knife at x. -/
lemma isPartition_split (S : Set ℝ) (hS : MeasurableSet S) (x : ℝ) :
    IsPartition S ![S ∩ Iic x, S \ Iic x] := by
  refine ⟨?_, ?_, ?_⟩
  · intro i; fin_cases i
    · exact hS.inter measurableSet_Iic
    · exact hS.diff measurableSet_Iic
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · exact disjoint_sdiff_inter.symm.mono_left (by rfl) |>.mono_left (by
        intro y hy; exact ⟨hy.1, hy.2⟩) |>.mono_right (by intro y hy; exact hy)
    · exact disjoint_sdiff_inter.mono_right (by intro y hy; exact ⟨hy.1, hy.2⟩)
  · ext y
    simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      mem_inter_iff, mem_sdiff, mem_Iic]
    tauto

lemma IsPartition.swap {S A B : Set ℝ} (h : IsPartition S ![A, B]) : IsPartition S ![B, A] := by
  have := h.comp_perm (Equiv.swap 0 1)
  convert this using 1
  funext i; fin_cases i <;> rfl

/-- Additivity of a measure over the two parts of a knife cut. -/
lemma measure_split (μ : Measure ℝ) (S : Set ℝ) (x : ℝ) :
    μ (S ∩ Iic x) + μ (S \ Iic x) = μ S :=
  measure_inter_add_sdiff S measurableSet_Iic

/-- Any atomless finite measure can split a measurable piece of the cake into three parts of
equal value (two knife cuts). -/
lemma exists_thirds (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] {S : Set ℝ}
    (hS : MeasurableSet S) (hSc : S ⊆ cake) :
    ∃ X : Fin 3 → Set ℝ, IsPartition S X ∧ ∀ k, μ (X k) = μ S / 3 := by
  set a := μ S
  have haT : a ≠ ⊤ := measure_ne_top μ S
  have h3T : a / 3 ≠ ⊤ := ENNReal.div_ne_top haT (by norm_num)
  have hthirds : a / 3 + a / 3 + a / 3 = a := ENNReal.add_thirds a
  obtain ⟨x, -, hx⟩ := exists_cut μ hSc (c := a / 3) (le_add_self.trans_eq hthirds)
  set S' := S \ Iic x
  have hS' : μ S' = a / 3 + a / 3 := by
    have := measure_split μ S x
    rw [hx] at this
    have h2 : a / 3 + (a / 3 + a / 3) = a := by rw [← add_assoc]; exact hthirds
    exact (ENNReal.add_right_inj h3T).1 (this.trans h2.symm)
  obtain ⟨y, -, hy⟩ := exists_cut μ (S := S') (sdiff_subset.trans hSc) (c := a / 3)
    (by rw [hS']; exact le_add_self)
  have hz : μ (S' \ Iic y) = a / 3 := by
    have := measure_split μ S' y
    rw [hy, hS'] at this
    exact (ENNReal.add_right_inj h3T).1 this
  refine ⟨![S ∩ Iic x, S' ∩ Iic y, S' \ Iic y], ⟨?_, ?_, ?_⟩, ?_⟩
  · intro i; fin_cases i
    · exact hS.inter measurableSet_Iic
    · exact (hS.diff measurableSet_Iic).inter measurableSet_Iic
    · exact (hS.diff measurableSet_Iic).diff measurableSet_Iic
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    fin_cases i <;> fin_cases j <;> simp [S'] at hij ⊢ <;> intros <;> linarith
  · ext z
    simp only [S', mem_iUnion, Fin.exists_fin_succ, IsEmpty.exists_iff, or_false]
    by_cases h1 : z ≤ x <;> by_cases h2 : z ≤ y <;> by_cases hz : z ∈ S <;> simp [h1, h2, hz]
  · intro k; fin_cases k
    · exact hx
    · exact hy
    · exact hz

/-- Two prescribed agents can be sent to two prescribed (distinct) pieces by a permutation. -/
lemma exists_perm_fin3 : ∀ a b p q : Fin 3, a ≠ b → p ≠ q →
    ∃ σ : Equiv.Perm (Fin 3), σ a = p ∧ σ b = q := by
  decide

lemma fin3_cases_of_ne {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (i : Fin 3) :
    i = a ∨ i = b ∨ i = c := by
  revert a b c i; decide

/-- Some piece is a favourite. -/
lemma exists_max_fin3 (f : Fin 3 → ℝ≥0∞) : ∃ p, ∀ k, f k ≤ f p := by
  obtain ⟨p, hp⟩ := Finite.exists_max f
  exact ⟨p, hp⟩

/-- Among the pieces other than p, some piece is a favourite. -/
lemma exists_max_ne_fin3 (f : Fin 3 → ℝ≥0∞) (p : Fin 3) : ∃ q, q ≠ p ∧ ∀ k, k ≠ p → f k ≤ f q := by
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image (Finset.univ.erase p) f
    ⟨p + 1, by simp⟩
  exact ⟨q, (Finset.mem_erase.1 hq).1, fun k hk => hmax k (by simp [hk])⟩

end Cake
