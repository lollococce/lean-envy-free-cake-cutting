import Mathlib

/-!
# Cake cutting on [0,1]: basic definitions

* The cake is the unit interval [0,1] in ℝ.
* A valuation is a probability measure on ℝ that puts all its mass on [0,1]
  and is nonatomic: every single point is worth 0 (Mathlib's `NullSingletonClass`).
  On the Borel sets of ℝ this is the usual "nonatomic" hypothesis of cake cutting.
* An allocation of the cake to n agents is a family of measurable pieces,
  pairwise disjoint, whose union is exactly the cake.
-/

open MeasureTheory Set ProbabilityTheory Filter Topology
open scoped ENNReal

namespace Cake

/-- The cake: the unit interval [0,1]. -/
def cake : Set ℝ := Icc 0 1

lemma measurableSet_cake : MeasurableSet cake := measurableSet_Icc

/-- An agent's valuation: an atomless probability measure on ℝ concentrated on the cake. -/
structure Valuation where
  /-- The underlying measure. `μ A` is how much the agent values the piece `A`. -/
  μ : Measure ℝ
  isProb : IsProbabilityMeasure μ
  noAtoms : NullSingletonClass μ
  /-- The whole cake is worth 1 (so everything outside it is worth 0). -/
  cake_eq_one : μ cake = 1

attribute [instance] Valuation.isProb Valuation.noAtoms

/-- `IsPartition S P`: the measurable sets `P i` are pairwise disjoint and their union is `S`. -/
def IsPartition {ι : Type*} (S : Set ℝ) (P : ι → Set ℝ) : Prop :=
  (∀ i, MeasurableSet (P i)) ∧ Pairwise (Function.onFun Disjoint P) ∧ (⋃ i, P i) = S

/-- An allocation of the cake to n agents: agent `i` receives `piece i`;
the pieces are measurable, pairwise disjoint and together form exactly the cake. -/
structure Allocation (n : ℕ) where
  piece : Fin n → Set ℝ
  isPartition : IsPartition cake piece

lemma Allocation.measurable {n : ℕ} (A : Allocation n) (i : Fin n) :
    MeasurableSet (A.piece i) :=
  A.isPartition.1 i

lemma Allocation.subset {n : ℕ} (A : Allocation n) (i : Fin n) : A.piece i ⊆ cake := by
  rw [← A.isPartition.2.2]; exact subset_iUnion _ i

/-- Envy-free: every agent values her own piece at least as much as anyone else's piece. -/
def EnvyFree {n : ℕ} (v : Fin n → Valuation) (A : Allocation n) : Prop :=
  ∀ i j, (v i).μ (A.piece j) ≤ (v i).μ (A.piece i)

/-- Proportional: every agent values her own piece at least 1/n. -/
def Proportional {n : ℕ} (v : Fin n → Valuation) (A : Allocation n) : Prop :=
  ∀ i, (n : ℝ≥0∞)⁻¹ ≤ (v i).μ (A.piece i)

/-! ### Sanity check: the hypotheses are satisfiable (length on [0,1]). -/

/-- The uniform valuation (Lebesgue length on [0,1]), showing `Valuation` is not vacuous. -/
noncomputable def uniform : Valuation where
  μ := volume.restrict cake
  isProb := ⟨by simp [cake]⟩
  noAtoms := inferInstance
  cake_eq_one := by simp [cake]

/-! ### The intermediate value lemma for atomless measures -/

/-- The CDF of an atomless probability measure on ℝ is continuous. -/
lemma continuous_cdf_of_noAtoms (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] :
    Continuous (cdf ν) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [continuousAt_iff_continuous_left_right]
  refine ⟨?_, (cdf ν).right_continuous x⟩
  rw [← continuousWithinAt_Iio_iff_Iic, (cdf ν).mono.continuousWithinAt_Iio_iff_leftLim_eq]
  have h := (cdf ν).measure_singleton x
  rw [measure_cdf, MeasureTheory.measure_singleton] at h
  have h1 : cdf ν x - Function.leftLim (cdf ν) x ≤ 0 := ENNReal.ofReal_eq_zero.1 h.symm
  have h2 : Function.leftLim (cdf ν) x ≤ cdf ν x := (cdf ν).mono.leftLim_le le_rfl
  linarith

/-- **Cutting lemma.** For a finite atomless measure μ and a measurable piece S ⊆ [0,1],
every value c between 0 and μ S is attained by the part of S left of some knife
position x ∈ [0,1]. -/
lemma exists_cut (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] {S : Set ℝ}
    (hSc : S ⊆ cake) {c : ℝ≥0∞} (hc : c ≤ μ S) :
    ∃ x ∈ cake, μ (S ∩ Iic x) = c := by
  have h0 : μ (S ∩ Iic 0) = 0 := by
    apply measure_mono_null _ (measure_singleton (0 : ℝ))
    intro y hy
    have := hSc hy.1
    simp only [cake, mem_Icc] at this
    simp only [mem_singleton_iff]
    exact le_antisymm hy.2 this.1
  have h1 : μ (S ∩ Iic 1) = μ S := by
    congr 1
    exact inter_eq_left.2 fun y hy => (hSc hy).2
  by_cases hS0 : μ S = 0
  · exact ⟨0, by simp [cake], by rw [h0]; exact (nonpos_iff_eq_zero.1 (hS0 ▸ hc)).symm⟩
  set a := μ S with ha
  have haT : a ≠ ⊤ := measure_ne_top μ S
  let ν : Measure ℝ := a⁻¹ • μ.restrict S
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      smul_eq_mul]
    exact ENNReal.inv_mul_cancel hS0 haT⟩
  have : NullSingletonClass ν := ⟨fun x => by
    simp only [ν, smul_apply, smul_eq_mul]
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    rw [measure_mono_null inter_subset_left (measure_singleton x), mul_zero]⟩
  have hF : ∀ x, μ (S ∩ Iic x) = a * ENNReal.ofReal (cdf ν x) := by
    intro x
    rw [ofReal_cdf]
    simp only [ν, smul_apply, smul_eq_mul]
    rw [Measure.restrict_apply measurableSet_Iic, ← mul_assoc, ENNReal.mul_inv_cancel hS0 haT,
      one_mul, inter_comm]
  have hcont : Continuous fun x => μ (S ∩ Iic x) := by
    simp_rw [hF]
    exact (ENNReal.continuous_const_mul haT).comp
      (ENNReal.continuous_ofReal.comp (continuous_cdf_of_noAtoms ν))
  have hmem : c ∈ Icc (μ (S ∩ Iic 0)) (μ (S ∩ Iic 1)) := by
    rw [h0, h1]; exact ⟨bot_le, hc⟩
  obtain ⟨x, hx, hxc⟩ := intermediate_value_Icc (zero_le_one' ℝ) hcont.continuousOn hmem
  exact ⟨x, hx, hxc⟩

end Cake
