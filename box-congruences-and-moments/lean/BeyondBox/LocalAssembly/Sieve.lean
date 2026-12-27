module

public import BeyondBox.LocalAssembly.Bands

/-!
# Rotating the distinguished coordinate without changing the primary probability
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly


open BeyondBox.LocalTitchmarsh BeyondBox.MarkedComparison BeyondBox.MarkedThreshold
open BeyondBox.SiftTuples Real

variable {ι : Type*} {Q K : ℕ} {I : ι → Segment}

def plan (Q : ℕ) (I : ι → Segment) (D : Layout ι) (L : ℝ) (large : Bool) (i : Option ι) :
    BandPlan ℕ Index where
  a := left Q I i + 1
  b := right Q I i + 1
  j := SiftTuples.sieveOrder L 6
  extra := if large then logPrimes (L / (log L)^2) else ∅
  B := band
  L := lists D i
  ordered := Nat.add_le_add_right (left_le_right _ _ _) 1
  prime := by
    intro p hp
    rcases mem_union.mp hp with h|h
    · obtain ⟨j, _, hj⟩ := mem_biUnion.mp h
      exact (band_mem.mp hj).1
    · split_ifs at h
      · exact (logPrimes_mem.mp h).1
      · exact False.elim (notMem_empty _ h)
  separate := disjoint_bands
  lists := lists_disjoint D i

def width (Q : ℕ) (I : ι → Segment) : Option ι → ℝ
  | none => Q
  | some i => (I i).count

theorem plan_width (hQ : 0 < Q) (D : Layout ι) (L : ℝ) (large : Bool) (i : Option ι) :
    SieveBox.width (plan Q I D L large i) = width Q I i := by
  cases i with
  | none =>
    simp only [SieveBox.width, plan, left, right, width,
      Nat.sub_add_cancel (show 1 ≤ Q from hQ), Nat.sub_add_cancel (show 1 ≤ 2 * Q by omega),
      Nat.cast_mul, Nat.cast_ofNat]
    ring
  | some i =>
    simp only [SieveBox.width, plan, left, right, width, upper, lower, Segment.count,
      Nat.cast_add, Nat.cast_one]
    ring

def swap (l : Option ι) := Equiv.swap (none : Option ι) l

def sieve (Q : ℕ) (I : ι → Segment) (D : Layout ι) (L : ℝ) (l : Option ι) :
    SieveBox ι ℕ Index where
  large := plan Q I D L true l
  rest := fun i => plan Q I D L false (swap l (some i))

variable [Fintype ι]

theorem swap_product (l : Option ι) (f : Option ι → ℝ) :
    f l * (∏ i : ι, f (swap l (some i))) = f none * ∏ i : ι, f (some i) := by
  have h := Equiv.prod_comp (swap l) f
  rw [Fintype.prod_option, Fintype.prod_option] at h
  simpa only [swap, Equiv.swap_apply_left] using h

theorem sieve_size (hQ : 0 < Q) (D : Layout ι) (L : ℝ) (l : Option ι) :
    (sieve Q I D L l).size = (Q:ℝ) * (grid I).card := by
  simp only [SieveBox.size, sieve, plan_width hQ]
  rw [swap_product, grid_card]
  rfl

theorem size_upper (hQ : 0 < Q) (D : Layout ι) (L : ℝ) (l : Option ι)
    (hw : ∀ i, 1 ≤ (I i).width) :
    (sieve Q I D L l).size ≤ (2:ℝ) ^ Fintype.card ι * (Q * realVolume I) := by
  rw [sieve_size hQ, mul_left_comm (2 ^ Fintype.card ι : ℝ)]
  exact mul_le_mul_of_nonneg_left (grid_bound I hw) (Nat.cast_nonneg _)

theorem empty_share (hK : 0 < K) : listShare K 0 = 1 := by
  rw [listShare, sum_eq_single 0]
  · simp
  · intro d _ hd
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hd)]
  · exact fun h => False.elim (h (mem_range.mpr hK))

theorem sieve_share (Q : ℕ) (I : ι → Segment) (D : Layout ι) (L : ℝ)
    (l : Option ι) (hK : 0 < K) :
    (sieve Q I D L l).shareFor K (Sum.inl : Fin 4 → Index) = fairShare (primary D) K := by
  let f (i : Option ι) := ∏ r : Fin 4, listShare K ((lists D i (Sum.inl r)).card)
  change f l * (∏ i, f (swap l (some i))) = _
  rw [swap_product, show f none = 1 by simp [f, lists, empty_share hK], one_mul]
  rfl

variable [Nonempty ι]

theorem plan_fails (hQ : 0 < Q) (D : Layout ι) (hp : 0 < D.Y)
    (ht : ∀ s, D.upper s ≤ log D.Y) (hK : 0 < K)
    (t : State Q I) (ht' : t ∈ bothMiss Q I D K) (L : ℝ) (large : Bool) (i : Option ι) :
    (plan Q I D L large i).failsAll K (t.val i) := by
  refine ⟨?_, (both_iff D hp ht hK t).mp ht' i⟩
  have hi := (Fintype.mem_piFinset.mp
    (show t.val ∈ Fintype.piFinset (axes Q I) from t.property)) i
  rw [axes_eq hQ, mem_Ioc] at hi
  change t.val i ∈ Ico (left Q I i + 1) (right Q I i + 1)
  rw [mem_Ico]
  omega

theorem sieve_fails (hQ : 0 < Q) (D : Layout ι) (hp : 0 < D.Y)
    (ht : ∀ s, D.upper s ≤ log D.Y) (hK : 0 < K) (L : ℝ) (l : Option ι) :
    (∀ t ∈ bothMiss Q I D K, (sieve Q I D L l).large.failsAll K (distinguished l t)) ∧
    (∀ t ∈ bothMiss Q I D K, ∀ i, ((sieve Q I D L l).rest i).failsAll K (remaining l t i)) :=
  ⟨fun t hm => plan_fails hQ D hp ht hK t hm L true l,
    fun t hm i => plan_fails hQ D hp ht hK t hm L false (swap l (some i))⟩

end BeyondBox.LocalAssembly
