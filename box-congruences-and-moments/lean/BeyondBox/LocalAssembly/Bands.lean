module

public import BeyondBox.LocalAssembly.Envelope
public import BeyondBox.SiftTuples.Main
public import BeyondBox.LocalTitchmarsh.Savings

/-!
# The same eight lists govern the record and both divisibility sieves
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly


open BeyondBox.LocalTitchmarsh BeyondBox.MarkedComparison BeyondBox.MarkedThreshold
open BeyondBox.SiftTuples Real
open scoped Function

variable {ι : Type*} {X K : ℕ} {L ρ η : ℝ} {α : ι → ℝ}

abbrev Index := Fin 4 ⊕ Fin 4

def lists (D : Layout ι) (j : Option ι) : Index → Finset ℕ :=
  match j with
  | none => fun _ => ∅
  | some i => Sum.elim (fun r => D.indices (false, i, r)) (fun r => D.indices (true, i, r))

def primary (D : Layout ι) (i : ι) (r : Fin 4) := D.indices (false, i, r)

theorem index_unique (D : Layout ι) (i : ι) {j : ℕ} {u v : Index}
    (hu : j ∈ lists D (some i) u) (hv : j ∈ lists D (some i) v) : u = v := by
  have ht : (2:ℝ)^j < (2:ℝ)^(j+1) := by rw [pow_succ]; linarith [pow_pos (by norm_num : (0:ℝ)<2) j]
  cases u <;> cases v <;>
    simp only [lists, Sum.elim_inl, Sum.elim_inr, Layout.indices, mem_filter,
      Layout.lower, Layout.upper, Bool.false_eq_true, ↓reduceIte] at hu hv
  · exact congrArg Sum.inl (Fin.ext (hu.2.1.symm.trans hv.2.1))
  · exact False.elim (ht.not_ge (hu.2.2.2.trans hv.2.2.1))
  · exact False.elim (ht.not_ge (hv.2.2.2.trans hu.2.2.1))
  · exact congrArg Sum.inr (Fin.ext (hu.2.1.symm.trans hv.2.1))

theorem lists_disjoint (D : Layout ι) (j : Option ι) : Pairwise (Disjoint on lists D j) := by
  intro u v huv
  cases j with
  | none => simp [Function.onFun, lists]
  | some i => exact disjoint_left.mpr fun _ hu hv => huv (index_unique D i hu hv)

theorem primary_disjoint (D : Layout ι) (i : ι) : Pairwise (Disjoint on primary D i) := by
  intro u v huv
  exact lists_disjoint D (some i) (show (Sum.inl u : Index) ≠ Sum.inl v from
    fun e => huv (Sum.inl.inj e))

theorem band_limit (hL : 1 ≤ L) (hη : 0 < η) (ha : ∀ i, α i ≤ 1/2)
    (s : Slot ι) : (layout X L ρ η α).upper s ≤ L :=
  (upper_band hL hη ha s).trans
    ((rpow_le_rpow_of_exponent_le hL (show 1/2-η ≤ 1 by linarith)).trans_eq (rpow_one L))

theorem band_same (D : Layout ι) (s : Slot ι) (j : ℕ)
    (hj : j ∈ D.indices s) (hp : 0 < D.Y) (ht : D.upper s ≤ log D.Y) :
    dyadicBand D.Y j = band j := by
  ext p
  rw [dyadicBand, mem_filter, band_mem, mem_Icc]
  refine and_iff_right_of_imp fun h => ⟨h.1.pos, ?_⟩
  have hb := (mem_filter.mp hj).2.2.2
  exact Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr h.1.pos)
    (Nat.cast_pos.mpr hp)).mp (h.2.2.trans (hb.trans ht)))

theorem occupied_same (D : Layout ι) (s : Slot ι) (n : ℕ) (hp : 0 < D.Y)
    (ht : D.upper s ≤ log D.Y) :
    MarkedComparison.occupied (D.indices s) (dyadicBand D.Y) n =
      (D.indices s).filter fun j => ¬emptyBand band j n := by
  ext j
  simp only [MarkedComparison.occupied, mem_filter]
  refine and_congr_right fun hj => ?_
  rw [band_same D s j hj hp ht]
  simp only [hits, Finset.Nonempty, mem_filter, emptyBand, not_forall, not_not, exists_prop]

variable [Fintype ι] [Nonempty ι] {I : ι → Segment} {Q : ℕ}

def firstMiss (Q : ℕ) (I : ι → Segment) (D : Layout ι) (K : ℕ) :=
  univ.filter fun t : State Q I => (D.search K).failed (Slot.block ι false) t.val

def bothMiss (Q : ℕ) (I : ι → Segment) (D : Layout ι) (K : ℕ) :=
  univ.filter fun t : State Q I => (D.search K).failed (D.search K).lists t.val

theorem both_subset (Q : ℕ) (I : ι → Segment) (D : Layout ι) (K : ℕ) :
    bothMiss Q I D K ⊆ firstMiss Q I D K := by
  intro t ht
  simp only [bothMiss, firstMiss, mem_filter, mem_univ, true_and,
    D.failed_both, D.failed] at ht ⊢
  exact ht false

theorem first_iff (D : Layout ι) (hp : 0 < D.Y) (ht : ∀ s, D.upper s ≤ log D.Y)
    (t : State Q I) : t ∈ firstMiss Q I D K ↔
      ∀ i r, ((primary D i r).filter fun j => ¬emptyBand band j (t.val (some i))).card < K := by
  simp only [firstMiss, mem_filter, mem_univ, true_and, D.failed]
  refine forall_congr' fun i => forall_congr' fun r => ?_
  rw [Layout.observed, occupied_same D _ _ hp (ht _)]
  rfl

theorem both_iff (D : Layout ι) (hp : 0 < D.Y) (ht : ∀ s, D.upper s ≤ log D.Y)
    (hK : 0 < K) (t : State Q I) : t ∈ bothMiss Q I D K ↔
      ∀ i r, ((lists D i r).filter fun j => ¬emptyBand band j (t.val i)).card < K := by
  simp only [bothMiss, mem_filter, mem_univ, true_and, D.failed_both]
  have he (b : Bool) (i : ι) (r : Fin 4) :
      D.observed t.val (b,i,r) =
      (D.indices (b,i,r)).filter fun j => ¬emptyBand band j (t.val (some i)) :=
    occupied_same D _ _ hp (ht _)
  simp_rw [he]
  constructor
  · intro h i r
    cases i with
    | none => simpa [lists] using hK
    | some i =>
      cases r with
      | inl r => exact h false i r
      | inr r => exact h true i r
  · intro h b i r
    cases b with
    | false => exact h (some i) (Sum.inl r)
    | true => exact h (some i) (Sum.inr r)

end BeyondBox.LocalAssembly
