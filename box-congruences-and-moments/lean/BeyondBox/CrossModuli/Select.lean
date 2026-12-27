module

public import BeyondBox.CrossModuli.Choose

/-!
# Lower bound after both prime restrictions
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossModuli

open scoped Topology


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def survivors (L : ℕ) (T : ι → ℝ) := (cart L T).filter Independent

variable {r : ι → ℕ → ℕ} {L : ℕ} {T : ι → ℝ} {x : ι → ℕ}

theorem rough_at (hx : x ∈ cart L T) (i) : Rough L (x i) :=
  (mem_dyad.mp (Fintype.mem_piFinset.mp hx i)).1

theorem above (hx : x ∈ cart L T) {p} (hp : p ∈ primes x) : p.Prime ∧ L < p := by
  obtain ⟨h,hp,_⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨i,_,hi⟩ := (h.prime.dvd_finsetProd_iff _).mp hp
  exact ⟨h,(rough_at hx i).2 p (Nat.mem_primeFactors.mpr ⟨h,hi,(rough_at hx i).pos.ne'⟩)⟩

private theorem cover (r : ι → ℕ → ℕ) (hx : x ∈ cart L T) :
    mass r x ≤ (if Independent x then mass r x else 0) +
      ∑ p ∈ (cart L T).biUnion primes, cost r p x := by
  split
  · exact le_add_of_nonneg_right (sum_nonneg fun p _ => cost_nonneg r p x)
  · rename_i h
    rw [zero_add]
    refine le_trans (le_of_not_gt (fun hh => h (cheap r (fun i => (rough_at hx i).pos) hh))) ?_
    exact sum_le_sum_of_subset_of_nonneg (subset_biUnion_of_mem primes hx)
      (fun p _ _ => cost_nonneg r p x)

theorem Family.lower (F : Family r L) (ht : ∀ i, F.M ≤ T i)
    (hp : ∀ i, 0 < T i) (hn : Fintype.card ι ≤ 4) :
    (∏ i, F.c i) * (∏ i, T i) / 2 ≤ ∑ x ∈ survivors L T, mass r x := by
  let S := (cart L T).biUnion primes
  have hs (p) (h : p ∈ S) : p.Prime ∧ L < p := by
    obtain ⟨x,hx,ht⟩ := mem_biUnion.mp h
    exact above hx ht
  have hu : ∑ p ∈ S, ∑ x ∈ cart L T, cost r p x ≤
      416 * (1/1000) * boxMass r L T := by
    refine (sum_le_sum (fun p h => F.cost_bound ht hn (hs p h).1 (hs p h).2)).trans ?_
    rw [← sum_mul, ← mul_sum]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (F.budget.total S (fun p h => (hs p h).2)) (by norm_num)) (box_nonneg ..)
  have hb := sum_le_sum (s := cart L T) (fun _ hx => cover r hx)
  rw [sum_add_distrib, ← sum_filter, sum_comm (s := cart L T) (t := S)] at hb
  change boxMass r L T ≤ (∑ x ∈ survivors L T, mass r x) + _ at hb
  linarith [box_nonneg r L T,F.box_lower ht hp]

end BeyondBox.CrossModuli
