module

public import BeyondBox.BilliardTable.Pool

/-!
# Truncating a product and bounding its logarithmic height
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

variable {m l : ℕ} {T C : ℝ} {a : ℕ}

def kept (T : ℝ) (l a : ℕ) :=
  a.primeFactors.filter fun p : ℕ => log p < binScale T (l+1)

def part (T : ℝ) (l a : ℕ) := ∏ p ∈ kept T l a, p

def rest (T : ℝ) (l a : ℕ) := ∏ p ∈ a.primeFactors \ kept T l a, p

theorem part_mul (T : ℝ) (l : ℕ) (ha : Squarefree a) :
    part T l a * rest T l a = a := by
  rw [part, rest, mul_comm, prod_sdiff (show kept T l a ⊆ a.primeFactors from filter_subset _ _),
    Nat.prod_primeFactors_of_squarefree ha]

theorem part_factors (T : ℝ) (l a : ℕ) : (part T l a).primeFactors = kept T l a :=
  Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1

theorem rest_rough (hT : 0 < T) (l a : ℕ) :
    Rough (exp (binScale T l)) (rest T l a) := by
  let S := a.primeFactors \ kept T l a
  have hp : ∀ p ∈ S, Nat.Prime p :=
    fun p hp => Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
  have hr : 0 < rest T l a := prod_pos fun p h => (hp p h).pos
  intro p pp hd
  have he : p ∈ (rest T l a).primeFactors := Nat.mem_primeFactors.mpr ⟨pp,hd,hr.ne'⟩
  rw [rest, Nat.primeFactors_prod hp] at he
  obtain ⟨ha,hn⟩ := mem_sdiff.mp he
  have hu : binScale T (l+1) ≤ log p :=
    le_of_not_gt fun h => hn (mem_filter.mpr ⟨ha,h⟩)
  rw [binScale_succ] at hu
  exact (lt_log_iff_exp_lt (by exact_mod_cast pp.pos)).mp
    (by linarith [binScale_pos hT l])

theorem part_support (mt : Mertens) (hT : Wide T) (ha : (bins mt hT.large m).supported a)
    (l : ℕ) : (bins mt hT.large l).supported (part T l a) := by
  intro p hp
  rw [part_factors] at hp
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
  obtain ⟨j,hj⟩ := ha p h₁
  have hj' : j.val < l := by
    by_contra! hh
    have hle := binScale_mono (by linarith [hT.large] : 0 ≤ T) (Nat.add_le_add_right hh 1)
    exact (h₂.trans_le hle).not_ge (mem_segment.mp hj).2.1
  exact ⟨⟨j.val,hj'⟩,hj⟩

def truncate (hl : l ≤ m) (n : Counts m) : Counts l :=
  fun i => n (Fin.castLE hl i)

theorem part_counts (mt : Mertens) (hT : Wide T) (hl : l ≤ m) (a : ℕ) :
    (bins mt hT.large l).counts (part T l a) =
    truncate hl ((bins mt hT.large m).counts a) := by
  funext j
  change (bin T j.val ∩ (part T l a).primeFactors).card = (bin T j.val ∩ a.primeFactors).card
  rw [part_factors]
  congr 1
  ext p
  simp only [mem_inter, kept, mem_filter]
  refine ⟨fun h => ⟨h.1,h.2.1⟩, fun h => ⟨h.1,h.2,?_⟩⟩
  exact (mem_segment.mp h.1).2.2.trans_le (binScale_mono (by linarith [hT.large] : 0 ≤ T)
    (Nat.add_le_add_right j.isLt 1))

theorem truncate_used (hl : l ≤ m) (n : Counts m) {i : ℕ} (hi : i ≤ l) :
    used (truncate hl n) i = used n i := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hl
  exact used_front n hi

theorem restricted_part (mt : Mertens) (hT : Wide T) (hl : l ≤ m)
    (ha : Class (bins mt hT.large m) C a) :
    Restricted m C ((bins mt hT.large l).counts (part T l a)) := by
  rw [part_counts mt hT hl]
  constructor
  · intro j hj
    rw [truncate_used hl _ hj]
    exact ha.2.2.1.1.1 j (hj.trans hl)
  intro j hj
  rw [height, truncate_used hl _ hj]
  exact ha.2.2.1.1.2 j (hj.trans hl)

theorem part_zero (mt : Mertens) (hT : Wide T) (ha : (bins mt hT.large m).supported a) :
    part T 0 a = 1 := by
  have he : kept T 0 a = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    have hh := part_support mt hT ha 0 p (by rwa [part_factors])
    obtain ⟨i,_⟩ := hh
    exact Fin.elim0 i
  rw [part, he, prod_empty]

theorem small_primes (mt : Mertens) (hT : Wide T)
    (ha : (bins mt hT.large m).supported a) (ha₀ : 0 < a) :
    ∀ p : ℕ, Nat.Prime p → p ∣ a → (p : ℝ) ≤ exp (binScale T (m+1)) := by
  intro p hp hd
  obtain ⟨j,hj⟩ := ha p (Nat.mem_primeFactors.mpr ⟨hp,hd,ha₀.ne'⟩)
  exact (log_le_iff_le_exp (by exact_mod_cast hp.pos)).mp
    ((mem_segment.mp hj).2.2.le.trans (binScale_mono (by linarith [hT.large] : 0 ≤ T)
      (Nat.add_le_add_right j.isLt 1)))

end BeyondBox.BilliardTable

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

variable {m l : ℕ} {T C : ℝ} {a : ℕ}

def heightConstant (C : ℝ) := 16 * (C+2)

def expense (T C : ℝ) (m j : ℕ) :=
  (1 + C + (1/20 : ℝ) * (↑(m-j : ℕ) : ℝ)) * binScale T (j+1+1)

theorem expense_sum (hT : 0 < T) (hC : 1 ≤ C) (hl : l ≤ m) :
    ∑ j ∈ range l, expense T C m j ≤
      8 * (C+2) * (2 + (↑(m-l : ℕ) : ℝ)) * binScale T l := by
  induction l with
  | zero =>
    have hc : 0 < C := by linarith
    have hp := binScale_pos hT 0
    rw [sum_range_zero]
    positivity
  | succ l ih =>
    rw [sum_range_succ]
    refine (add_le_add_left (ih (by omega)) _).trans ?_
    have he : (↑(m-l : ℕ) : ℝ) = (↑(m-(l+1) : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show m-l = (m-(l+1)) + 1 by omega)
    rw [expense, binScale_succ T (l+1), binScale_succ T l, he]
    have hr := Nat.cast_nonneg (α := ℝ) (m-(l+1))
    have hx := binScale_pos hT l
    have hineq : 8 * (C+2) * (2 + ((↑(m-(l+1) : ℕ) : ℝ) + 1)) +
        (1+C + (1/20) * ((↑(m-(l+1) : ℕ) : ℝ) + 1)) * 4 ≤
        8 * (C+2) * (2 + (↑(m-(l+1) : ℕ) : ℝ)) * 2 := by
      nlinarith
    linarith only [mul_le_mul_of_nonneg_right hineq hx.le]

theorem log_product (mt : Mertens) (hT : Wide T)
    (ha : Squarefree a) (hs : (bins mt hT.large l).supported a)
    (hr : Restricted m C ((bins mt hT.large l).counts a)) :
    log a ≤ ∑ j ∈ range l, expense T C m j := by
  let D := bins mt hT.large l
  let n := D.counts a
  obtain ⟨w,hi,hw⟩ := D.ordered hs ha
  have h : Divisor.ListOf (D.picked n w) := ⟨D.prime_at n w,hi⟩
  rw [← hw, Buckets.output, h.log_sum, Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  refine sum_le_sum fun j _ => ?_
  have hc : (n j:ℝ) ≤ 1 + C + (1/20 : ℝ) * (↑(m-j.val : ℕ) : ℝ) := by
    have hn : (n j:ℝ) ≤ height n j.val + 1 := by exact_mod_cast hr.1.jump j
    have hh : (height n j.val:ℝ) ≤ C + (1/20 : ℝ) * (↑(m-j.val : ℕ) : ℝ) :=
      hr.2 j.val j.isLt.le
    linarith
  have he (k : Fin (n j)) (_ : k ∈ univ) :
      log (D.picked n w ⟨j,k⟩) ≤ binScale T (j.val+1+1) :=
    (mem_segment.mp (w j k).property).2.2.le
  refine (sum_le_card_nsmul _ _ _ he).trans ?_
  rw [nsmul_eq_mul,card_univ,Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right hc (binScale_pos (by linarith [hT.large]) _).le

theorem prefix_height (mt : Mertens) (hT : Wide T) (hC : 1 ≤ C)
    (hl : l ≤ m) (ha : Squarefree a) (hs : (bins mt hT.large l).supported a)
    (hr : Restricted m C ((bins mt hT.large l).counts a)) :
    log a ≤ heightConstant C * (1 + (↑(m-l : ℕ) : ℝ)) * binScale T l := by
  have ht : 0 < T := by linarith [hT.large]
  refine (log_product mt hT ha hs hr).trans ((expense_sum ht hC hl).trans ?_)
  apply mul_le_mul_of_nonneg_right _ (binScale_pos ht _).le
  unfold heightConstant
  nlinarith [Nat.cast_nonneg (α := ℝ) (m-l)]

theorem make_small (mt : Mertens) (hT : Wide T) (hC : 1 ≤ C)
    (ha : Class (bins mt hT.large m) C a) {i : ℕ}
    (hs : heightConstant C * binScale T m ≤ log (X i) / 6) :
    Small i (exp (binScale T (m+1))) a := by
  have hp := Nat.pos_of_ne_zero ha.1.ne_zero
  refine ⟨hp, ?_, small_primes mt hT ha.2.1 hp⟩
  refine le_trans ?_ hs
  simpa using prefix_height mt hT hC le_rfl ha.1 ha.2.1 ha.2.2.1.1

end BeyondBox.BilliardTable
