module

public import BeyondBox.DigitMatrix.Digits
public import BeyondBox.DigitMatrix.Projection

/-!
# Nested rank estimate for arbitrary independent rows
-/

@[expose] public section

noncomputable section

open Finset Function Module
open scoped Classical

namespace BeyondBox.DigitMatrix

variable {D : Type*} [Fintype D] {m n : ℕ}

/-- A condition whose surviving prefixes are determined by the deleted digits
costs at most one prefix bound per possible deletion word. -/
theorem prefix_cost {wp : (Fin n → D) → ℝ} {C h : ℝ} (hwp : ∀ w, 0 ≤ wp w)
    (hC : 0 ≤ C) (hp : PrefixBound wp C h) (E : Finset (Fin n)) (t : ℕ) (ht : t ≤ n)
    (A : (Fin n → D) → Prop)
    (huniq : ∀ u w, A u → A w → (∀ k ∈ E, u k = w k) →
      ∀ i : Fin n, i.val < t → u i = w i) :
    (∑ w with A w, wp w) ≤ (Fintype.card D : ℝ) ^ E.card * (C * Real.exp (-h * t)) := by
  let code (w : Fin n → D) : ↥E → D := fun i => w i
  let W := univ.filter A
  let U (e : ↥E → D) := W.filter (fun w => code w = e)
  have hU (e : ↥E → D) : (∑ w ∈ U e, wp w) ≤ C * Real.exp (-h * t) := by
    rcases (U e).eq_empty_or_nonempty with he | he
    · rw [he, sum_empty]
      positivity
    obtain ⟨w, hw⟩ := he
    obtain ⟨hw', hwc⟩ := mem_filter.mp hw
    refine le_trans ?_ (hp t ht w)
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hwp i)
    intro u hu
    obtain ⟨hu', huc⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨mem_univ _, huniq u w (mem_filter.mp hu').2 (mem_filter.mp hw').2
      (fun k hk => congrFun (huc.trans hwc.symm) ⟨k, hk⟩)⟩
  calc
    _ = ∑ e : ↥E → D, ∑ w ∈ U e, wp w := (sum_fiberwise W code wp).symm
    _ ≤ ∑ _e : ↥E → D, C * Real.exp (-h * t) := sum_le_sum fun e _ => hU e
    _ = _ := by simp

/-- The necessary conditions retained for a row. Each constraining column
needs a witness agreeing on the pivot coordinates and this row only. -/
def RowTest (v : D ↪ ℝ) (dif : Bool) (H : Fin n → Submodule ℝ (Fin m → ℝ))
    (S : Fin n → Finset (Fin m)) (E : Finset (Fin n)) (i : Fin m)
    (x : Fin m → Fin n → D) : Prop :=
  ∀ k ∉ E, i ∉ S k → ∃ z ∈ H k, z i = V v dif x k i ∧ ∀ j ∈ S k, z j = V v dif x k j

variable (v : D ↪ ℝ) (dif : Bool) (H : Fin n → Submodule ℝ (Fin m → ℝ))
    (S : Fin n → Finset (Fin m)) (E : Finset (Fin n))

omit [Fintype D] in
theorem rowTest_update (hS : Monotone S) (i j : Fin m) (hji : j ≠ i)
    (ht : delay S j ≤ delay S i) (x : Fin m → Fin n → D) (w : Fin n → D) :
    RowTest v dif H S E j (update x i w) ↔ RowTest v dif H S E j x := by
  unfold RowTest
  have hu (k : Fin n) (hj : j ∉ S k) : i ∉ S k :=
    (notMem_iff_lt_delay hS k i).mpr (((notMem_iff_lt_delay hS k j).mp hj).trans_le ht)
  apply forall_congr'
  intro k
  refine imp_congr_right fun _ => imp_congr_right fun hj => ?_
  have hV (r : Fin m) (hr : r ∈ S k) : V v dif (update x i w) k r = V v dif x k r := by
    have hr' : r ≠ i := by rintro rfl; exact hu k hj hr
    simp [V, update_of_ne hr']
  have h0 : V v dif (update x i w) k j = V v dif x k j := by simp [V, update_of_ne hji]
  simp only [h0]
  apply exists_congr
  intro z
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  exact forall_congr' fun r => imp_congr_right fun hr => by rw [hV r hr]

omit [Fintype D] in
theorem rowTest_unique (hS : Monotone S)
    (hsep : ∀ k, ∀ x ∈ H k, ∀ y ∈ H k, (∀ i ∈ S k, x i = y i) → x = y)
    (i : Fin m) (x : Fin m → Fin n → D) (u w : Fin n → D)
    (hu : RowTest v dif H S E i (update x i u))
    (hw : RowTest v dif H S E i (update x i w))
    (he : ∀ k ∈ E, u k = w k) (k : Fin n) : k.val < delay S i → u k = w k := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    intro hk
    by_cases hke : k ∈ E
    · exact he k hke
    have hi := (notMem_iff_lt_delay hS k i).mpr hk
    obtain ⟨z, hz, hzi, hzr⟩ := hu k hke hi
    obtain ⟨t, ht, hti, htr⟩ := hw k hke hi
    have hzt : z = t := by
      refine hsep k z hz t ht ?_
      intro r hr
      have hri : r ≠ i := by rintro rfl; exact hi hr
      rw [hzr r hr, htr r hr]
      simp [V, update_of_ne hri]
    apply entry_injective v dif k u w
    · exact fun j hj => ih j hj ((show j.val < k.val from hj).trans hk)
    rw [hzt] at hzi
    simpa [V] using hzi.symm.trans hti

end BeyondBox.DigitMatrix

end

noncomputable section

open Finset Function Module
open scoped Classical

namespace BeyondBox.DigitMatrix

variable {D : Type*} [Fintype D] [Nonempty D] {m n : ℕ}

/-- Rank bound for independent rows. Only the prefix estimate is required,
and digits within each row can have arbitrary dependence. -/
theorem rank_bound (v : D ↪ ℝ) (dif : Bool) (wp : (Fin n → D) → ℝ) {C h : ℝ}
    (hwp : ∀ w, 0 ≤ wp w) (hC : 0 ≤ C) (hp : PrefixBound wp C h)
    (H : Fin n → Submodule ℝ (Fin m → ℝ)) (hH : Monotone H) (E : Finset (Fin n)) :
    (∑ w : Fin m → Fin n → D with ∀ k ∉ E, V v dif w k ∈ H k, ∏ i, wp (w i)) ≤
      C ^ m * (Fintype.card D : ℝ) ^ (m * E.card) *
        Real.exp (-h * ((∑ k, (m - finrank ℝ (H k)) : ℕ) : ℝ)) := by
  obtain ⟨S, hS, hsep⟩ := nested_projection H hH
  let f (i : Fin m) (w : Fin m → Fin n → D) :=
    if RowTest v dif H S E i w then wp (w i) else 0
  let c (i : Fin m) := (Fintype.card D : ℝ) ^ E.card * (C * Real.exp (-h * delay S i))
  have hf (i : Fin m) (w : Fin m → Fin n → D) : 0 ≤ f i w := by
    unfold f
    split <;> simp [hwp]
  have hc (i : Fin m) : 0 ≤ c i := by unfold c; positivity
  have hstep (i : Fin m) (x : Fin m → Fin n → D) :
      (∑ w, f i (update x i w)) ≤ c i := by
    simp only [f, update_self, ← sum_filter]
    exact prefix_cost hwp hC hp E _ (delay_le S i) _
      (rowTest_unique v dif H S E hS (fun k => (hsep k).2) i x)
  have hpast (i j : Fin m) (hji : j ≠ i) (ht : delay S j ≤ delay S i)
      (x : Fin m → Fin n → D) (w : Fin n → D) : f j (update x i w) = f j x := by
    simp only [f, rowTest_update v dif H S E hS i j hji ht, update_of_ne hji]
  calc
    _ ≤ ∑ w : Fin m → Fin n → D, ∏ i, f i w := by
      rw [sum_filter]
      apply sum_le_sum
      intro w _
      split
      · rename_i hw
        apply le_of_eq
        refine prod_congr rfl fun i _ => ?_
        have htest : RowTest v dif H S E i w := fun k hk _ =>
          ⟨V v dif w k, hw k hk, rfl, fun _ _ => rfl⟩
        simp [f, htest]
      exact prod_nonneg fun i _ => hf i w
    _ ≤ ∏ i, c i := sum_product_le (delay S) f c hf hc hpast hstep
    _ = _ := by
      have hsum : ∑ i, delay S i = ∑ k, (m - finrank ℝ (H k)) := by
        rw [sum_delay]
        exact sum_congr rfl fun k _ => by rw [(hsep k).1]
      simp only [c, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
        ← Real.exp_sum, ← mul_sum, ← Nat.cast_sum, hsum]
      rw [mul_comm m E.card, pow_mul]
      ring

end BeyondBox.DigitMatrix
