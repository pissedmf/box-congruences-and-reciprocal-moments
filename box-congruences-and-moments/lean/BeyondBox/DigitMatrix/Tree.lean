module

public import BeyondBox.DigitMatrix.Digits

/-!
# Factorization of an arbitrary finite path law
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped Classical

namespace BeyondBox.DigitMatrix

variable {D : Type*} [Fintype D] {n : ℕ}

/-- Mass of the first `t` digits of a path, allowing `t = 0`. -/
def prefixMass (wp : (Fin n → D) → ℝ) (t : ℕ) (w : Fin n → D) :=
  ∑ u with (∀ i : Fin n, i.val < t → u i = w i), wp u

theorem prefixMass_eq (wp : (Fin n → D) → ℝ) {t : ℕ} {w u : Fin n → D}
    (hw : ∀ i : Fin n, i.val < t → w i = u i) : prefixMass wp t w = prefixMass wp t u := by
  unfold prefixMass
  apply sum_congr _ (fun _ _ => rfl)
  ext z
  simp only [mem_filter, mem_univ, true_and]
  exact forall_congr' fun i => imp_congr_right fun hi => by rw [hw i hi]

theorem prefixMass_nonneg {wp : (Fin n → D) → ℝ} (hwp : ∀ w, 0 ≤ wp w)
    (t : ℕ) (w : Fin n → D) : 0 ≤ prefixMass wp t w := sum_nonneg fun u _ => hwp u

theorem prefixMass_split (wp : (Fin n → D) → ℝ) (k : Fin n) (w : Fin n → D) :
    (∑ d, prefixMass wp (k.val + 1) (update w k d)) = prefixMass wp k.val w := by
  unfold prefixMass
  let W := univ.filter (fun u : Fin n → D => ∀ i : Fin n, i.val < k.val → u i = w i)
  refine Eq.trans ?_ (sum_fiberwise W (fun u => u k) wp)
  apply sum_congr rfl
  intro d _
  apply sum_congr _ (fun _ _ => rfl)
  ext u
  simp only [W, mem_filter, mem_univ, true_and]
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · simpa [update_of_ne (show i ≠ k by omega)] using h i (by omega)
    · simpa using h k (by omega)
  rintro ⟨h, hd⟩ i hi
  by_cases hik : i = k
  · simpa [hik] using hd
  rw [update_of_ne hik]
  exact h i (by omega)

variable [Nonempty D]

/-- Conditional probabilities use a fixed deterministic law after null prefixes. -/
def transition (wp : (Fin n → D) → ℝ) (k : Fin n) (w : Fin n → D) (d : D) : ℝ :=
  if prefixMass wp k.val w = 0 then
    if d = Classical.arbitrary D then 1 else 0
  else prefixMass wp (k.val + 1) (update w k d) / prefixMass wp k.val w

theorem transition_nonneg {wp : (Fin n → D) → ℝ} (hwp : ∀ w, 0 ≤ wp w)
    (k : Fin n) (w : Fin n → D) (d : D) : 0 ≤ transition wp k w d := by
  unfold transition
  split
  · split <;> norm_num
  exact div_nonneg (prefixMass_nonneg hwp _ _) (prefixMass_nonneg hwp _ _)

theorem transition_sum (wp : (Fin n → D) → ℝ) (k : Fin n) (w : Fin n → D) :
    ∑ d, transition wp k w d = 1 := by
  by_cases hz : prefixMass wp k.val w = 0
  · simp [transition, hz]
  simp only [transition, hz, ite_false, div_eq_mul_inv, ← sum_mul, prefixMass_split,
    mul_inv_cancel₀ hz]

theorem transition_eq (wp : (Fin n → D) → ℝ) (k : Fin n) {w u : Fin n → D}
    (hw : ∀ i, i < k → w i = u i) : transition wp k w = transition wp k u := by
  funext d
  have h : prefixMass wp (k.val + 1) (update w k d) =
      prefixMass wp (k.val + 1) (update u k d) := by
    apply prefixMass_eq
    intro i hi
    by_cases hik : i = k
    · simp [hik]
    rw [update_of_ne hik, update_of_ne hik, hw i (by omega)]
  unfold transition
  rw [h, prefixMass_eq wp (t := k.val) hw]

private theorem mass_step {wp : (Fin n → D) → ℝ} (hwp : ∀ w, 0 ≤ wp w)
    (k : Fin n) (w : Fin n → D) :
    prefixMass wp k.val w * transition wp k w (w k) = prefixMass wp (k.val + 1) w := by
  unfold transition
  split
  · rename_i hz
    rw [hz, zero_mul]
    have hs := single_le_sum (s := univ) (f := fun d => prefixMass wp (k.val + 1) (update w k d))
      (fun _ _ => prefixMass_nonneg hwp _ _) (mem_univ (w k))
    rw [update_eq_self, prefixMass_split, hz] at hs
    exact le_antisymm (prefixMass_nonneg hwp _ _) hs
  rename_i hz
  rw [update_eq_self]
  field_simp

/-- Each individual path weight is the product of its conditional probabilities. -/
theorem transition_prod {wp : (Fin n → D) → ℝ} (hwp : ∀ w, 0 ≤ wp w)
    (ht : ∑ w, wp w = 1) (w : Fin n → D) :
    (∏ k, transition wp k w (w k)) = wp w := by
  have aux (t : ℕ) (h : t ≤ n) :
      (∏ k : Fin n with k.val < t, transition wp k w (w k)) = prefixMass wp t w := by
    induction t with
    | zero => simp [prefixMass, ht]
    | succ t ih =>
      let k : Fin n := ⟨t, h⟩
      have he : univ.filter (fun i : Fin n => i.val < t + 1) =
          insert k (univ.filter (fun i : Fin n => i.val < t)) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, k, Fin.ext_iff]
        omega
      rw [he, prod_insert (by simp [k]), ih (by omega), mul_comm]
      exact mass_step hwp k w
  have hx (u : Fin n → D) : (∀ i : Fin n, i.val < n → u i = w i) ↔ u = w :=
    ⟨fun h => funext fun i => h i i.isLt, by rintro rfl i _; rfl⟩
  have hfull : univ.filter (fun k : Fin n => k.val < n) = univ := by ext; simp
  have h := aux n le_rfl
  rw [hfull] at h
  simpa only [prefixMass, sum_filter, hx, sum_ite_eq', mem_univ, ite_true] using h

end BeyondBox.DigitMatrix
