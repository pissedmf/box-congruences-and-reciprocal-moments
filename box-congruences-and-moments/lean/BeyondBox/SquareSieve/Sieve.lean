module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Tactic.Push
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.GCongr

/-!
# Weighted reduction in one simultaneous residue class
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareSieve

abbrev Triple := ℤ × ℤ × ℤ
abbrev Residue (m : ℕ) := ZMod m × ZMod m × ZMod m

def residue (m : ℕ) (x : Triple) : Residue m := (x.1, x.2.1, x.2.2)

/-- Split and recombine integer congruences at coprime moduli. -/
theorem residue_mul {m n : ℕ} (hc : m.Coprime n) {x y : Triple}
    (hm : residue m x = residue m y) (hn : residue n x = residue n y) :
    residue (m * n) x = residue (m * n) y := by
  have hh : (m : ℤ).natAbs.Coprime (n : ℤ).natAbs := by simpa
  simp only [residue, Prod.mk.injEq, ZMod.intCast_eq_intCast_iff, Nat.cast_mul,
    ← Int.modEq_and_modEq_iff_modEq_mul hh] at hm hn ⊢
  exact ⟨⟨hm.1, hn.1⟩, ⟨hm.2.1, hn.2.1⟩, ⟨hm.2.2, hn.2.2⟩⟩

variable {α ι : Type*}

/-- Weight of a union, allowing overlaps. -/
theorem filter_union (s : Finset α) (w : α → ℝ) (hw : ∀ x ∈ s, 0 ≤ w x)
    (T : Finset ι) (bad : ι → α → Prop) :
    ∑ x ∈ s, w x ≤ (∑ x ∈ s with ∀ i ∈ T, ¬ bad i x, w x) +
      ∑ i ∈ T, ∑ x ∈ s with bad i x, w x := by
  simp_rw [sum_filter]
  rw [sum_comm, ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  have hn (i : ι) (_ : i ∈ T) : 0 ≤ if bad i x then w x else 0 := by
    split
    · exact hw x hx
    · exact le_rfl
  by_cases h : ∀ i ∈ T, ¬ bad i x
  · rw [ite_eq_left h]
    exact le_add_of_nonneg_right (sum_nonneg hn)
  · rw [ite_eq_right h, zero_add]
    push Not at h
    obtain ⟨i, hi, hb⟩ := h
    simpa only [ite_eq_left hb] using single_le_sum hn hi

/-- CRT and the upper estimate per residue. -/
theorem residue_cost {m n : ℕ} (hc : m.Coprime n) (r : Residue m)
    {s : Finset Triple} {w : Triple → ℝ} (hw : ∀ x ∈ s, 0 ≤ w x)
    {t : Finset Triple} (ht : t ⊆ s) (hr : ∀ x ∈ t, residue m x = r)
    {A : ℝ} (h : ∀ y : Residue (m * n),
      (∑ x ∈ s with residue (m * n) x = y, w x) ≤ A) :
    ∑ x ∈ t, w x ≤ ((t.image (residue n)).card : ℝ) * A := by
  rw [← sum_fiberwise_of_maps_to (t := t.image (residue n))
    (g := residue n) (fun x hx => mem_image_of_mem _ hx) w,
    ← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro z hz
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hz
  refine le_trans ?_ (h (residue (m * n) y))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun x hx _ => hw x (mem_filter.mp hx).1)
  intro x hx
  obtain ⟨hx, hxy⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨ht hx, residue_mul hc ((hr x hx).trans (hr y hy).symm) hxy⟩

/-- A finite telescoping estimate replaces the Euler product once all
small primes are included in the fixed modulus. -/
theorem reciprocal_squares (T : Finset ℕ) (hT : ∀ p ∈ T, 200 < p) :
    ∑ p ∈ T, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 200 := by
  let f (n : ℕ) : ℝ := 1 / ((n : ℝ) - 1)
  have hstep (p : ℕ) (hp : 200 < p) : 1 / (p : ℝ) ^ 2 ≤ f p - f (p + 1) := by
    have hp' : 200 < (p : ℝ) := by exact_mod_cast hp
    have h1 : 0 < (p : ℝ) - 1 := by linarith
    have h2 : 0 < (p : ℝ) := by linarith
    simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    field_simp
    linarith
  let N := 201 + T.sup id
  have hs : T ⊆ Ico 201 N := by
    intro p hp
    have hle : p ≤ T.sup id := le_sup (f := id) hp
    exact mem_Ico.mpr ⟨hT p hp, by dsimp [N]; omega⟩
  calc
    _ ≤ ∑ p ∈ Ico 201 N, (1 : ℝ) / (p : ℝ) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
    _ ≤ ∑ p ∈ Ico 201 N, (f p - f (p + 1)) :=
      sum_le_sum (fun p hp => hstep p (mem_Ico.mp hp).1)
    _ = ∑ p ∈ Ico 201 N, ((-f (p + 1)) - (-f p)) := by
      refine sum_congr rfl fun p _ => ?_
      ring
    _ = f 201 - f N := by
      rw [sum_Ico_sub (fun i => -f i) (show 201 ≤ N by dsimp [N]; omega)]
      ring
    _ ≤ f 201 := by
      have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by dsimp [N]; omega)
      exact sub_le_self _ (div_nonneg zero_le_one (sub_nonneg.mpr hN))
    _ = 1 / 200 := by norm_num [f]

end BeyondBox.SquareSieve

open Finset
open scoped Classical

namespace BeyondBox.SquareSieve

/-- Remove all small-prime exceptions in one fixed class. The local
density hypothesis is on the distinct forbidden residue triples only.
The weights may depend on the prescribed square. -/
theorem sift {M : ℕ} (r : Residue M) {s : Finset Triple} {w : Triple → ℝ}
    (hw : ∀ x ∈ s, 0 ≤ w x) (T : Finset ℕ) (bad : ℕ → Triple → Prop)
    (hT : ∀ p ∈ T, 200 < p ∧ M.Coprime (p ^ 2))
    (hbad : ∀ p ∈ T,
      ((s.filter (bad p)).image (residue (p ^ 2))).card ≤ 24 * p ^ 4)
    {A : ℝ} (hA : 0 ≤ A)
    (hbase : A / 2 ≤ ∑ x ∈ s with residue M x = r, w x)
    (hsub : ∀ p ∈ T, ∀ z : Residue (M * p ^ 2),
      (∑ x ∈ s with residue (M * p ^ 2) x = z, w x) ≤ 2 * A / (p : ℝ) ^ 6) :
    A / 4 ≤ ∑ x ∈ s with residue M x = r ∧ ∀ p ∈ T, ¬ bad p x, w x := by
  let u := s.filter (fun x => residue M x = r)
  have hu : u ⊆ s := filter_subset _ _
  have cost (p : ℕ) (hp : p ∈ T) :
      (∑ x ∈ u with bad p x, w x) ≤ 48 * A * (1 / (p : ℝ) ^ 2) := by
    have hp' : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by have := (hT p hp).1; omega)
    have hsize : ((u.filter (bad p)).image (residue (p ^ 2))).card ≤ 24 * p ^ 4 := by
      refine le_trans (card_le_card (image_mono _ ?_)) (hbad p hp)
      exact filter_subset_filter _ hu
    have hsize' : (((u.filter (bad p)).image (residue (p ^ 2))).card : ℝ) ≤
        24 * (p : ℝ) ^ 4 := by exact_mod_cast hsize
    calc
      _ ≤ _ := residue_cost (hT p hp).2 r hw (Subset.trans (filter_subset _ u) hu)
        (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2) (hsub p hp)
      _ ≤ 24 * (p : ℝ) ^ 4 * (2 * A / (p : ℝ) ^ 6) := by gcongr
      _ = _ := by field_simp; ring
  have total : (∑ p ∈ T, ∑ x ∈ u with bad p x, w x) ≤ A / 4 := by
    calc
      _ ≤ ∑ p ∈ T, 48 * A * (1 / (p : ℝ) ^ 2) := sum_le_sum cost
      _ = 48 * A * ∑ p ∈ T, (1 : ℝ) / (p : ℝ) ^ 2 := by rw [mul_sum]
      _ ≤ 48 * A * (1 / 200) := mul_le_mul_of_nonneg_left
        (reciprocal_squares T (fun p hp => (hT p hp).1)) (by positivity)
      _ ≤ _ := by linarith
  have hl := hbase.trans (filter_union u w (fun x hx => hw x (hu hx)) T bad)
  rw [← filter_filter]
  change A / 4 ≤ ∑ x ∈ u with ∀ p ∈ T, ¬ bad p x, w x
  linarith

end BeyondBox.SquareSieve
