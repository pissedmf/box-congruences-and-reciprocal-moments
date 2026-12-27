module

public import BeyondBox.FieldProducts.Scales
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.NormNum

/-!
# Counting primitive residue pairs in dyadic boxes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldProducts

/-- Coordinates in [ML,2ML) for a fixed class a modulo M. -/
def entry (M L a i : ℕ) : ℕ := M * L + a + M * i

def slots (M L a p : ℕ) : Finset ℕ :=
  (range L).filter fun i ↦ p ∣ entry M L a i

private theorem same_slot_le {M L a p i j : ℕ} (hp : p.Prime) (hM : ¬p ∣ M)
    (hi : i ∈ slots M L a p) (hj : j ∈ slots M L a p)
    (h : i / p = j / p) : j ≤ i := by
  by_contra! hij
  have hd : p ∣ M * (j - i) := by
    rw [Nat.mul_sub_left_distrib]
    have he : entry M L a j - entry M L a i = M * j - M * i := by
      unfold entry
      omega
    rw [← he]
    exact Nat.dvd_sub (mem_filter.mp hj).2 (mem_filter.mp hi).2
  have hji := Nat.le_of_dvd (Nat.sub_pos_of_lt hij) ((hp.dvd_mul.mp hd).resolve_left hM)
  have hle := Nat.div_le_div_right (c := p) (show i + p ≤ j by omega)
  rw [Nat.add_div_right _ hp.pos] at hle
  omega

/-- On any block of p consecutive slots, at most one coordinate is
divisible by p, provided p is prime to the modulus. -/
theorem slots_card {M L a p : ℕ} (hp : p.Prime) (hM : ¬p ∣ M) :
    (slots M L a p).card ≤ L / p + 1 := by
  have h : (slots M L a p).card ≤ (range (L / p + 1)).card := by
    apply card_le_card_of_injOn (fun i ↦ i / p)
    · intro i hi
      exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.div_le_div_right
        (mem_range.mp (mem_filter.mp hi).1).le))
    · intro i hi j hj h
      exact le_antisymm (same_slot_le hp hM hj hi h.symm) (same_slot_le hp hM hi hj h)
  rwa [card_range] at h

private theorem recips (N : ℕ) :
    (∑ j ∈ range N, (1 : ℝ) / ((j : ℝ) + 2) ^ 2) ≤ 3 / 4 := by
  have aux (n : ℕ) : (∑ j ∈ range (n + 1), (1 : ℝ) / ((j : ℝ) + 2) ^ 2)
      ≤ 3 / 4 - 1 / (n + 2 : ℝ) := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ, Nat.cast_succ]
      have he : 1 / ((n : ℝ) + 1 + 2) ^ 2 ≤
          1 / (n + 2 : ℝ) - 1 / (n + 1 + 2 : ℝ) := by
        field_simp
        linarith
      linarith
  cases N with
  | zero => norm_num
  | succ n => exact (aux n).trans (sub_le_self _ (by positivity))

private def badPair (M L a b j : ℕ) : Finset (ℕ × ℕ) :=
  if (j + 2).Prime ∧ ¬(j + 2) ∣ M then
    slots M L a (j + 2) ×ˢ slots M L b (j + 2)
  else ∅

private theorem badPair_bound (M L a b j : ℕ) :
    ((badPair M L a b j).card : ℝ) ≤
      (5 / 4 * (L : ℝ) ^ 2) * (1 / ((j : ℝ) + 2) ^ 2) + 5 := by
  unfold badPair
  split
  next h =>
    rw [card_product]
    have hc := Nat.mul_le_mul (slots_card (L := L) (a := a) h.1 h.2)
      (slots_card (L := L) (a := b) h.1 h.2)
    have hdiv : (↑(L / (j + 2)) : ℝ) ≤ (L : ℝ) / (j + 2) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self L (j + 2)
    calc
      _ ≤ (↑(L / (j + 2)) + 1 : ℝ) ^ 2 := by rw [pow_two]; exact_mod_cast hc
      _ ≤ ((L : ℝ) / (j + 2) + 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ _ := by
        have hs := sq_nonneg ((L : ℝ) / (j + 2) - 4)
        field_simp at hs ⊢
        linarith
  next _ => rw [card_empty, Nat.cast_zero]; positivity

private def bad (M L a b : ℕ) := (range (2 * M * L)).biUnion (badPair M L a b)

private theorem bad_bound (M L a b : ℕ) :
    ((bad M L a b).card : ℝ) ≤ 15 / 16 * (L : ℝ) ^ 2 + 10 * M * L := by
  have h : (bad M L a b).card ≤ ∑ j ∈ range (2 * M * L), (badPair M L a b j).card :=
    card_biUnion_le
  apply le_trans (Nat.cast_le (α := ℝ) |>.mpr h)
  rw [Nat.cast_sum]
  apply (sum_le_sum (fun j _ ↦ badPair_bound M L a b j)).trans
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_range]
  push_cast
  linarith [mul_le_mul_of_nonneg_left (recips (2 * M * L))
    (by positivity : (0 : ℝ) ≤ 5 / 4 * (L : ℝ) ^ 2)]

theorem entry_range {M L a i : ℕ} (ha : a < M) (hi : i < L) :
    M * L ≤ entry M L a i ∧ entry M L a i < 2 * M * L := by
  have h := Nat.mul_le_mul_left M (show i + 1 ≤ L from hi)
  rw [Nat.mul_add, Nat.mul_one] at h
  unfold entry
  rw [Nat.mul_assoc]
  omega

private theorem dvd_entry {M L a i p : ℕ} (h : p ∣ M) (hp : p ∣ entry M L a i) :
    p ∣ a := by
  have h' : p ∣ M * L + a :=
    (Nat.dvd_add_iff_left (dvd_mul_of_dvd_left h i)).mpr hp
  exact (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left h L)).mpr h'

/-- Primitive pairs in the positive square [ML,2ML) in fixed classes a,b. -/
def primitiveBox (M L a b : ℕ) : Finset (ℕ × ℕ) :=
  (((range L ×ˢ range L).filter fun e ↦
    Nat.Coprime (entry M L a e.1) (entry M L b e.2))).image fun e ↦
      (entry M L a e.1, entry M L b e.2)

/-- A uniform explicit lower bound. The local condition rules out a common
prime factor forced by the modulus. -/
theorem primitiveBox_count {M L a b : ℕ} (ha : a < M)
    (localOK : ∀ p : ℕ, p.Prime → p ∣ M → p ∣ a → ¬p ∣ b)
    (hL : 320 * M ≤ L) :
    (1 / 32 : ℝ) * (L : ℝ) ^ 2 ≤ (primitiveBox M L a b).card := by
  let all := range L ×ˢ range L
  let good := all.filter fun e ↦ Nat.Coprime (entry M L a e.1) (entry M L b e.2)
  have hM : 0 < M := by omega
  have hl : 0 < L := by omega
  have hcover : all ⊆ good ∪ bad M L a b := by
    intro e he
    by_cases h : Nat.Coprime (entry M L a e.1) (entry M L b e.2)
    · exact mem_union_left _ (mem_filter.mpr ⟨he, h⟩)
    obtain ⟨p, hp, h₁, h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    have hm : ¬p ∣ M := fun hpm ↦ localOK p hp hpm (dvd_entry hpm h₁) (dvd_entry hpm h₂)
    obtain ⟨hi, hj⟩ := mem_product.mp he
    obtain ⟨hb, he'⟩ := entry_range ha (mem_range.mp hi)
    have hp' := Nat.le_of_dvd (lt_of_lt_of_le (Nat.mul_pos hM hl) hb) h₁
    have hp₂ := hp.two_le
    apply mem_union_right
    refine mem_biUnion.mpr ⟨p - 2, mem_range.mpr (by omega), ?_⟩
    unfold badPair
    rw [Nat.sub_add_cancel hp₂, ite_eq_left ⟨hp, hm⟩]
    exact mem_product.mpr ⟨mem_filter.mpr ⟨hi, h₁⟩, mem_filter.mpr ⟨hj, h₂⟩⟩
  have hsum := (card_le_card hcover).trans (card_union_le _ _)
  have hf : Function.Injective (fun e : ℕ × ℕ ↦ (entry M L a e.1, entry M L b e.2)) := by
    intro x y hxy
    simp only [Prod.mk.injEq, entry, Nat.add_left_cancel_iff] at hxy
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hM hxy.1) (Nat.eq_of_mul_eq_mul_left hM hxy.2)
  unfold primitiveBox
  rw [card_image_of_injective _ hf]
  have hall : (L : ℝ) ^ 2 ≤ (good.card : ℝ) + (bad M L a b).card := by
    simp only [all, card_product, card_range] at hsum
    rw [pow_two]
    exact_mod_cast hsum
  have hl' : 320 * (M : ℝ) ≤ L := by exact_mod_cast hL
  change _ ≤ (good.card : ℝ)
  linarith [bad_bound M L a b, mul_le_mul_of_nonneg_right hl' (Nat.cast_nonneg L)]

theorem primitiveBox_disjoint {M a b i j : ℕ} (ha : a < M) (hij : i ≠ j) :
    Disjoint (primitiveBox M (2 ^ i) a b) (primitiveBox M (2 ^ j) a b) := by
  have bounds {t : ℕ} {x : ℕ × ℕ} (hx : x ∈ primitiveBox M (2 ^ t) a b) :
      M * 2 ^ t ≤ x.1 ∧ x.1 < M * 2 ^ (t + 1) := by
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    have hb := entry_range ha (mem_range.mp (mem_product.mp (mem_filter.mp he).1).1)
    rw [show M * 2 ^ (t + 1) = 2 * M * 2 ^ t by ring]
    exact hb
  rw [disjoint_left]
  intro x hx hy
  rcases lt_or_gt_of_ne hij with h | h
  · exact (bounds hx).2.not_ge ((Nat.mul_le_mul_left M (Nat.pow_le_pow_right
      (by decide : 0 < 2) h)).trans (bounds hy).1)
  · exact (bounds hy).2.not_ge ((Nat.mul_le_mul_left M (Nat.pow_le_pow_right
      (by decide : 0 < 2) h)).trans (bounds hx).1)


/-- The primitive boxes have the simultaneous size and separation
hypotheses of the product counting lemma. -/
theorem primitive_inputs {J : Type*} [Fintype J] (M a b : J → ℕ)
    (ha : ∀ j, a j < M j)
    (localOK : ∀ j, ∀ p : ℕ, p.Prime → p ∣ M j → p ∣ a j → ¬p ∣ b j) :
    ∃ a₀ : ℕ,
      (∀ j l, a₀ ≤ l →
        (1 / 32 : ℝ) * ((2 : ℝ) ^ l) ^ (2 : ℝ) ≤
          (primitiveBox (M j) (2 ^ l) (a j) (b j)).card) ∧
      (∀ j i l, a₀ ≤ i → a₀ ≤ l → i ≠ l →
        Disjoint (primitiveBox (M j) (2 ^ i) (a j) (b j))
          (primitiveBox (M j) (2 ^ l) (a j) (b j))) := by
  refine ⟨univ.sup (fun j ↦ 320 * M j), ?_, fun j _ _ _ _ hij ↦
    primitiveBox_disjoint (ha j) hij⟩
  intro j l hl
  have h : 320 * M j ≤ 2 ^ l :=
    le_trans (le_sup (f := fun j ↦ 320 * M j) (mem_univ j))
      (hl.trans (Nat.lt_two_pow_self (n := l)).le)
  have he := primitiveBox_count (ha j) (localOK j) h
  rw [Real.rpow_two]
  push_cast at he
  exact he

end BeyondBox.FieldProducts
