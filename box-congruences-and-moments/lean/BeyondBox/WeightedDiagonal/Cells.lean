module

public import BeyondBox.WeightedDiagonal.Sieve
public import Mathlib.Data.Fintype.BigOperators

/-!
# Finite residue class counts for the weighted sieve
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open Filter
variable {ι α β : Type*}

/-- `U` is the full set of local residues and `F` its forbidden subset. -/
def frac (U F : Finset β) : ℝ := F.card / (U.card : ℝ)

theorem frac_lt_one {U F : Finset β} (h : F.card < U.card) :
    frac U F < 1 := by
  have hp : 0 < (U.card : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt h
  rw [frac, div_lt_one hp]
  exact_mod_cast h

/-- Above a base residue with `DJ` a unit there are at most three simple
lifts. For a rare base residue, three roots modulo the prime give at most
three times the residue norm many forbidden lifts. -/
theorem cubic_density {U F : Finset β} (base : β → α)
    (B R : Finset α) (q J : ℕ) (hq : 0 < q) (hu : 0 < U.card)
    (hfull : U.card = B.card * q^2)
    (hrare : R.card * q ≤ J * B.card) (hmap : ∀ x ∈ F, base x ∈ B)
    (hf : ∀ b ∈ B, (F.filter fun x => base x = b).card ≤
      3 + if b ∈ R then 3*q else 0) :
    frac U F ≤ 3 * (J+1 : ℝ) / (q : ℝ)^2 := by
  have hb : F.card ≤ 3 * (J+1) * B.card := by
    calc
      _ = ∑ b ∈ B, (F.filter fun x => base x = b).card :=
        card_eq_sum_card_fiberwise (f := base) hmap
      _ ≤ ∑ b ∈ B, (3 + if b ∈ R then 3*q else 0) := sum_le_sum hf
      _ = B.card * 3 + (B.filter fun b => b ∈ R).card * (3*q) := by
        rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul]
      _ ≤ B.card * 3 + R.card * (3*q) := Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (card_le_card fun x hx => (mem_filter.mp hx).2)) _
      _ ≤ _ := by nlinarith
  rw [frac,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (show F.card * q^2 ≤ 3 * (J+1) * U.card by
    rw [hfull,← mul_assoc]
    exact Nat.mul_le_mul_right _ hb)

theorem cell_upper {U F : Finset β} (B : Finset α) (bad : α → Prop) (π : α → β)
    {C H : ℝ} {d : ℕ} (hmap : ∀ x ∈ B, bad x → π x ∈ F)
    (hb : ∀ y ∈ F, ((B.filter fun x => π x = y).card : ℝ) ≤ C * H^d / U.card) :
    ((B.filter bad).card : ℝ) ≤ C * frac U F * H^d := by
  rw [card_eq_sum_card_fiberwise (f := π) (t := F) (s := B.filter bad)
    (fun x h => hmap x (mem_filter.mp h).1 (mem_filter.mp h).2), Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ F, C * H^d / (U.card : ℝ) := by
      refine sum_le_sum fun y hy => le_trans ?_ (hb y hy)
      exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (filter_subset _ _)))
    _ = _ := by rw [sum_const, nsmul_eq_mul, frac]; ring

/-- The finite Chinese remainder theorem and lattice counting are used
via the lower bound for each joint residue, before removing any classes. -/
theorem cell_lower {γ : ι → Type*} (U F : (i : ι) → Finset (γ i)) (T : Finset ι) (B : Finset α)
    (bad : ι → α → Prop) (π : (i : ι) → α → γ i) {A H : ℝ} {d : ℕ}
    (hF : ∀ i, F i ⊆ U i) (hU : ∀ i, 0 < (U i).card)
    (hmap : ∀ i, ∀ x ∈ B, bad i x → π i x ∈ F i)
    (hcell : ∀ y : (i : T) → γ i, (∀ i : T, y i ∈ U i \ F i) →
      A * H^d / (∏ i ∈ T, ((U i).card : ℝ)) ≤
      ((B.filter fun x => ∀ i : T, π i x = y i).card : ℝ)) :
    A * (∏ i ∈ T, (1 - frac (U i) (F i))) * H^d ≤ (survivors B bad T).card := by
  let G := Fintype.piFinset (fun i : T => U i \ F i)
  let R (y : (i : T) → γ i) := B.filter fun x => ∀ i : T, π i x = y i
  have hs : G.biUnion R ⊆ survivors B bad T := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_biUnion.mp hx
    obtain ⟨hb,hx'⟩ := mem_filter.mp hxy
    refine mem_filter.mpr ⟨hb,fun i hi h => ?_⟩
    exact (mem_sdiff.mp (Fintype.mem_piFinset.mp hy ⟨i,hi⟩)).2
      ((hx' ⟨i,hi⟩) ▸ hmap i x hb h)
  have hd : (G : Set ((i : T) → γ i)).PairwiseDisjoint R := by
    intro y _ z _ hyz
    exact disjoint_left.mpr fun x hx hz => hyz (funext fun i =>
      ((mem_filter.mp hx).2 i).symm.trans ((mem_filter.mp hz).2 i))
  let m := A * H^d / (∏ i ∈ T, ((U i).card : ℝ))
  have he : (∏ i ∈ T, (1 - frac (U i) (F i))) =
      G.card / (∏ i ∈ T, ((U i).card : ℝ)) := by
    have hcard : G.card = ∏ i ∈ T, (U i \ F i).card := by
      rw [show G = Fintype.piFinset _ from rfl, Fintype.card_piFinset]
      exact prod_coe_sort T (fun i => (U i \ F i).card)
    rw [hcard, Nat.cast_prod, ← prod_div_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [card_sdiff_of_subset (hF i), Nat.cast_sub (card_le_card (hF i)),
      sub_div, div_self (Nat.cast_ne_zero.mpr (hU i).ne'), frac]
  calc
    _ = ∑ _ ∈ G, m := by rw [he, sum_const, nsmul_eq_mul]; unfold m; ring
    _ ≤ ∑ y ∈ G, ((R y).card : ℝ) :=
      sum_le_sum fun y hy => hcell y (Fintype.mem_piFinset.mp hy)
    _ ≤ (survivors B bad T).card := by
      rw [← Nat.cast_sum, ← card_biUnion hd]
      exact Nat.cast_le.mpr (card_le_card hs)

end BeyondBox.WeightedDiagonal
