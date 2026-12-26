module

public import BeyondBox.Grids.Delete

/-!
# Counting numerator labels over a finite family of grids
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc
open scoped Topology ContDiff ENNReal

namespace Correlation

variable {k d p q n m i j u v w L N : ℕ} {α x y z R A B C D t ε : ℝ} {a : ℤ}

open Hyperbola (congr complete_row)
namespace Grids

variable {b M P r : ℕ} {U V X Y Z Δ : ℝ}

abbrev Label := ℕ × ℕ

def attachTo (s : Finset ℕ) (f : ℕ → Finset ℕ) :=
  s.biUnion (fun p => (f p).image (Prod.mk p))

theorem attached {s : Finset ℕ} {f : ℕ → Finset ℕ} {l : Label} :
    l ∈ attachTo s f ↔ l.1 ∈ s ∧ l.2 ∈ f l.1 := by
  rcases l with ⟨p,i⟩
  simp [attachTo]

theorem size_attach (s : Finset ℕ) (f : ℕ → Finset ℕ) :
    (attachTo s f).card = ∑ p ∈ s, (f p).card := by
  have ht : (s : Set ℕ).PairwiseDisjoint fun p => (f p).image (Prod.mk p) := by
    intro i _ j _ h
    apply Finset.disjoint_left.mpr
    intro l hi hj
    obtain ⟨u,_,rfl⟩ := mem_image.mp hi
    obtain ⟨v,_,he⟩ := mem_image.mp hj
    exact h (congrArg Prod.fst he.symm)
  unfold attachTo
  rw [card_biUnion ht]
  exact sum_congr rfl fun p _ => card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)

theorem by_grids {ι : Type*} {s : Finset ℕ} {f : ℕ → Finset ℕ} {T : Finset ι}
    {l : ι → Label} (hi : Set.InjOn l T)
    (hh : ∀ i ∈ T, (l i).1 ∈ s ∧ (l i).2 ∈ f (l i).1)
    (h : ∀ p ∈ s, ((f p).card:ℝ) ≤ Z) :
    (T.card:ℝ) ≤ s.card*Z := by
  have ht := card_le_card_of_injOn l (t:=attachTo s f) (fun i he => attached.mpr (hh i he)) hi
  rw [size_attach] at ht
  refine (Nat.cast_le.mpr ht).trans ?_
  rw [Nat.cast_sum,← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ h

namespace Batch

variable (g : Batch d R)

def choices (x : ℝ) := attachTo g.S (g.kept x)

def count := ⌊g.capacity⌋₊

theorem enough (hx : 0 ≤ x) (he : x+1/R ≤ 1) :
    g.count ≤ (g.choices x).card := by
  rw [choices,size_attach]
  have ht := sum_le_sum (s:=g.S) fun _ hp => g.plentiful hp hx he
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum] at ht
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine (Nat.floor_le (by linarith [g.cap] : 0 ≤ g.capacity)).trans (le_trans ?_ ht)
  have hr := g.rp
  have hx := g.positive
  unfold capacity
  field_simp
  nlinarith [g.sp]

theorem count_lower : g.capacity/2 ≤ (g.count:ℝ) := by
  have := Nat.lt_floor_add_one g.capacity
  unfold count
  linarith [g.cap]

theorem count_pos : 0 < g.count := by
  have : (0:ℝ) < g.count := by linarith [g.count_lower,g.cap]
  exact_mod_cast this

theorem mass : 1/(g.count:ℝ) ≤ 32*R/(g.S.card*g.X) := by
  have ht := g.count_lower
  rw [capacity] at ht
  have hr := g.rp
  have hx := g.positive
  have hm := zero_lt_one.trans_le g.sp
  have hn := g.count_pos
  field_simp at ht ⊢
  linarith

end Batch

end Grids

end Correlation

end BeyondBox.Pairs
