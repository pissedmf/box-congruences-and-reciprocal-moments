module

public import BeyondBox.Adaptive.Rejected

/-!
# Finite error estimates for disjunctive conditions
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

open BeyondBox.Pairs.Dilation (sample tile)
open scoped Topology

variable {c u F Z Y q : ℝ} {S T E M : Finset ℕ} {w m d : ℕ}
  {L : Finset (ℕ × ℕ)}

open PrimeSum Buckets
open scoped ContDiff

section
variable {α : Type*} {s : Finset α} {P Q : α → Prop}

def Counts (s : Finset α) (P : α → Prop) (a : ℝ) :=
  ∀ L : Finset α, L ⊆ s → (∀ x ∈ L, P x) → (L.card:ℝ) ≤ a

theorem Counts.mono (hp : Counts s P A) (h : ∀ x ∈ s, Q x → P x) : Counts s Q A :=
  fun L hs hl => hp L hs fun x hx => h x (hs hx) (hl x hx)

theorem Counts.add (hp : Counts s P A) (hq : Counts s Q B) :
    Counts s (fun x => P x ∨ Q x) (A+B) := by
  intro L hs hl
  rw [← card_filter_add_card_filter_not P,Nat.cast_add]
  refine add_le_add (hp _ ((filter_subset _ _).trans hs) fun x hx => (mem_filter.mp hx).2)
    (hq _ ((filter_subset _ _).trans hs) ?_)
  intro x hx
  exact (hl _ (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2

theorem Counts.union {ι : Type*} [Fintype ι] {R : ι → α → Prop}
    (hp : ∀ i, Counts s (R i) A) :
    Counts s (fun x => ∃ i, R i x) (Fintype.card ι*A) := by
  intro L hs hl
  have he : L ⊆ univ.biUnion (fun i => L.filter (R i)) := by
    intro x hx
    obtain ⟨i,h⟩ := hl x hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hx,h⟩⟩
  have hh := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card he).trans card_biUnion_le)
  rw [Nat.cast_sum] at hh
  refine hh.trans ?_
  rw [← card_univ,← nsmul_eq_mul]
  exact sum_le_card_nsmul _ _ _ fun i _ =>
    hp i _ ((filter_subset _ _).trans hs) fun x hx => (mem_filter.mp hx).2

end

theorem Counts.flip {p : Pair → Prop}
    (h : Counts (Size.box M i j) p K) :
    Counts (Size.box M j i) (fun x => p x.swap) K := by
  intro L hs hl
  rw [← card_image_of_injective L Prod.swap_injective]
  apply h
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    obtain ⟨ha,hb,hw⟩ := mem_box.mp (hs hy)
    exact mem_box.mpr ⟨hb,ha,by rw [mul_comm]; exact hw⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact hl _ hy

theorem Counts.project {q : ℕ → Prop}
    (h : ∀ E : Finset ℕ, E ⊆ segmentN i → (∀ n ∈ E, q n) →
      ((region M E (segmentN j)).card:ℝ) ≤ K) :
    Counts (Size.box M i j) (fun x => q x.1) K := by
  intro L hs hl
  have he : L.image Prod.fst ⊆ segmentN i := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    exact (mem_region.mp (hs hy)).1
  have ht : L ⊆ region M (L.image Prod.fst) (segmentN j) := by
    intro x hx
    exact mem_region.mpr ⟨mem_image_of_mem _ hx,(mem_region.mp (hs hx)).2⟩
  refine (Nat.cast_le.mpr (card_le_card ht)).trans (h _ he ?_)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact hl _ hy

end Thin

end BeyondBox.Pairs
