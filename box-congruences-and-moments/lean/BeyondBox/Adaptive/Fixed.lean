module

public import BeyondBox.Adaptive.Good

/-!
# Invariance under all assignments of the movable part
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

namespace Slice

variable (l : Slice ε J)

theorem insensitive (hs : S ⊆ l.current) (hd : d ∣ l.part w) :
    present S (d*i) ↔ present S i := by
  refine ⟨?_,fun ⟨p,hp,h⟩ => ⟨p,hp,dvd_mul_of_dvd_right h _⟩⟩
  rintro ⟨p,hp,ht⟩
  have hr := (mem_segment.mp (hs hp)).1
  refine ⟨p,hp,(hr.dvd_mul.mp ht).resolve_left ?_⟩
  intro hv
  have hm := Nat.mem_primeFactors.mpr ⟨hr,hv.trans hd,(l.simple w).ne_zero⟩
  rw [l.support] at hm
  exact disjoint_left.mp l.disjoint (hs hp) (mem_inter.mp hm).1

theorem invariant (ha : d ∣ l.part w) (hb : m ∣ l.part w) :
    l.belongs (d*i) (m*j) ↔ l.belongs i j := by
  rw [belongs,belongs,l.insensitive (Subset.refl _) ha,l.insensitive (Subset.refl _) hb,
    l.insensitive l.covered ha,l.insensitive l.covered hb]

def choices (w : ℕ) := w.divisors.filter fun i => l.belongs i (w/i)

theorem allowed_of (hw : w ≠ 0) (hc : l.clean w) (hi : i ∈ (w/l.part w).divisors)
    (hn : ¬present l.bottom i) : i ∈ allowed l.fixed w := by
  have hd := (Nat.mem_divisors.mp hi).1
  refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd.trans (Nat.div_dvd_of_dvd (l.whole w)),hw⟩,?_⟩
  rintro ⟨p,hp,h⟩
  rcases mem_union.mp hp with h'|h'
  · exact hn ⟨p,h',h⟩
  exact hc.avoids hw p h' (h.trans hd)

theorem cost (hw : w ≠ 0) (hc : l.clean w) :
    ((l.choices (w / l.part w)).card:ℝ) ≤ 2*tau l.fixed w := by
  let r := w / l.part w
  have hs : l.choices r ⊆ allowed l.fixed w ∪ (allowed l.fixed w).image (fun j => r/j) := by
    intro i hi
    obtain ⟨hi,ht⟩ := mem_filter.mp hi
    by_cases he : present l.bottom i
    · have hn : ¬present l.bottom (r/i) := fun h => ht.2.2 ⟨he,h⟩
      have hh := (Nat.mem_divisors.mp hi)
      have hv : r/i ∈ r.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hh.1,hh.2⟩
      exact mem_union_right _ (mem_image.mpr ⟨r/i,l.allowed_of hw hc hv hn,
        Nat.div_div_self hh.1 hh.2⟩)
    exact mem_union_left _ (l.allowed_of hw hc hi he)
  have he := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  rw [two_mul,tau,← Nat.cast_add]
  exact Nat.cast_le.mpr he

end Slice

end Thin

end BeyondBox.Pairs
