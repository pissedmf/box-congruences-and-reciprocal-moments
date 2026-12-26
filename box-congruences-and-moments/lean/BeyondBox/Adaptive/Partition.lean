module

public import BeyondBox.Adaptive.Local

/-!
# The first cutoff reached by both coordinates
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

structure Partition (ε J : ℝ) (n : ℕ) where
  band : Fin n → Slice ε J
  unique : ∀ i j a b, (band a).belongs i j → (band b).belongs i j → a = b
  cover : ∀ i j, regular ε J i → regular ε J j → ∃ a, (band a).belongs i j

theorem form_partition {y : ℕ → ℝ} (h : Monotone y)
    (h₀ : exp (y 0) = start ε J) (h₁ : exp (y n) = stop ε J)
    (l : Fin n → Slice ε J) (hl : ∀ a, (l a).y = y a) (hr : ∀ a, (l a).z = y (a+1:ℕ)) :
    Nonempty (Partition ε J n) := by
  let seen (a i : ℕ) := present (segment (start ε J) (exp (y a))) i
  let both (a i j : ℕ) := seen a i ∧ seen a j
  have ha (i j : ℕ) (a : Fin n) : (l a).belongs i j ↔ both (a+1:ℕ) i j ∧ ¬both a i j := by
    unfold Slice.belongs Slice.current Slice.bottom
    rw [hl,hr]
    tauto
  have hm (i j : ℕ) : Monotone (fun a => both a i j) := by
    have he (i : ℕ) {a b : ℕ} (hab : a ≤ b) (hs : seen a i) : seen b i := by
      obtain ⟨p,hp,hd⟩ := hs
      obtain ⟨hp,hl,hu⟩ := mem_segment.mp hp
      exact ⟨p,mem_segment.mpr ⟨hp,hl,hu.trans_le (exp_le_exp.mpr (h hab))⟩,hd⟩
    exact fun _ _ hab ht => ⟨he i hab ht.1,he j hab ht.2⟩
  refine ⟨⟨l,?_,?_⟩⟩
  · intro i j a b hx hy
    obtain ⟨hx,hx'⟩ := (ha _ _ _).mp hx
    obtain ⟨hy,hy'⟩ := (ha _ _ _).mp hy
    rcases lt_trichotomy a b with ht|ht|ht
    · exact (hy' (hm i j (show (a:ℕ)+1 ≤ b from ht) hx)).elim
    · exact ht
    exact (hx' (hm i j (show (b:ℕ)+1 ≤ a from ht) hy)).elim
  intro i j hi hj
  have ht : both n i j := by unfold both seen; rw [h₁]; exact ⟨hi.1,hj.1⟩
  have hn : ¬both 0 i j := by simp [both,seen,h₀,present,PrimeBins.segment]
  have hv : ∃ a, both a i j := ⟨n,ht⟩
  let a := Nat.find hv
  have hu : a ≤ n := Nat.find_min' hv ht
  have hp : 0 < a := Nat.pos_of_ne_zero fun e => hn (e ▸ (show both a i j from Nat.find_spec hv))
  let b : Fin n := ⟨a-1,by omega⟩
  refine ⟨b,(ha _ _ _).mpr ⟨?_,?_⟩⟩
  · rw [show (b:ℕ)+1=a from Nat.sub_add_cancel hp]
    exact Nat.find_spec hv
  exact Nat.find_min hv (show b.val < a from Nat.sub_lt hp one_pos)

end Thin

end BeyondBox.Pairs
