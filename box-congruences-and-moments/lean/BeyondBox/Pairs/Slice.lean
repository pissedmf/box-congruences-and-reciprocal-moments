module

public import BeyondBox.Pairs.Average

/-!
# All tuples with the same nested exceptional signs
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

variable {H q : ℝ} {n : ℕ}

structure Band (n : ℕ) where
  H : ℝ
  q : ℝ
  b : Fin n → ℝ
  large : 1 ≤ H
  pos : 0 ≤ q
  down : Antitone b
  low : ∀ i, 0 ≤ b i
  room : ∀ i : Fin n, 1 ≤ H * exp (-q * (i.val+1))
  small : ∀ i, b i ≤ 2*(H*exp (-q*(i.val+1)))

namespace Band

variable (B : Band n) {s : Finset Freq}

def good (k : Freq) : Prop :=
  (∑ i, k i) = 0 ∧ (∀ i, |(k i:ℝ)| ≤ B.H) ∧ ∀ j i, B.b j < |(k i:ℝ)|

def pattern (k : Freq) (j : Fin n) := active k (B.b j)

theorem mono (k : Freq) : Antitone (B.pattern k) := by
  intro i j hij a ha
  exact mem_active.mpr ((mem_active.mp ha).trans (B.down hij))

theorem size {k : Freq} (hk : B.good k) (j) : (B.pattern k j).card ≤ 12870 := by
  have h := by_antichain (fun i => (k i:ℝ)) (B.pattern k j)
    (B.low j) (hk.2.2 j) (fun a ha => mem_active.mp ha)
  rw [sixteen] at h
  exact h.trans (by decide)

theorem piece (p : Fin n → Signs) (hg : ∀ k ∈ s, B.good k)
    (he : ∀ k ∈ s, B.pattern k = p) :
    (s.card:ℝ) ≤ (5*B.H)^15 * ∏ i, exp (-B.q*((dim (p i):ℝ)-1)) := by
  rcases s.eq_empty_or_nonempty with h|⟨k,hk⟩
  · rw [h,card_empty,Nat.cast_zero]
    have := B.large
    exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => (exp_pos _).le)
  have hm : Antitone p := (he k hk) ▸ B.mono k
  have hp (j) : univ ∈ p j := by
    rw [← he k hk]
    exact origin (hg _ hk).1 (B.low j)
  have ha (j) (v) (hv : v ∈ s) (a) (h : a ∈ p j) :
      |test v (sign a)| ≤ 2 * (B.H * exp (-B.q * (j.val+1))) := by
    rw [← he v hv] at h
    exact (mem_active.mp h).trans (B.small j)
  have ht := box p hm hp (fun u h => (hg u h).1) B.large
    (fun u h => (hg u h).2.1) B.room ha
  rw [sixteen] at ht
  exact ht

end Band

end BeyondBox.Pairs
