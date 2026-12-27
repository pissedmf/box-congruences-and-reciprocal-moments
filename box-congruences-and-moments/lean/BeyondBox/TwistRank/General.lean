module

public import BeyondBox.TwistRank.Atlas
public import BeyondBox.TwistRank.Support

/-!
# The all-ranks law with an arbitrary admissible atlas
-/

@[expose] public section

noncomputable section

open Filter Asymptotics Finset
open scoped Classical

namespace BeyondBox.TwistRank

variable {T K A D : Type*} {r : ℕ} {c : ℝ}

structure Conclusion (R : ℝ → Finset D) (b : ℝ) : Prop where
  positive : 0 < b → Law b (count R)
  zero : b = 0 → ∀ ε : ℝ, 0 < ε → count R =O[atTop] fun X => X ^ ε

theorem Conclusion.upper {R : ℝ → Finset D} {b d : ℝ} (h : Conclusion R b)
    (hb : 0 ≤ b) (hd : 0 < d) (hbd : b ≤ d) :
    count R =O[atTop] fun X => X ^ d := by
  rcases hb.eq_or_lt with h' | h'
  · exact h.zero h'.symm d hd
  · exact (h.positive h').bound.trans (power_mono hbd)

theorem Atlas.all_ranks (L : Atlas T K A D r) (hc : 0 < c)
    (R : ℝ → Finset D) (hs : TwistKummer.Supported R L.images)
    (hf : FiniteFailure R L.images) (hP : L.Estimates c) (hC : L.Collisions) :
    Conclusion R (beta L.shape c) := by
  constructor
  · intro hb
    obtain ⟨t₀⟩ := (beta_pos_iff L.shape hc).mp hb
    obtain ⟨t, ht, hm⟩ := beta_attained L.shape hc t₀
    refine support_law hb R L.images hs hf t ?_
    intro s hs'
    exact L.finite_law hc hP hC s (fun u _ => (hm u).trans ht.ge) ⟨t, hs', ht.symm⟩
  · intro hb
    have : IsEmpty T := ⟨fun t => (lt_irrefl 0) (hb ▸
      ((beta_pos_iff L.shape hc).mpr ⟨t⟩))⟩
    exact support_empty R L.images hs

theorem upper_of_genus (S : T → Shape r) (hc : 0 < c)
    (R : ℝ → Finset D) (h : Conclusion R (beta S c)) (k : ℕ) (hk : 0 < k)
    (hkg : ∀ t, k ≤ (S t).genus + 1) :
    count R =O[atTop] fun X => X ^ min (2*c) (1 / (k : ℝ)) := by
  by_cases he : IsEmpty T
  · exact h.zero (beta_empty S) _ (by positivity)
  · obtain ⟨t⟩ := not_isEmpty_iff.mp he
    obtain ⟨u, hu, -⟩ := beta_attained S hc t
    exact h.upper ((beta_pos_iff S hc).mpr ⟨t⟩).le (by positivity)
      (hu.le.trans ((S u).rate_le hc hk (hkg u)))

theorem rank_upper (S : T → Shape r) (hc : 0 < c)
    (R : ℝ → Finset D) (h : Conclusion R (beta S c)) :
    count R =O[atTop] fun X => X ^ min (2*c) (1 / (r + 1 : ℝ)) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    upper_of_genus S hc R h (r+1) (Nat.succ_pos r) (fun t => Nat.succ_le_succ (S t).rank_le)

/-- A linear branch-permutation restriction gives the improved exponent
with integer ceiling, expressed as a natural quotient. -/
theorem irreducible_upper (S : T → Shape r) (hc : 0 < c)
    (R : ℝ → Finset D) (h : Conclusion R (beta S c))
    (hn : ∀ t, 3 * r ≤ 2 * (S t).genus + 2) :
    count R =O[atTop] fun X => X ^ min (2*c)
      (1 / (max (r+1) ((3*r+1)/2) : ℕ) : ℝ) := by
  refine upper_of_genus S hc R h _ (by omega) ?_
  intro t
  have := hn t
  have := (S t).rank_le
  omega

end BeyondBox.TwistRank
