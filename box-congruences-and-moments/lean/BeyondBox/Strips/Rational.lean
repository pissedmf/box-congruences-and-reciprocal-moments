module

public import BeyondBox.Strips.Uniform

/-!
# The shrinking-arc rational rectangle theorem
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

variable {η z x y a b' : ℝ}

theorem anchored (mt : Mertens) (a : Tail.Mean) (s : Shiu) (e : Loss δ ε)
    (hc : 0 < c) (A B : ℝ) (hz : 0 < Z) :
    ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r → ∀ H, Allowed ε X H → ∀ u,
      |amount r u c X H A B - c*exp (A+B)| < Z := by
  obtain ⟨h,hh,ha,hb⟩ := Dilation.margin A B c (half_pos hz)
  have ht : 0 < Z/4 := by positivity
  filter_upwards [compare_uniform mt a s e hc A B hh ht,
    compare_uniform mt a s e hc (A-h) (B-h) hh ht,
    long_uniform mt a e hc (A-h) (B-h) ht,long_uniform mt a e hc (A+h) (B+h) ht]
    with X he hf hl hr
  intro r hw H hh u
  have h₁ := (he r hw H hh u).1
  have h₂ := (hf r hw H hh u).2
  rw [sub_add_cancel,sub_add_cancel] at h₂
  have h₃ := (abs_lt.mp (hl r hw H hh u)).1
  have h₄ := (abs_lt.mp (hr r hw H hh u)).2
  exact abs_lt.mpr ⟨by linarith,by linarith⟩

def Range (ε X H : ℝ) := 1 ≤ H ∧ H ≤ exp ((1/2-ε)*log (log X))

theorem adjust (hδ : 0 < δ) (hu : δ ≤ 1/2) (he : 0 < ε) :
    ∃ η, Loss δ η ∧ ∀ X, 1 < X → 0 ≤ log (log X) → ∀ H, Range ε X H → Allowed η X H := by
  let η := min (ε/8) (δ/128)
  have hm : 0 < η := by unfold η; positivity
  refine ⟨η,⟨hδ,hu,hm,min_le_right _ _⟩,?_⟩
  intro X _ hx H hh
  exact ⟨hh.1,hh.2.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith [show η ≤ ε/8 from min_le_left _ _]) hx))⟩

theorem rational (mt : Mertens) (a : Tail.Mean) (s : Shiu)
    (hδ : 0 < δ) (hu : δ ≤ 1/2) (he : 0 < ε)
    (hc : 0 < c) (ha : 0 < A) (hb : 0 < B) (hz : 0 < Z) :
    ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r → ∀ H, Range ε X H → ∀ u,
      |((tile r u (c/H) X A B).card:ℝ) / (X/H) - c*(A*B)| < Z := by
  obtain ⟨η,e,hm⟩ := adjust hδ hu he
  have hh := anchored mt a s e hc (log A) (log B) hz
  simp only [amount,exp_add,exp_log ha,exp_log hb] at hh
  filter_upwards [hh,eventually_gt_atTop (1:ℝ),late.eventually (eventually_ge_atTop (0:ℝ))]
    with X hh hx hj
  exact fun r hr H h => hh r hr H (hm X hx hj H h)

end Thin

end BeyondBox.Pairs
