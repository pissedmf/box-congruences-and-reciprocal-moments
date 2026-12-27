module

public import BeyondBox.Limit.Difference

/-!
# Quantitative strip estimates in the difference triangle
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs BeyondBox.Pairs.Limit
open scoped Classical

namespace BeyondBox.ApproxPath

variable {P : ℕ → Prop} {X A E d e s t z : ℝ} {n : ℕ}

/-- Absolute discrepancy of all anchored rectangles of normalized sides at most two. -/
def Rectangles (P : ℕ → Prop) (X A E : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → a ≤ 2 → b ≤ 2 →
    |((rect P X a b).card : ℝ) - A * (a*b)| ≤ E

/-- Unnormalized integral after scaling both coordinates. -/
def tally (P : ℕ → Prop) (X d e : ℝ) (f : ℝ → ℝ → ℝ) :=
  integral P X 2 (fun x y => f (d*x) (e*y)) * X

/-- Corner estimates needed in a single strip. -/
def Corner (P : ℕ → Prop) (X A E d e a b : ℝ) : Prop :=
  0 < a/d → 0 < b/e → a/d ≤ 2 → b/e ≤ 2 →
    |((rect P X (a/d) (b/e)).card : ℝ) - A * (a/d*(b/e))| ≤ E

theorem Corner.origin_bound {a b : ℝ} (h : Corner P X A E d e a b) (hx : 0 < X)
    (hE : 0 ≤ E) (hd : 1 ≤ d) (he : 1 ≤ e)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : a ≤ 2) (hv : b ≤ 2) :
    |tally P X d e (Limit.origin a b) - A/(d*e)*(a*b)| ≤ E := by
  have hd' := zero_lt_one.trans_le hd
  have he' := zero_lt_one.trans_le he
  have hi : (fun x y => Limit.origin a b (d*x) (e*y)) = corner (a/d) (b/e) := by
    funext x y
    have hh : 0 < d*x ↔ 0 < x := mul_pos_iff_of_pos_left hd'
    have hj : 0 < e*y ↔ 0 < y := mul_pos_iff_of_pos_left he'
    simp only [Limit.origin,corner,hh,hj,le_div_iff₀ hd',le_div_iff₀ he',mul_comm x d,mul_comm y e]
  rw [tally,hi]
  rcases ha.eq_or_lt with rfl | ha
  · have hz : corner (0/d) (b/e) = fun _ _ => 0 := by
      funext x y
      rw [zero_div]
      unfold corner
      split <;> grind
    rw [hz]
    simpa [integral] using hE
  rcases hb.eq_or_lt with rfl | hb
  · have hz : corner (a/d) (0/e) = fun _ _ => 0 := by
      funext x y
      rw [zero_div]
      unfold corner
      split <;> grind
    rw [hz]
    simpa [integral] using hE
  have au := (div_le_self ha.le hd).trans hu
  have bv := (div_le_self hb.le he).trans hv
  rw [at_corner P hx (by positivity) (by positivity) au bv,div_mul_cancel₀ _ hx.ne',
    show A/(d*e)*(a*b) = A*(a/d*(b/e)) by ring]
  exact h (by positivity) (by positivity) au bv

theorem strip_bound (hx : 0 < X) (hE : 0 ≤ E)
    (hd : 1 ≤ d) (he : 1 ≤ e) (hs : 0 ≤ s) (ht : s ≤ t) (hu : t ≤ 1)
    (hz : 0 ≤ z) (hv : z ≤ 1)
    (h : ∀ a ∈ ({s,t} : Finset ℝ), ∀ b ∈ ({z,2-z} : Finset ℝ), Corner P X A E d e a b) :
    |tally P X d e (strip s t z) - A/(d*e)*((t-s)*(2-2*z))| ≤ 4*E := by
  have hi : strip s t z = (fun x y => (Limit.origin t (2-z) x y - Limit.origin s (2-z) x y) -
      (Limit.origin t z x y - Limit.origin s z x y)) := by
    funext x y
    unfold strip Limit.origin
    grind
  have hh a ha b hb := (h a ha b hb).origin_bound hx hE hd he
  have h₁ := abs_le.mp (hh t (by simp) (2-z) (by simp) (hs.trans ht)
    (by linarith) (by linarith) (by linarith))
  have h₂ := abs_le.mp (hh s (by simp) (2-z) (by simp) hs
    (by linarith) (by linarith) (by linarith))
  have h₃ := abs_le.mp (hh t (by simp) z (by simp) (hs.trans ht) hz (by linarith) (by linarith))
  have h₄ := abs_le.mp (hh s (by simp) z (by simp) hs hz (by linarith) (by linarith))
  rw [hi,abs_le]
  simp only [tally,Limit.sub] at h₁ h₂ h₃ h₄ ⊢
  constructor <;> linarith only [h₁,h₂,h₃,h₄]

def sites (n : ℕ) (z : ℝ) : Finset ℝ :=
  (range (n+1)).biUnion (fun i => {i*z, 2-i*z})

theorem sites_next (n : ℕ) (z : ℝ) :
    sites (n+1) z = sites n z ∪ {n*z+z,2-(n*z+z)} := by
  rw [sites,sites,range_add_one,biUnion_insert]
  simp only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,union_comm]

theorem cut_bound (hx : 0 < X) (hE : 0 ≤ E) (hd : 1 ≤ d) (he : 1 ≤ e)
    (hz : 0 < z) (hn : n*z ≤ 1)
    (h : ∀ a ∈ sites n z, ∀ b ∈ sites n z, Corner P X A E d e a b) :
    A/(d*e)*(shape (n*z)-n*z*z) - n*(4*E) ≤ tally P X d e (cut (n*z)) ∧
    tally P X d e (cut (n*z)) ≤ A/(d*e)*(shape (n*z)+n*z*z) + n*(4*E) := by
  have hd' := zero_lt_one.trans_le hd
  have he' := zero_lt_one.trans_le he
  induction n with
  | zero =>
    have hh : tally P X d e (cut 0) = 0 := by
      have hj : integral P X 2 (fun x y => cut 0 (d*x) (e*y)) =
          integral P X 2 (fun _ _ => 0) := by
        apply le_antisymm <;> apply Limit.mono P hx <;> intro x y h₁ h₂ <;>
          simp [cut, (mul_pos hd' h₁).not_ge]
      rw [tally,hj]
      simp [integral]
    simp [shape,hh]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hn ⊢
    have hp : 0 ≤ n*z := by positivity
    have ht : n*z ≤ n*z+z := by linarith
    have hsub : sites n z ⊆ sites (n+1) z := by
      rw [sites_next]
      exact subset_union_left
    have hu := ih (ht.trans hn) (fun a ha b hb => h a (hsub ha) b (hsub hb))
    have hprev : ({n*z,2-n*z} : Finset ℝ) ⊆ sites (n+1) z :=
      Subset.trans (fun a ha => mem_biUnion.mpr ⟨n,mem_range.mpr (by omega),ha⟩) hsub
    have hnext : ({n*z+z,2-(n*z+z)} : Finset ℝ) ⊆ sites (n+1) z := by
      rw [sites_next]
      exact subset_union_right
    have hor : ({n*z,n*z+z} : Finset ℝ) ⊆ sites (n+1) z := by
      intro a ha
      simp only [mem_insert,mem_singleton] at ha
      rcases ha with rfl | rfl
      · exact hprev (by simp)
      · exact hnext (by simp)
    have h₁ := (abs_le.mp (strip_bound hx hE hd he hp ht hn (hp.trans ht) hn
      (fun a ha b hb => h a (hor ha) b (hnext hb)))).1
    have h₂ := (abs_le.mp (strip_bound hx hE hd he hp ht hn hp (ht.trans hn)
      (fun a ha b hb => h a (hor ha) b (hprev hb)))).2
    have lo := mul_le_mul_of_nonneg_right (Limit.mono P hx 2
      (f:=fun x y => cut (n*z) (d*x) (e*y) + strip (n*z) (n*z+z) (n*z+z) (d*x) (e*y))
      (g:=fun x y => cut (n*z+z) (d*x) (e*y))
      (fun x y ha hb => (one_strip ht (mul_pos hd' ha) (mul_pos he' hb)).1)) hx.le
    have up := mul_le_mul_of_nonneg_right (Limit.mono P hx 2
      (f:=fun x y => cut (n*z+z) (d*x) (e*y))
      (g:=fun x y => cut (n*z) (d*x) (e*y) + strip (n*z) (n*z+z) (n*z) (d*x) (e*y))
      (fun x y ha hb => (one_strip ht (mul_pos hd' ha) (mul_pos he' hb)).2)) hx.le
    simp only [Limit.add,add_mul] at lo up
    simp only [shape,tally] at hu h₁ h₂ ⊢
    constructor
    · linarith only [hu.1,h₁,lo]
    · linarith only [hu.2,h₂,up]

end BeyondBox.ApproxPath
