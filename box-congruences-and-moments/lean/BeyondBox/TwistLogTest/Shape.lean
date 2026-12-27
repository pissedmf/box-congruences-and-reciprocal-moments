module

public import BeyondBox.TwistLogTest.Base
public import Mathlib.Basic.Complex.Basic

/-!
# Four ordered points on an affine line
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLogTest

/-- Two interior points in a normalized quadruple. -/
structure OrderedFour (A B : ℝ) : Prop where
  pos : 0 < A
  low : A < 1
  high : 1 < B

def mark (A B x : ℝ) : Prop := x = 0 ∨ x = A ∨ x = 1 ∨ x = B

lemma OrderedFour.bounds {A B x : ℝ} (h : OrderedFour A B) (hx : mark A B x) :
    0 ≤ x ∧ x ≤ B := by
  obtain ⟨h0,h1,h2⟩ := h
  rcases hx with rfl | rfl | rfl | rfl <;> constructor <;> linarith

private lemma middle_order {A B x y : ℝ} (h : OrderedFour A B)
    (hx : mark A B x) (hy : mark A B y) (h0 : 0 < x) (hlt : x < y)
    (hB : y < B) : x = A ∧ y = 1 := by
  obtain ⟨_,ha,_⟩ := h
  rcases hx with hx | hx | hx | hx <;> rcases hy with hy | hy | hy | hy <;>
    first | exact ⟨hx,hy⟩ | exfalso; linarith

/-- An affine equivalence of normalized quadruples either preserves or
reverses the order of the two interior points. -/
theorem affine_four {A B C D u v : ℝ} (h : OrderedFour A B) (k : OrderedFour C D)
    (hfor : ∀ z, mark C D z → mark A B (u+v*z))
    (hback : ∀ z, mark A B z → ∃ y, mark C D y ∧ u+v*y = z) :
    A = C ∨ (B-A)*C = B-1 := by
  have hu : mark A B u := by simpa using hfor 0 (Or.inl rfl)
  have hd := hfor D (Or.inr (Or.inr (Or.inr rfl)))
  have hc := hfor C (Or.inr (Or.inl rfl))
  have ht : mark A B (u+v) := by simpa using hfor 1 (Or.inr (Or.inr (Or.inl rfl)))
  obtain ⟨x,hx,he⟩ := hback 0 (Or.inl rfl)
  obtain ⟨y,hy,hf⟩ := hback B (Or.inr (Or.inr (Or.inr rfl)))
  have hb : 0 < B := by linarith [h.high]
  rcases le_or_gt 0 v with hv | hv
  · have hu0 : u = 0 := by linarith [(h.bounds hu).1,mul_nonneg hv (k.bounds hx).1]
    have htop : u+v*D = B := by
      linarith [(h.bounds hd).2,mul_le_mul_of_nonneg_left (k.bounds hy).2 hv]
    have hv' : 0 < v := by
      by_contra! hn
      have he' : v = 0 := le_antisymm hn hv
      rw [he',zero_mul] at htop
      linarith
    obtain ⟨h1,h2⟩ := middle_order h hc ht
      (by linarith [mul_pos hv' k.pos])
      (by linarith [mul_lt_mul_of_pos_left k.low hv'])
      (by linarith [mul_lt_mul_of_pos_left k.high hv'])
    have h3 : v = 1 := by linarith
    left
    rw [h3,hu0] at h1
    linarith
  · have huB : u = B := by
      linarith [(h.bounds hu).2,mul_nonpos_of_nonpos_of_nonneg hv.le (k.bounds hy).1]
    have hend : u+v*D = 0 := by
      linarith [(h.bounds hd).1,mul_le_mul_of_nonpos_left (k.bounds hx).2 hv.le]
    obtain ⟨h1,h2⟩ := middle_order h ht hc
      (by linarith [mul_lt_mul_of_neg_left k.high hv])
      (by linarith [mul_lt_mul_of_neg_left k.low hv])
      (by linarith [mul_neg_of_neg_of_pos hv k.pos])
    right
    rw [huB] at h1 h2
    rw [show B - A = -v by linarith]
    linarith

def mix (r s : ℂ) (z : ℝ) : ℂ := r + z*(s-r)

@[simp] lemma mix_zero (r s : ℂ) : mix r s 0 = r := by simp [mix]
@[simp] lemma mix_one (r s : ℂ) : mix r s 1 = s := by simp [mix]

/-- Project a common complex line onto its real coordinate. -/
lemma complex_four {A B C D : ℝ} {r s R S : ℂ}
    (h : OrderedFour A B) (k : OrderedFour C D)
    (hn : ¬(r = s ∧ r = R ∧ r = S))
    (hf : ∀ z, mark C D z → ∃ t, mark A B t ∧ mix R S z = mix r s t)
    (hb : ∀ z, mark A B z → ∃ t, mark C D t ∧ mix r s z = mix R S t) :
    A = C ∨ (B-A)*C = B-1 := by
  have hrs : s-r ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    obtain ⟨i,_,hi⟩ := hf 0 (Or.inl rfl)
    obtain ⟨j,_,hj⟩ := hf 1 (Or.inr (Or.inr (Or.inl rfl)))
    rw [mix_zero,he] at hi
    rw [mix_one,he] at hj
    simp only [mix,sub_self,mul_zero,add_zero] at hi hj
    exact hn ⟨he.symm,hi.symm,hj.symm⟩
  let F : ℂ → ℝ := fun w => ((w-r)/(s-r)).re
  let u := ((R-r)/(s-r)).re
  let v := ((S-R)/(s-r)).re
  have h1 (t : ℝ) : F (mix r s t) = t := by
    unfold F mix
    rw [add_sub_cancel_left,mul_div_cancel_right₀ _ hrs,Complex.ofReal_re]
  have h2 (t : ℝ) : F (mix R S t) = u + v*t := by
    have hx : (mix R S t-r)/(s-r) = (R-r)/(s-r) + t*((S-R)/(s-r)) := by
      unfold mix
      ring
    unfold F u v
    rw [hx,Complex.add_re,Complex.re_ofReal_mul,mul_comm]
  refine affine_four (u := u) (v := v) h k ?_ ?_
  · intro z hz
    obtain ⟨t,ht,he⟩ := hf z hz
    rwa [← h2,he,h1]
  · intro z hz
    obtain ⟨t,ht,he⟩ := hb z hz
    exact ⟨t,ht,by rw [← h2,← he,h1]⟩

end BeyondBox.TwistLogTest
