module

public import BeyondBox.TwistLogTest.Shape

/-!
# Complex lines on the split quartic in the positive chart
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLogTest

def near (a b : ℕ) : ℝ := (a:ℝ)/(a+b:ℝ)
def far (a b : ℕ) : ℝ := (a:ℝ)/(a-b:ℝ)
def binary (a b : ℂ) : ℂ := a*b*(a-b)*(a+b)

/-- In the chart with all four coordinates nonzero, a line through
[a:b:c:d] has a second generator [as:br:cS:dR]. -/
def onLine (a b c d m n : ℕ) : Prop :=
  ∃ r s R S : ℂ, ¬(r = s ∧ r = R ∧ r = S) ∧
    ∀ t : ℂ, (n:ℂ)^2 * binary (a*(t+s)) (b*(t+r)) =
      (m:ℂ)^2 * binary (c*(t+S)) (d*(t+R))

private lemma ordered {a b : ℕ} (hb : 0 < b) (h : b < a) :
    OrderedFour (near a b) (far a b) := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have h' : (b:ℝ) < a := by exact_mod_cast h
  have hm := sub_pos.mpr h'
  have ha' := hb'.trans h'
  refine ⟨div_pos ha' (add_pos ha' hb'), (div_lt_one (add_pos ha' hb')).mpr ?_,
    (one_lt_div hm).mpr ?_⟩ <;> linarith

private def lineProduct (A B : ℝ) (r s t : ℂ) : ℂ :=
  (t+r) * (t+mix r s A) * (t+s) * (t+mix r s B)

private lemma split_line {a b : ℕ} (h : b < a) (r s t : ℂ) :
    binary (a*(t+s)) (b*(t+r)) = binary a b * lineProduct (near a b) (far a b) r s t := by
  have hm : (a:ℂ) - b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
  have hp : (a:ℂ) + b ≠ 0 := by exact_mod_cast (show a+b ≠ 0 by omega)
  have h1 : (a:ℂ)*(t+s) + b*(t+r) = (a+b:ℂ)*(t+mix r s (near a b)) := by
    simp only [mix,near,Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_natCast]
    field_simp
    ring
  have h2 : (a:ℂ)*(t+s) - b*(t+r) = (a-b:ℂ)*(t+mix r s (far a b)) := by
    simp only [mix,far,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_natCast]
    field_simp
    ring
  unfold binary lineProduct
  rw [h1,h2]
  ring

private lemma root_iff {A B : ℝ} {r s z : ℂ} :
    lineProduct A B r s (-z) = 0 ↔ ∃ t, mark A B t ∧ z = mix r s t := by
  have h (w : ℂ) : -z+w = 0 ↔ z = w := by
    rw [add_comm, ← sub_eq_add_neg, sub_eq_zero, eq_comm]
  simp only [lineProduct,mul_eq_zero,h]
  constructor
  · rintro (((hr | ha) | hs) | hb)
    · exact ⟨0,Or.inl rfl,by rwa [mix_zero]⟩
    · exact ⟨A,Or.inr (Or.inl rfl),ha⟩
    · exact ⟨1,Or.inr (Or.inr (Or.inl rfl)),by rwa [mix_one]⟩
    · exact ⟨B,Or.inr (Or.inr (Or.inr rfl)),hb⟩
  · rintro ⟨t,ht,he⟩
    rcases ht with rfl | rfl | rfl | rfl <;> simp [he]

private lemma cross_ratio {a b c d : ℕ} (hb : 0 < b) (hab : b < a)
    (hd : 0 < d)
    (hh : near a b = near c d ∨ (far a b - near a b)*near c d = far a b-1) :
    a*d = c*b ∨ (a+b)*d = (a-b)*c := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hm : (0:ℝ) < (a:ℝ)-b := sub_pos.mpr (by exact_mod_cast hab)
  have hp : (0:ℝ) < (a:ℝ)+b := by positivity
  have hq : (0:ℝ) < (c:ℝ)+d := by positivity
  rcases hh with he | he
  · left
    have he' := (div_eq_div_iff hp.ne' hq.ne').mp he
    exact_mod_cast (show (a:ℝ)*d = c*b by linarith)
  · right
    unfold near far at he
    field_simp at he
    have h' : ((a:ℝ)+b)*d = (a-b:ℝ)*c := by
      apply mul_left_cancel₀ hb'.ne'
      linarith
    rw [← Nat.cast_sub hab.le] at h'
    exact_mod_cast h'

theorem line_cross {a b c d m n : ℕ} (hb : 0 < b) (hab : b < a)
    (hd : 0 < d) (hcd : d < c) (hn : 0 < n)
    (he : (n:ℂ)^2 * binary a b = (m:ℂ)^2 * binary c d)
    (hline : onLine a b c d m n) :
    a*d = c*b ∨ (a+b)*d = (a-b)*c := by
  obtain ⟨r,s,R,S,hne,ht⟩ := hline
  have hx : (n:ℂ)^2 * binary a b ≠ 0 := by
    have ha : 0 < a := hb.trans hab
    have h1 : (a:ℂ)-b ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.ne')
    have h2 : (a:ℂ)+b ≠ 0 := by exact_mod_cast (show a+b ≠ 0 by omega)
    have ha' : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
    have hb' : (b:ℂ) ≠ 0 := by exact_mod_cast hb.ne'
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    exact mul_ne_zero (pow_ne_zero _ hn')
      (mul_ne_zero (mul_ne_zero (mul_ne_zero ha' hb') h1) h2)
  have hp (t) : lineProduct (near a b) (far a b) r s t =
      lineProduct (near c d) (far c d) R S t := by
    specialize ht t
    rw [split_line hab,split_line hcd,← mul_assoc,← mul_assoc,← he] at ht
    exact mul_left_cancel₀ hx ht
  apply cross_ratio hb hab hd
  refine complex_four (ordered hb hab) (ordered hd hcd) hne ?_ ?_
  · intro z hz
    apply root_iff.mp
    rw [hp]
    exact root_iff.mpr ⟨z,hz,rfl⟩
  · intro z hz
    apply root_iff.mp
    rw [← hp]
    exact root_iff.mpr ⟨z,hz,rfl⟩

end BeyondBox.TwistLogTest
