module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp

/-!
# Angular separation of primitive directions
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistDirections

variable {V : Type*}

/-- Spacing in one real chart. The proof removes the leftmost point. -/
theorem separated_in_interval (s : Finset V) (f : V → ℝ) {a b δ : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ) (h : ∀ x ∈ s, f x ∈ Set.Icc a b)
    (gap : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → δ ≤ |f x - f y|) :
    (s.card : ℝ) ≤ 1 + (b-a) / δ := by
  rw [← sub_le_iff_le_add', le_div_iff₀ hδ]
  induction s using Finset.strongInductionOn generalizing a with
  | _ s ih =>
    by_cases hn : s.Nonempty
    · obtain ⟨x,hx,hmin⟩ := exists_min_image s f hn
      let t := s.erase x
      have ht : t ⊂ s := erase_ssubset hx
      have hcard : (t.card : ℝ) + 1 = s.card := by
        exact_mod_cast card_erase_add_one hx
      have hl : ∀ y ∈ t, f y ∈ Set.Icc (f x + δ) b := by
        intro y hy
        obtain ⟨hyx,hys⟩ := mem_erase.mp hy
        have hg := gap y hys x hx hyx
        rw [abs_of_nonneg (sub_nonneg.mpr (hmin y hys))] at hg
        exact ⟨by linarith, (h y hys).2⟩
      by_cases hnt : t.Nonempty
      · obtain ⟨y,hy⟩ := hnt
        have h' := ih t ht ((hl y hy).1.trans (hl y hy).2) hl
          (fun u hu v hv => gap u (ht.1 hu) v (ht.1 hv))
        rw [← hcard]
        linarith [(h x hx).1]
      · rw [← hcard, not_nonempty_iff_eq_empty.mp hnt]
        simp [hab]
    · rw [not_nonempty_iff_eq_empty.mp hn]
      simp
      linarith

/-- Coordinates on a prescribed span modulo q. -/
def onLine (q : ℤ) (r v : ℤ × ℤ) : Prop :=
  ∃ c d e : ℤ, v.1 = c*r.1 + q*d ∧ v.2 = c*r.2 + q*e

def cross (v w : ℤ × ℤ) := v.1*w.2 - w.1*v.2

theorem line_divides_cross {q : ℤ} {r v w : ℤ × ℤ}
    (hv : onLine q r v) (hw : onLine q r w) : q ∣ cross v w := by
  obtain ⟨a,b,c,h1,h2⟩ := hv
  obtain ⟨d,e,f,h3,h4⟩ := hw
  refine ⟨a*r.1*f + b*d*r.2 + q*b*f - d*r.1*c - e*a*r.2 - q*e*c, ?_⟩
  rw [cross,h1,h2,h3,h4]
  ring

def slope (x : ℤ × ℤ) : ℝ := (x.2 : ℝ) / x.1

theorem line_gap {q : ℤ} {r v w : ℤ × ℤ} {H : ℝ}
    (hH : 0 < H) (hv : onLine q r v) (hw : onLine q r w)
    (hv' : v.1 ≠ 0) (hw' : w.1 ≠ 0) (hvH : |(v.1:ℝ)| ≤ H)
    (hwH : |(w.1:ℝ)| ≤ H) (h : cross v w ≠ 0) :
    (q : ℝ) / H^2 ≤ |slope v - slope w| := by
  have hq : q ≤ |cross v w| := by
    apply Int.le_of_dvd (abs_pos.mpr h)
    rcases le_total 0 (cross v w) with hp | hn
    · rw [abs_of_nonneg hp]
      exact line_divides_cross hv hw
    · obtain ⟨i,hi⟩ := line_divides_cross hv hw
      rw [abs_of_nonpos hn, hi]
      exact ⟨-i, by rw [mul_neg]⟩
  have he : (cross v w : ℝ) = (slope w - slope v) * ((v.1:ℝ)*w.1) := by
    have hv0 : (v.1:ℝ) ≠ 0 := by exact_mod_cast hv'
    have hw0 : (w.1:ℝ) ≠ 0 := by exact_mod_cast hw'
    unfold slope cross
    push_cast
    field_simp
  have hq' : (q:ℝ) ≤ |(cross v w : ℝ)| := by exact_mod_cast hq
  rw [he, abs_mul, abs_mul, abs_sub_comm] at hq'
  rw [div_le_iff₀ (by positivity : 0 < H^2), sq]
  exact hq'.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hvH hwH (abs_nonneg _) hH.le) (abs_nonneg _))

/-- Applying the separation bound to any interval of one projective chart. -/
theorem arc_interval (s : Finset (ℤ × ℤ)) {r : ℤ × ℤ} {m : ℕ} {H a b : ℝ}
    (hH : 0 < H) (hm : 0 < m) (hab : a ≤ b)
    (hv : ∀ v ∈ s, onLine ((m:ℤ)^2) r v ∧ v.1 ≠ 0 ∧ |(v.1:ℝ)| ≤ H ∧ slope v ∈ Set.Icc a b)
    (hne : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → cross v w ≠ 0) :
    (s.card : ℝ) ≤ 1 + H^2 / (m:ℝ)^2 * (b-a) := by
  have hδ : 0 < ((m:ℤ)^2:ℤ) / H^2 := by positivity
  have hc := separated_in_interval s slope hab hδ (fun v hv' => (hv v hv').2.2.2)
    (fun v hv' w hw' h => line_gap hH (hv v hv').1 (hv w hw').1 (hv v hv').2.1
      (hv w hw').2.1 (hv v hv').2.2.1 (hv w hw').2.2.1 (hne v hv' w hw' h))
  push_cast at hc
  exact hc.trans_eq (by field_simp)

end BeyondBox.TwistDirections
