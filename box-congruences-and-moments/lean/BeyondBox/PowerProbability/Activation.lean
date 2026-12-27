module

public import BeyondBox.PowerProbability.AbsoluteGame
public import BeyondBox.PowerProbability.Separation
public import Mathlib.Tactic.FieldSimp

/-!
# At most one active rational center in a turn
-/

@[expose] public section

noncomputable section

open Filter
open scoped Classical

namespace BeyondBox.PowerProbability

def sparse (Y : Set ℝ) (R : ℝ) : Prop :=
  ∀ Q ∈ Y, 1 ≤ Q ∧ ∀ W ∈ Y, Q < W → R * Q^2 ≤ W

structure Active (Y : Set ℝ) (R β a : ℝ) (b : Turn) (Q : ℝ) (i : ℕ) : Prop where
  mem : Q ∈ Y
  bound : R^i ≤ Q
  lo : β * a < b.radius * (Q * R^i)
  hi : b.radius * (Q * R^i) ≤ a

variable {Y : Set ℝ} {R β a : ℝ} {b : Turn} {Q W : ℝ} {i j : ℕ}

private theorem scale_le (hY : sparse Y R) (hR : 1 < R)
    (h : Active Y R β a b Q i) (h' : Active Y R β a b W j)
    (hlt : Q < W ∨ (Q = W ∧ i < j)) :
    R * (Q * R^i) ≤ W * R^j := by
  have hQ := (hY Q h.mem).1
  have hW := (hY W h'.mem).1
  rcases hlt with hlt | ⟨rfl, hlt⟩
  · calc
      _ ≤ R * Q^2 := by rw [sq]; gcongr; exact h.bound
      _ ≤ W := (hY Q h.mem).2 W h'.mem hlt
      _ ≤ _ := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hR.le)
  · rw [mul_left_comm, ← pow_succ']
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR.le hlt) (by linarith)

theorem active_unique (hY : sparse Y R) (hR : 1 < R) (hβ : R * β = 2)
    (ha : 0 < a) (hb : 0 < b.radius)
    (h : Active Y R β a b Q i) (h' : Active Y R β a b W j) : Q = W ∧ i = j := by
  have hn {q w : ℝ} {k l : ℕ} (h₁ : Active Y R β a b q k)
      (h₂ : Active Y R β a b w l) (hlt : q < w ∨ (q = w ∧ k < l)) : False := by
    have hh := (mul_lt_mul_of_pos_left h₁.lo (zero_lt_one.trans hR))
    rw [← mul_assoc R β, hβ, mul_left_comm R b.radius] at hh
    have ht := mul_le_mul_of_nonneg_left (scale_le hY hR h₁ h₂ hlt) hb.le
    linarith [h₂.hi]
  rcases lt_trichotomy Q W with hq | hq | hq
  · exact (hn h h' (.inl hq)).elim
  · refine ⟨hq, le_antisymm (le_of_not_gt ?_) (le_of_not_gt ?_)⟩
    · exact fun hij => hn h' h (.inr ⟨hq.symm, hij⟩)
    · exact fun hij => hn h h' (.inr ⟨hq, hij⟩)
  · exact (hn h' h (.inl hq)).elim

def atRisk (Y : Set ℝ) (R β a : ℝ) (p : ℕ) (b : Turn) (z : ℝ) : Prop :=
  ∃ (Q : ℝ) (i e m : ℕ) (v : ℤ), Active Y R β a b Q i ∧
    0 < m ∧ (↑(1 * p^e * m) : ℝ) ≤ Q ∧ (m : ℝ) < R * R^i ∧
    z = (v : ℝ) / ↑(1 * p^e * m) ∧ |b.center - z| ≤ (1 + β/2) * b.radius

/-- This is the local reason one full deletion is enough. -/
theorem risk_unique {p : ℕ} (hp : 0 < p) (hY : sparse Y R)
    (hR : 1 < R) (hβ : R * β = 2) (hβ' : β < 1/3)
    (ha : 0 < a) (ha' : a * R = 1/10) (hb : 0 < b.radius) {z z' : ℝ}
    (hz : atRisk Y R β a p b z) (hz' : atRisk Y R β a p b z') : z = z' := by
  obtain ⟨Q, i, e, m, v, h, hm, hQ, hm', rfl, hz⟩ := hz
  obtain ⟨W, j, f, n, w, h', hn, hW, hn', rfl, hz'⟩ := hz'
  obtain ⟨rfl, rfl⟩ := active_unique hY hR hβ ha hb h h'
  by_contra hne
  have hsep := separation hp one_pos hm hn hQ hW hm' hn' hne
  have hpQ := zero_lt_one.trans_le (hY Q h.mem).1
  have hr := zero_lt_one.trans hR
  have ht : 0 < Q * (R * R^i) := by positivity
  have hh := (div_le_iff₀ ht).mp hsep
  have he (x y : ℝ) (hx : |b.center - x| ≤ (1 + β/2) * b.radius)
      (hy : |b.center - y| ≤ (1 + β/2) * b.radius) :
      |x-y| * (Q * (R * R^i)) < 1 := by
    have hd := abs_sub_le x b.center y
    rw [abs_sub_comm x b.center] at hd
    have h₁ : |x-y| ≤ 3 * b.radius := by nlinarith
    have h₂ : b.radius * (Q * R^i) * R ≤ 1 / 10 :=
      (mul_le_mul_of_nonneg_right h.hi hr.le).trans_eq ha'
    linarith [mul_le_mul_of_nonneg_right h₁ ht.le]
  exact (he _ _ hz hz').not_ge hh

/-- If no center is active, deleting the midpoint keeps shrinkage uniform. -/
def chooseDeletion (Y : Set ℝ) (R β a : ℝ) (p : ℕ) (b : Turn) : ℝ :=
  if h : ∃ z, atRisk Y R β a p b z then h.choose else b.center

theorem deletion_close {p : ℕ} (hβ : 0 < β) (hb : 0 < b.radius) :
    |b.center - chooseDeletion Y R β a p b| ≤ (1 + β/2) * b.radius := by
  unfold chooseDeletion
  split
  next h =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hz⟩ := h.choose_spec
    exact hz
  next => rw [sub_self, abs_zero]; positivity

theorem deletion_eq {p : ℕ} (hp : 0 < p) (hY : sparse Y R)
    (hR : 1 < R) (hβ : R * β = 2) (hβ' : β < 1/3)
    (ha : 0 < a) (ha' : a * R = 1/10) (hb : 0 < b.radius)
    {z : ℝ} (hz : atRisk Y R β a p b z) :
    chooseDeletion Y R β a p b = z := by
  have h := Exists.intro z hz
  rw [chooseDeletion, dite_eq_left h]
  exact risk_unique hp hY hR hβ hβ' ha ha' hb h.choose_spec hz

end BeyondBox.PowerProbability
