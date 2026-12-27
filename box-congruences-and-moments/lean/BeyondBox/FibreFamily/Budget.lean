module

public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Order.Ring.Nat

/-!
# Uniform counts for the finite residue family
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BeyondBox.FibreFamily

variable {d p m b N D : ℕ}

/-- The lower bound on $p$ is independent of contact length. The
fraction $8/N$ is a convenient lower bound for the low dimension divided
by contact length. -/
theorem loss {I J : ℕ} (hd : 0 < d) (hp : p.Prime) (hn : 0 < N)
    (hm : 2*N ≤ m) (hl : 8*m ≤ D*N) (hi : D ≤ 2*I)
    (hr : d^(12*N) ≤ p) (h : p^(I-J) ≤ d^(4*m+2)) :
    m/N + 3 ≤ J := by
  let r := m / N
  have hr' : 2 ≤ r := (Nat.le_div_iff_mul_le hn).mpr hm
  have ha : r*N ≤ m := Nat.div_mul_le_self _ _
  have hb : m < (r+1)*N := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
  have hc : 4*r ≤ I := by
    apply Nat.le_of_mul_le_mul_right _ hn
    nlinarith [Nat.mul_le_mul_right N hi]
  have he : 4*m+2 ≤ 12*N*r := by nlinarith
  have hx : p^(I-J) ≤ p^r := calc
    _ ≤ d^(4*m+2) := h
    _ ≤ d^(12*N*r) := Nat.pow_le_pow_right hd he
    _ = (d^(12*N))^r := by rw [pow_mul]
    _ ≤ p^r := Nat.pow_le_pow_left hr _
  have hy := (Nat.pow_le_pow_iff_right hp.one_lt).mp hx
  change r + 3 ≤ J
  omega

theorem window {b : ℕ} (hn : 0 < N) (hm : 2*N ≤ m) (hb : b ≤ m) :
    0 < m/N ∧ b+2*m ≤ m/N * (6*N) := by
  have he : 2 ≤ m/N := (Nat.le_div_iff_mul_le hn).mpr hm
  have ha : m < (m/N+1)*N := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
  exact ⟨by omega,by nlinarith⟩

end BeyondBox.FibreFamily
