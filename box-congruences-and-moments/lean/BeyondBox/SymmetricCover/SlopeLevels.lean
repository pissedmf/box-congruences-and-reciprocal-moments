module

public import BeyondBox.SymmetricCover.WeightedCells
public import BeyondBox.SymmetricCover.ExactWeight

/-!
# Local exponents along a unit slope and their exact support
-/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped Classical

namespace BeyondBox.SymmetricCover

open scoped ENNReal

theorem slope_shell {p : ℕ} [Fact p.Prime] {u v : ℤ_[p]} {k : ℕ}
    (hv : ¬(p : ℤ_[p]) ∣ v) :
    (u, v) ∈ onSlope (p : ℤ_[p]) (shell (p : ℤ_[p]) 0 k) ↔
      Level (p : ℤ_[p]) (u ^ 2 - v ^ 2) k := by
  obtain ⟨t, he⟩ := ((padic_local v hv).dvd : v ∣ u)
  rw [he, mul_comm v t, slope_mem hv]
  change Level (p : ℤ_[p]) (t ^ 2 - 1 - 0) k ↔ _
  have hp : Prime (p : ℤ_[p]) := PadicInt.prime_p
  have hn : ¬(p : ℤ_[p]) ∣ v ^ 2 := fun e => hv (hp.dvd_of_dvd_pow e)
  rw [sub_zero, show (t * v) ^ 2 - v ^ 2 = (t ^ 2 - 1) * v ^ 2 by ring,
    level_iff hp, level_iff hp, prime_pow_cancel hp hn, prime_pow_cancel hp hn]

variable {p : ℕ} [Fact p.Prime] {u t v c : ℤ_[p]} {k j : ℕ}

def contact (p : ℕ) [Fact p.Prime] (z : ℤ_[p] × ℤ_[p]) (k : ℕ) :=
  z ∈ onSlope (p : ℤ_[p]) (shell (p : ℤ_[p]) 0 k)

theorem contact.unique {z : ℤ_[p] × ℤ_[p]} (hk : contact p z k) (hj : contact p z j) : k = j :=
  Level.unique PadicInt.prime_p ((slope_shell hk.1).mp hk) ((slope_shell hk.1).mp hj)

theorem contact.intro (hv : ¬(p : ℤ_[p]) ∣ v) (hc : ¬(p : ℤ_[p]) ∣ c)
    (he : t ^ 2 - 1 = (p : ℤ_[p]) ^ k * c) : contact p (t * v, v) k :=
  (slope_mem hv t).mpr ⟨c, hc, by rw [sub_zero, he]⟩

theorem slope_off {s : Set ℤ_[p]} {z : ℤ_[p] × ℤ_[p]} (hs : s ⊆ shell (p : ℤ_[p]) 0 k)
    (h : ¬contact p z k) (l : ℕ) : slopeContribution p s l z = 0 := by
  apply indicator_of_notMem
  rintro ⟨hv, x, hx, he⟩
  exact h ⟨hv, x, hs hx, he⟩

def oddQuad (x : ℤ_[p]) := x.valuation % 2

theorem odd_chart (L : CubicTheory (p : ℤ_[p])) (hv : ¬(p : ℤ_[p]) ∣ v)
    (hc : ¬(p : ℤ_[p]) ∣ c) (he : t ^ 2 - 1 = (p : ℤ_[p]) ^ k * c)
    (hd : Level (p : ℤ_[p]) (residual (p : ℤ_[p]) c k) j) :
    modelWeight L oddQuad (t * v, v) =
      ENNReal.ofReal ((p : ℝ) ^ ((1 / 7 : ℝ) * (oddLoss L c k j : ℝ))) := by
  have hp : Prime (p : ℤ_[p]) := PadicInt.prime_p
  have hv₀ : v ≠ 0 := fun e => hv (by rw [e]; exact dvd_zero _)
  have hk := (slope_shell hv).mp (contact.intro hv hc he)
  have ha : (t * v) ^ 2 - v ^ 2 = (p : ℤ_[p]) ^ k * c * v ^ 2 := by
    rw [← he]
    ring
  have hj : Level (p : ℤ_[p]) (resolvent ((t * v) ^ 2 - v ^ 2) v) j := by
    rw [normalize_resolvent ha]
    exact hd.mul_unit hp (fun e => hv (hp.dvd_of_dvd_pow e))
  have hq : oddQuad (resolvent ((t * v) ^ 2 - v ^ 2) v) = j % 2 := by
    rw [oddQuad, hj.valuation]
  have hb : oddQuad (resolvent ((t * v) ^ 2 - v ^ 2) v) ≤ j := by
    rw [hq]
    exact Nat.mod_le _ _
  rw [modelWeight_level L oddQuad (Or.inr hv) hk hj hb, hq, normalize_branch L hv₀ ha]
  rfl

end BeyondBox.SymmetricCover
