module

public import BeyondBox.Endpoint.Fold

/-!
# A finite lower bound for arbitrarily accurate approximations
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Limit
open scoped Topology

namespace Endpoint

variable {α C H K s t ε X : ℝ} {m n p q M N u v d k : ℕ} {r : ℚ}

def severity (α : ℝ) (r : ℚ) := (r.den:ℝ)^3 * |α-(r:ℝ)|

theorem hit (h : |α-(r:ℝ)| * (N:ℝ)^3 ≤ s) (hn : 0 < N)
    (w : ℕ) (hw : w ≤ N^2) (hd : r.den ∣ w) : near_zero α s N w := by
  obtain ⟨k,rfl⟩ := hd
  have hp : 0 < (N:ℝ) := by exact_mod_cast hn
  have hr := r.den_pos
  refine ⟨r.num*k,?_⟩
  have he : ((r.num*k:ℤ):ℝ) = (r:ℝ)*(r.den*k:ℕ) := by rw [Rat.cast_def]; push_cast; field_simp
  rw [he,← sub_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
  refine (mul_le_mul_of_nonneg_left (by exact_mod_cast hw :
    ((r.den*k:ℕ):ℝ) ≤ (N:ℝ)^2) (abs_nonneg _)).trans ?_
  rw [le_div_iff₀ hp]
  linarith only [h]

theorem density (ht : 0 < t) (hq : 0 < q) (hm : 0 < M)
    (he : t*q ≤ g q*M) (hh : 4*((small q (1/t)).card:ℝ) ≤ g q)
    (P : ℕ → Prop) (hp : ∀ w : ℕ, w ≤ (3*M)^2 → q ∣ w → P w) :
    t/48 ≤ ((pairs P (3*M)).card:ℝ)/(3*M:ℕ) := by
  have hi : (q:ℝ) ≤ 1/t*g q*M := by
    rw [one_div,mul_assoc,inv_mul_eq_div,le_div_iff₀ ht,mul_comm]; exact he
  have hu := Endpoint.square hq hi hh
  have hv := (folded q M).trans (Nat.mul_le_mul_left 2 (many P hp))
  have hv' : ((collection q M).card:ℝ) ≤ 2*(pairs P (3*M)).card := by exact_mod_cast hv
  rw [le_div_iff₀ (by positivity : (0:ℝ)<(3*M:ℕ)),Nat.cast_mul,Nat.cast_ofNat]
  apply le_of_mul_le_mul_right _ (by exact_mod_cast hq : (0:ℝ) < q)
  linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg M),hu,
    mul_le_mul_of_nonneg_right hv' (Nat.cast_nonneg q)]

theorem cluster (ht : 0 < t) (hm : 0 < M)
    (h₀ : t*r.den ≤ g r.den*M) (h₁ : g r.den*M ≤ 2*t*r.den)
    (h₂ : 4*((small r.den (1/t)).card:ℝ) ≤ g r.den)
    (h : 216*t^3 * severity α r ≤ s * g r.den^3) :
    t/48 ≤ statistic α s (3*M) := by
  have hp := zero_lt_one.trans_le (gone r.den_pos)
  apply density ht r.den_pos hm h₀ h₂
  apply hit (r:=r) _ (by positivity)
  apply le_of_mul_le_mul_right _ (pow_pos hp 3)
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h₁ 3)
    (show 0 ≤ 27*|α-(r:ℝ)| by positivity)
  unfold severity at h
  push_cast
  linarith only [h,he]

end Endpoint

end BeyondBox.Pairs
