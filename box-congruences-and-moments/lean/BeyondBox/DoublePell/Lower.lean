module

public import BeyondBox.DoublePell.Embedding
public import BeyondBox.DoublePell.Spectrum

/-!
# The integral norm obstruction at the first N levels
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DoublePell

variable {d : ℕ} {α : ℝ}

/-- A quadratic order representative with a common positive denominator. -/
def InField (d : ℕ) (α : ℝ) : Prop :=
  ∃ (A : ℕ) (a : ℤ√(d : ℤ)), 0 < A ∧ posEmb a = (A : ℝ)*α

/-- Integrality after conjugation gives a lower bound on the product of magnitudes. -/
theorem norm_ge_one (hs : ¬ IsSquare d) {z : ℤ√(d : ℤ)} (hz : posEmb z ≠ 0) :
    1 ≤ |posEmb z| * |negEmb z| := by
  have hn : negEmb z ≠ 0 := by
    intro h
    have he := negEmb_injective hs (h.trans (map_zero negEmb).symm)
    exact hz (he ▸ map_zero posEmb)
  have h := mul_ne_zero hz hn
  rw [emb_mul] at h
  rw [← abs_mul, emb_mul]
  let q := z.re^2 - (d : ℤ)*z.im^2
  have hq : q ≠ 0 := by exact_mod_cast h
  have hq' : (1:ℤ) ≤ |q| := by have hpos := abs_pos.mpr hq; omega
  exact_mod_cast hq'

private theorem sq_gap_bound {N m n : ℕ} {C : ℝ}
    (hm : (m : ℝ) ≤ C * Real.sqrt N) (hn : (n : ℝ) ≤ C * Real.sqrt N) :
    |(m : ℝ)^2 - (n : ℝ)^2| ≤ C^2 * N := by
  have h₁ := pow_le_pow_left₀ (Nat.cast_nonneg _) hm 2
  have h₂ := pow_le_pow_left₀ (Nat.cast_nonneg _) hn 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at h₁ h₂
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (sq_nonneg _)).trans h₁,
    (sub_le_self _ (sq_nonneg _)).trans h₂⟩

/-- The lower estimate includes equal first coordinates, without splitting cases. -/
theorem billiard_lower (hs : ¬ IsSquare d) (hα : 0 < α) (hi : Irrational α)
    (hf : InField d α) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N → c / N ≤ δ α N := by
  obtain ⟨A,a,hA,ha⟩ := hf
  obtain ⟨C,hC,h⟩ := δ_attained (b := α) hα
  let B := (|negEmb a| + A) * C^2
  have hB : 0 < B := by unfold B; positivity
  refine ⟨1 / (A * B),by positivity,?_⟩
  intro N hN
  have hN' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨m,n,r,s,_,_,_,_,hm,hn,hr,ht,hne,he⟩ := h le_rfl le_rfl hi hN
  let z : ℤ√(d : ℤ) := a * ((m : ℤ√(d : ℤ))^2 - (r : ℤ√(d : ℤ))^2) +
    (A : ℤ√(d : ℤ)) * ((n : ℤ√(d : ℤ))^2 - (s : ℤ√(d : ℤ))^2)
  have hp : posEmb z = A * (level α m n - level α r s) := by
    simp only [z,map_add,map_mul,map_sub,map_pow,map_natCast,ha,level]
    ring
  have hnz : posEmb z ≠ 0 := by
    rw [hp]
    exact mul_ne_zero (by positivity) (sub_ne_zero.mpr (fun h => hne (level_inj hi h)))
  have hb : |negEmb z| ≤ B * N := by
    simp only [z,map_add,map_mul,map_sub,map_pow,map_natCast]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) A)]
    exact (add_le_add
      (mul_le_mul_of_nonneg_left (sq_gap_bound hm hr) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (sq_gap_bound hn ht) (Nat.cast_nonneg A))).trans_eq
      (by unfold B; ring)
  have hprod := (norm_ge_one hs hnz).trans (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
  rw [hp,abs_mul,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) A),← he] at hprod
  rw [div_div, div_le_iff₀ (by positivity)]
  exact hprod.trans_eq (by ring)

end BeyondBox.DoublePell
