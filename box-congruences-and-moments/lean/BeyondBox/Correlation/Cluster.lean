module

public import BeyondBox.Correlation.Scale

/-!
# Prime-power offsets force many near-coincident fractional parts
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc
open scoped Topology ContDiff ENNReal

namespace Correlation

variable {k d p q n m i j u v w L N : ℕ} {α x y z R A B C D t ε : ℝ} {a : ℤ}

open Sieve

def interval (q : ℕ) (a : ℤ) :=
  Set.Icc ((a:ℝ)/q+2/(q:ℝ)^2) ((a:ℝ)/q+3/(q:ℝ)^2)

def recurs (d : ℕ) (α : ℝ) :=
  ∃ᶠ p : ℕ in atTop, ∃ a : ℤ, α ∈ interval (p^d) a

theorem fractional {q i : ℕ} (hq : 0 < q) (hi : 0 ≤ (i:ℝ))
    (h : α ∈ interval q a) (hv : q ∣ i) :
    Int.fract (α*i) ≤ 3/(q:ℝ)^2*i := by
  have hl := h.1
  have hu := h.2
  let x := α-(a:ℝ)/q
  have hp : 0 ≤ x := by unfold x; linarith [show 0 ≤ 2/(q:ℝ)^2 by positivity]
  have ht : x ≤ 3/(q:ℝ)^2 := by unfold x; linarith
  obtain ⟨l,he⟩ := hv
  have he' : α*i = x*i+((a*l:ℤ):ℝ) := by
    unfold x
    rw [he]
    push_cast
    field_simp
    ring
  rw [he',Int.fract_add_intCast]
  unfold Int.fract
  exact (sub_le_self _ (by exact_mod_cast Int.floor_nonneg.mpr (mul_nonneg hp hi))).trans (mul_le_mul_of_nonneg_right ht hi)

theorem Scale.points (h : Scale d p L) (hα : α ∈ interval (p^d) a)
    (hi : i ∈ multiples (segmentN (L*p)) p) :
    ((L*p:ℕ):ℝ)*Int.fract (α*(i:ℝ)^d) ≤ radius := by
  have hp := h.primeSize
  have hn := h.pos
  obtain ⟨hs,hu⟩ := mem_filter.mp hi
  have he := fractional (pow_pos hp d) (Nat.cast_nonneg (i^d)) hα (pow_dvd_pow_of_dvd hu d)
  rw [Nat.cast_pow,Nat.cast_pow] at he
  have hl : (i:ℝ) ≤ L*p := by exact_mod_cast (mem_Icc.mp hs).2
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  refine le_trans (b := (L*p:ℝ)*(3/((p:ℝ)^d)^2*(L*p:ℝ)^d)) (by gcongr) ?_
  have ht := h.strong
  rw [pow_succ _ d] at ht
  unfold radius
  field_simp
  linarith

theorem Scale.many (h : Scale d p L) (hα : α ∈ interval (p^d) a)
    (hk : 2*(k+1) ≤ L) :
    (L:ℝ)^k ≤ statistic d (k+1) (L*p) α * (p:ℝ) *
      ((2:ℝ)^(k+1)*(k+1).factorial) := by
  have hl := h.pos
  have hp := h.primeSize
  have hc := count (fun _ => h.points hα) (filter_subset _ _) (k+1)
  rw [multiple_count,Nat.mul_div_cancel _ hp,div_le_iff₀ (by positivity),Nat.cast_mul] at hc
  have ht := (binomial hk).trans (mul_le_mul_of_nonneg_left hc (by positivity))
  rw [pow_succ _ k] at ht
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < L)
  linarith

end Correlation

end BeyondBox.Pairs
