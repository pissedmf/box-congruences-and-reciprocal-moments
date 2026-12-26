module

public import BeyondBox.Pairs.Smooth

/-!
# The actual half-open prime bins and the classical Mertens input
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter PrimeSum Buckets
open scoped ContDiff

namespace PrimeBins

def before (t : ℝ) := (range ⌈exp t⌉₊).filter Nat.Prime

theorem mem_before {p : ℕ} {t : ℝ} :
    p ∈ before t ↔ p.Prime ∧ log p < t := by
  rw [before,mem_filter,mem_range,Nat.lt_ceil,and_comm]
  exact and_congr_right fun hp => (log_lt_iff_lt_exp (by exact_mod_cast hp.pos)).symm

theorem mono : Monotone before := by
  intro x y h p hp
  simp only [mem_before] at hp ⊢
  exact ⟨hp.1,hp.2.trans_le h⟩

def segment (U V : ℝ) := before V \ before U

theorem mem_segment {p : ℕ} {U V : ℝ} :
    p ∈ segment U V ↔ p.Prime ∧ log p ∈ Set.Ico U V := by
  rw [segment,Finset.mem_sdiff,mem_before,mem_before,Set.mem_Ico]
  grind

/-- The strict endpoint form follows by a left limit in Dusart,
Estimates of some functions over primes without R.H., Theorem 6.10. -/
def Mertens : Prop :=
  ∃ B : ℝ, ∀ t : ℝ, 20 ≤ t → |mass (before t) - (log t + B)| ≤ 1/t^2

theorem accuracy (h : Mertens) {U V : ℝ} (hu : 20 ≤ U) (hv : U ≤ V) :
    Accurate (segment U V) U V 2 := by
  obtain ⟨B,hB⟩ := h
  refine ⟨by linarith,hv,by norm_num,fun _ hp => (mem_segment.mp hp).2,?_⟩
  intro t ht
  have he : (segment U V).filter (fun p : ℕ => t ≤ log p) = segment t V := by
    ext p
    simp only [mem_filter,mem_segment,Set.mem_Ico]
    grind
  rw [tail,he,segment,mass,sum_sdiff_eq_sub (mono ht.2)]
  change |mass (before V) - mass (before t) - _| ≤ _
  have ht' := hu.trans ht.1
  have ht₀ : 0 < t := by linarith
  have hh := (hB V (hu.trans hv)).trans (div_le_div_of_nonneg_left zero_le_one
    (show 0 < t^2 by positivity) (pow_le_pow_left₀ (by linarith) ht.2 _))
  have hj := hB t ht'
  rw [show (2:ℝ) = 1 + 1 by norm_num,add_div]
  exact (show mass (before V) - mass (before t) - (log V - log t) =
    (mass (before V) - (log V+B)) - (mass (before t) - (log t+B)) by ring) ▸
      (abs_sub _ _).trans (add_le_add hh hj)

def primes (q : ℝ) (j : BoxIndex) := segment (lower q j) (upper q j)

theorem separate (q : ℝ) (hq : 0 ≤ q) (j k : BoxIndex) (p : ℕ)
    (hj : p ∈ primes q j) (hk : p ∈ primes q k) : j = k := by
  have hn (a b : BoxIndex) (ha : p ∈ primes q a) (hb : p ∈ primes q b) : b ≤ a := by
    by_contra! hab
    have he : level a + 1 ≤ level b := by
      unfold level
      exact add_le_add_left (by exact_mod_cast (show a.val+1 ≤ b.val from hab)) _
    have hl : upper q a ≤ lower q b := exp_le_exp.mpr (mul_le_mul_of_nonneg_left he hq)
    exact ((mem_segment.mp ha).2.2.trans_le hl).not_ge (mem_segment.mp hb).2.1
  exact le_antisymm (hn _ _ hk hj) (hn _ _ hj hk)

end PrimeBins

end BeyondBox.Pairs
