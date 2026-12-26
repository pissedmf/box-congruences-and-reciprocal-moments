module

public import BeyondBox.Primitive.Groups

/-!
# The complementary case in prime transfer
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Size

namespace Primitive

open Point

variable {β A B D : ℝ} {s : Finset Point}

variable {p : ℕ} {v w : Point} {P : ℝ} {S : Finset ℕ}

open PrimeBins Sieve

variable {U V : ℝ}

theorem sift (m : Mertens) (ha : 0 < A) (hu : 20 ≤ U) (hv : U ≤ V)
    {k : ℕ} (hk : Even k) (hl : 3*(log V+2) ≤ k*log 2) :
    ((avoid (segmentN ⌊A⌋₊) (segment U V) 1).card:ℝ) ≤
      A * (2 * exp 2 * U / V) + exp (k*V) := by
  have hp : 1 ≤ U := by linarith
  have h₀ : 0 < U := by linarith
  have h₁ := h₀.trans_le hv
  have hm := abs_le.mp (accuracy m hu hv).start
  have ht : 3*mass (segment U V) ≤ k*log 2 := by linarith [log_nonneg hp]
  have he := upper_sieve (segment_distributed ⌊A⌋₊) (Nat.cast_nonneg _) zero_le_one
    (by decide : 0 < 1) (fun _ h => (mem_segment.mp h).1) hk ht h₁.le
    (fun _ h => (mem_segment.mp h).2.2.le)
  rw [Nat.cast_one,div_one,mul_one] at he
  have hh : exp (-mass (segment U V)) ≤ exp 2 * U / V := by
    have hh := exp_le_exp.mpr
      (show -mass (segment U V) ≤ 2 + log U - log V by linarith)
    rwa [exp_sub,exp_add,exp_log h₀,exp_log h₁] at hh
  refine he.trans (add_le_add ?_ le_rfl)
  refine mul_le_mul (Nat.floor_le ha.le) ?_ (by positivity) ha.le
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

theorem missing (m : Mertens) (ha : 0 < A) (hb : 0 < B) (hd : 0 < D)
    (h : ∀ v ∈ s, In β A B D v) (hu : 20 ≤ U) (hv : U ≤ V)
    {k : ℕ} (hk : Even k) (hl : 3*(log V+2) ≤ k*log 2)
    (hp : ∀ v ∈ s, ¬ present (segment U V) v.mul) :
    (s.card:ℝ) ≤ 4*A*B*D + 6*(A*(2 * exp 2 * U / V) + exp (k*V)) := by
  let t := avoid (segmentN ⌊A⌋₊) (segment U V) 1
  have ht (v) (hv : v ∈ s) : v.x ∈ t := by
    refine mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨(h _ hv).xpos,Nat.le_floor (h _ hv).xle⟩,one_dvd _⟩,?_⟩
    intro p h₁ h₂
    rw [Nat.div_one] at h₂
    exact hp v hv ⟨p,h₁,dvd_mul_of_dvd_left h₂ _⟩
  have hT : (t.card:ℝ) ≤ A := by
    have he : t ⊆ segmentN ⌊A⌋₊ := (filter_subset _ _).trans (filter_subset _ _)
    exact (Nat.cast_le.mpr ((card_le_card he).trans_eq (segment_card _))).trans
      (Nat.floor_le ha.le)
  refine (restrict hb hd h ht).trans ?_
  have hs : (t.card:ℝ) ≤ _ := sift m ha hu hv hk hl
  linarith [mul_le_mul_of_nonneg_right hT (show 0 ≤ B*D by positivity)]

end Primitive

end BeyondBox.Pairs
