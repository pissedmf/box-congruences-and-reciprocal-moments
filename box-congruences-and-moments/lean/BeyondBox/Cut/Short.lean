module

public import BeyondBox.Cut.Common

/-!
# The short shift for a simultaneous cut

A strict pigeonhole count supplies a nonzero integer vector. Dilation up
to a maximal admissible multiple makes one digit comparable to its width
divided by k and keeps every image in the selected subgroup.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.Cut

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W]
  (h : Widths ι) (a : (ι → ℤ) →+ W) {k : ℕ}

def Short (h : Widths ι) (k : ℕ) (v : ι → ℤ) : Prop :=
  ∀ i, (k : ℤ) * |v i| < (h.side i : ℤ)

theorem close_digits {u v d : ℤ} (hd : 0 < d)
    (he : ↑k * u / d = ↑k * v / d) : (k : ℤ) * |u-v| < d := by
  rw [← abs_of_nonneg (Int.natCast_nonneg k), ← abs_mul, mul_sub, abs_lt]
  have h₁ := Int.lt_ediv_add_one_mul_self (↑k * u) hd
  have h₂ := Int.lt_ediv_add_one_mul_self (↑k * v) hd
  have h₃ := Int.ediv_mul_le (↑k * u) hd.ne'
  have h₄ := Int.ediv_mul_le (↑k * v) hd.ne'
  rw [he, add_mul, one_mul] at h₁
  rw [add_mul, one_mul] at h₂
  rw [he] at h₃
  omega

theorem short_difference (G : AddSubgroup W) (b : W) (hk : 1 ≤ k)
    (hc : k ^ Fintype.card ι < (slice h.grid a G b).card) :
    ∃ v, v ≠ 0 ∧ a v ∈ G ∧ Short h k v := by
  let X := slice h.grid a G b
  let z (x : X) (i : ι) := (k : ℤ) * x.val i / (h.side i : ℤ)
  have hn (x : X) i : 0 ≤ z x i :=
    Int.ediv_nonneg (mul_nonneg (by positivity)
      ((h.mem_grid _).mp (mem_slice.mp x.property).1 i).1) (by positivity)
  have hu (x : X) i : (z x i).toNat < k := by
    have hp : 0 < (h.side i : ℤ) := by exact_mod_cast h.pos i
    have hh : z x i < k := (Int.ediv_lt_iff_lt_mul hp).mpr
      (mul_lt_mul_of_pos_left ((h.mem_grid _).mp (mem_slice.mp x.property).1 i).2
        (by exact_mod_cast hk))
    omega
  let f (x : X) (i : ι) : Fin k := ⟨_,hu x i⟩
  obtain ⟨x,y,hxy,he⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simpa [Fintype.card_fun,X] using hc)
  refine ⟨x.val - y.val, sub_ne_zero.mpr (fun e => hxy (Subtype.ext e)), ?_, fun i => ?_⟩
  · rw [map_sub]
    simpa using G.sub_mem (mem_slice.mp x.property).2 (mem_slice.mp y.property).2
  · have hv : (z x i).toNat = (z y i).toNat := congrArg Fin.val (congrFun he i)
    have hx := hn x i
    have hy := hn y i
    exact close_digits (by exact_mod_cast h.pos i) (show z x i = z y i by omega)

omit [Fintype ι] [DecidableEq ι] in
theorem enlarge {G : AddSubgroup W} (hk : 1 ≤ k)
    {v : ι → ℤ} (hv : v ≠ 0) (ha : a v ∈ G) (hs : Short h k v) :
    ∃ w, a w ∈ G ∧ Short h k w ∧ ∃ j, (h.side j : ℤ) ≤ 2 * k * |w j| := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  change v i ≠ 0 at hi
  let P (r : ℕ) := Short h k (r • v)
  have h1 : P 1 := by simpa [P] using hs
  have hb (r : ℕ) (hr : P r) : r ≤ h.side i := by
    have hh := hr i
    rw [Pi.smul_apply, nsmul_eq_mul, abs_mul, abs_of_nonneg (Int.natCast_nonneg r)] at hh
    have hv' : (1 : ℤ) ≤ |v i| := by have := abs_pos.mpr hi; omega
    have hl : (r : ℤ) ≤ k * ((r : ℤ) * |v i|) :=
      (le_mul_of_one_le_right (by positivity) hv').trans
        (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hk))
    exact_mod_cast (hl.trans hh.le)
  let r := Nat.findGreatest P (h.side i)
  have hr : P r := Nat.findGreatest_spec (hb 1 h1) h1
  have hp : 1 ≤ r := Nat.le_findGreatest (hb 1 h1) h1
  have bad : ¬ P (2*r) := by
    intro ht
    have : 2*r ≤ r := Nat.le_findGreatest (hb _ ht) ht
    omega
  unfold P Short at bad
  push Not at bad
  obtain ⟨j,hj⟩ := bad
  refine ⟨r • v, by rw [map_nsmul]; exact G.nsmul_mem ha _, hr, j, ?_⟩
  rw [mul_smul, Pi.smul_apply, two_smul, ← two_mul, abs_mul, abs_of_pos (by decide : (0:ℤ)<2)] at hj
  exact hj.trans_eq (by ring)

end BeyondBox.Cut
