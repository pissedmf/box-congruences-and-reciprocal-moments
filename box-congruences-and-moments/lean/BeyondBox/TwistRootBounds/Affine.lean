module

public import BeyondBox.TwistRootBounds.Base
public import Mathlib.Algebra.Field.ZMod

/-!
# A uniform affine bound at good and bad prime powers
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistRootBounds

variable {A B : ℤ} {p k : ℕ}

theorem field_card (A B : ℤ) (hp : p.Prime) : (roots A B p).card ≤ 3 := by
  let : Fact p.Prime := ⟨hp⟩
  let P : Polynomial (ZMod p) := Polynomial.X ^ 3 + Polynomial.C (A : ZMod p) * Polynomial.X +
    Polynomial.C (B : ZMod p)
  have hdeg : P.natDegree = 3 := by
    have hl : (Polynomial.C (A : ZMod p) * Polynomial.X + Polynomial.C (B : ZMod p)).natDegree <
        (Polynomial.X ^ 3 : Polynomial (ZMod p)).natDegree := by
      refine lt_of_le_of_lt (Polynomial.natDegree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_le _ _) (by simp)
      · simp
    unfold P
    rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hl, Polynomial.natDegree_X_pow]
  have hne : P ≠ 0 := by intro h; rw [h, Polynomial.natDegree_zero] at hdeg; contradiction
  have hle : P.roots.toFinset.card ≤ 3 :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq hdeg)
  refine le_trans (card_le_card_of_injOn (fun x : ℕ => (x : ZMod p)) ?_ ?_) hle
  · intro x hx
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (roots_mem.mp hx).2
    change (x : ZMod p) ∈ P.roots.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    simpa [P, Polynomial.IsRoot, f] using h
  · intro x hx y hy he
    have h := congrArg ZMod.val he
    simpa only [ZMod.val_natCast_of_lt (roots_mem.mp hx).1,
      ZMod.val_natCast_of_lt (roots_mem.mp hy).1] using h

/-- Three labels identify a root. The second and third labels have at
most |disc|² and |disc| possible values, independently of p and k. -/
theorem affine_bound (hd : disc A B ≠ 0) (hp : p.Prime) (hk : 0 < k) :
    (roots A B (p ^ k)).card ≤ 3 * (disc A B).natAbs ^ 2 * (disc A B).natAbs := by
  let D := (disc A B).natAbs
  let N := p ^ k
  let tag := fun x : ℕ => ((x % p, x % (D ^ 2)), x * D / N)
  have hn : 0 < N := pow_pos hp.pos _
  have hD : 0 < D := Int.natAbs_pos.mpr hd
  let S := (roots A B p ×ˢ range (D ^ 2)) ×ˢ range D
  have hsize : S.card ≤ 3 * D ^ 2 * D := by
    unfold S
    rw [card_product, card_product, card_range, card_range]
    exact Nat.mul_le_mul_right D (Nat.mul_le_mul_right _ (field_card A B hp))
  refine le_trans (card_le_card_of_injOn tag ?_ ?_) hsize
  · intro x hx
    refine mem_product.mpr ⟨mem_product.mpr ⟨reduce hp.pos (dvd_pow_self _ hk.ne') hx,
      mem_range.mpr (Nat.mod_lt _ (pow_pos hD 2))⟩, mem_range.mpr ?_⟩
    change x * D / N < D
    rw [Nat.div_lt_iff_lt_mul hn, mul_comm D]
    exact Nat.mul_lt_mul_of_pos_right (roots_mem.mp hx).1 hD
  · intro x hx y hy he
    obtain ⟨h₁, hq⟩ := Prod.mk.inj he
    obtain ⟨hp', hs⟩ := Prod.mk.inj h₁
    have hdiff : disc A B ^ 2 ∣ (y : ℤ) - x := by
      have h := (Nat.modEq_iff_dvd (a := x) (b := y) (n := D ^ 2)).mp hs
      simpa [D, Int.natCast_natAbs, sq_abs] using h
    have hscaled := scaled_diff (k := k) (x := x) (y := y) hp
      (by simpa using (roots_mem.mp hx).2) (by simpa using (roots_mem.mp hy).2)
      (Nat.modEq_iff_dvd.mp hp') hdiff
    have hrem : x * D ≡ y * D [MOD N] := by
      rw [Nat.modEq_iff_dvd, Int.natCast_mul, Int.natCast_mul, ← sub_mul]
      unfold N D
      rw [Int.natCast_natAbs, Int.natCast_pow]
      rcases le_total 0 (disc A B) with h | h
      · rwa [abs_of_nonneg h]
      · rw [abs_of_nonpos h, mul_neg]
        exact dvd_neg.mpr hscaled
    change x * D / N = y * D / N at hq
    change x * D % N = y * D % N at hrem
    apply Nat.eq_of_mul_eq_mul_right hD
    exact (Nat.mod_add_div (x * D) N).symm.trans (by rw [hq, hrem, Nat.mod_add_div])

end BeyondBox.TwistRootBounds
