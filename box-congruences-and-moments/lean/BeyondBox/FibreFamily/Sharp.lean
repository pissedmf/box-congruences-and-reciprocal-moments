module

public import BeyondBox.FibreFamily.Special
public import BeyondBox.FibreFamily.Sequence
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# The stated linear proportion of independent first variations
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Scaling BeyondBox.Size BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {A : Subfield K}
  {z r : K} {m b d N ℓ : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m} {δ : ℝ}

theorem precise_loss {I J : ℕ} (hd : 0 < d) (hp : ℓ.Prime) (hn : 0 < N)
    (hm : 3*N ≤ m) (hl : 8 ≤ δ*N) (hδ : 0 < δ) (hi : δ*m < 2*(I:ℝ))
    (hr : d^(12*N) ≤ ℓ) (h : ℓ^(I-J) ≤ d^(4*m+2)) :
    ⌊δ*m/4⌋₊ + 3 ≤ J := by
  let q := m / N
  have hq : 3 ≤ q := (Nat.le_div_iff_mul_le hn).mpr hm
  have ha : q*N ≤ m := Nat.div_mul_le_self _ _
  have hb : m < (q+1)*N := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
  have he : 4*m+2 ≤ 12*N*q := by nlinarith
  have hx : ℓ^(I-J) ≤ ℓ^q := calc
    _ ≤ d^(4*m+2) := h
    _ ≤ d^(12*N*q) := Nat.pow_le_pow_right hd he
    _ = (d^(12*N))^q := by rw [pow_mul]
    _ ≤ ℓ^q := Nat.pow_le_pow_left hr _
  have hy := (Nat.pow_le_pow_iff_right hp.one_lt).mp hx
  have hu : (q:ℝ)*N ≤ m := by exact_mod_cast ha
  have hf := Nat.floor_le (show (0:ℝ) ≤ δ*m/4 by positivity)
  have ht : (⌊δ*m/4⌋₊:ℝ) + 3 + q ≤ I := by
    linarith [mul_le_mul_of_nonneg_left hu hδ.le,
      mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg q),
      show (3:ℝ) ≤ q by exact_mod_cast hq]
  have hx' : ⌊δ*m/4⌋₊ + 3 + q ≤ I := by exact_mod_cast ht
  omega

theorem Branch.precise {C : Contact R γ d b} {j : Fin 2} (B : Branch (C.motion j) d N)
    (G : GaussField D A z) [CharP K ℓ] [ExpChar (ground D A) ℓ]
    (hd : 0 < d) (hp : ℓ.Prime) (hn : 0 < N) (hm : 3*N ≤ m)
    (hl : 8 ≤ δ*N) (hδ : 0 < δ) (hi : δ*m < 2*(B.low.card:ℝ))
    (hr : d^(12*N) ≤ ℓ) :
    Indep D A ((C.cleared z).point j) z (insert r ∅) (⌊δ*m/4⌋₊+1) := by
  obtain ⟨J,hJ,hdeg,hpart⟩ := many_partials (ground D A) hp B.low B.free B.generates
  have hs := residue_degree D B.P A B.generic B.residues
  have hsize := precise_loss hd hp hn hm hl hδ hi
    hr (hdeg.trans (hs.trans B.hilbert.projection))
  have ha : Indep D A ((C.motion j).move.eval z) z ∅ (⌊δ*m/4⌋₊+2) := by
    apply G.independent (ℓ := ℓ) (fun y h => False.elim h) (C.motion j).integral_move
      (fun L hL => evaluate L hL.fixed (C.motion j).move) B.slot _ hpart hsize
    intro i hi'
    exact ((C.motion j).low (B.cutoff i (hJ hi'))).trans (B.identify i (hJ hi'))
  apply transfer (ha.fix R.ground)
  intro L hL
  have hb : Allowed D A z (insert r (insert r ∅)) L := by simpa using hL
  rw [(C.cleared z).equation hb]
  exact (evaluate L hL.fixed (C.motion j).move).symm

theorem Special.independent {C : Contact R γ d b} (T : Special C)
    (G : GaussField D A z) [CharP K ℓ]
    (hd : 0 < d) (hp : ℓ.Prime) (hn : 0 < N) (hm : 3*N ≤ m)
    (hl : 8 ≤ δ*N) (hδ : 0 < δ) (hi : δ*m < C.projected T.k)
    (hr : d^(12*N) ≤ ℓ) :
    ∃ j : Fin 2, Indep D A ((C.cleared z).point j) z (insert r ∅) (⌊δ*m/4⌋₊+1) := by
  have : CharP D.Res ℓ := residue_char D hp
  let L := Size.ground D A
  have : CharP L ℓ := L.subtype.charP L.subtype_injective _
  have : ExpChar L ℓ := (expChar_prime_iff _ hp).mpr ‹_›
  obtain ⟨j,B,hB⟩ := T.large_block hl hi
  exact ⟨j,B.precise G hd hp hn hm hl hδ hB hr⟩

end BeyondBox.FibreFamily
