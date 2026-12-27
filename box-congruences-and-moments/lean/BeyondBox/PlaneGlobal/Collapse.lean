module

public import BeyondBox.PlaneGlobal.Cone

/-!
# Reduction kills the marked digits and every high table entry
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Scaling BeyondBox.PlaneDeformation BeyondBox.FibreFamily
open scoped Classical

namespace BeyondBox.PlaneGlobal

variable {k : Type} [Field k] {γ : Fin 2 → ℝ} {δ : ℝ}
  {T : Frozen k (Fin 2) γ δ} {W : Weights T}

def Weights.low (W : Weights T) (c : T.C) (a : Slot (T.m c)) : Prop :=
  T.l c ≤ a.2.val ∧ a.2.val * W.den c ≤ W.cap a.1

abbrev Low (W : Weights T) (c : T.C) := {a : Slot (T.m c) // W.low c a}

namespace Cone

variable (S : Cone W)

def measured (c : T.C) (a : Slot (T.m c)) :=
  read S.constants.lift (T.table c a.1 a.2.val) (S.digit a.1)

theorem measured_value (c : T.C) (a : Slot (T.m c)) (ha : T.l c ≤ a.2.val) :
    (S.measured c a : S.K) = S.r^(W.cap a.1-W.weight c a) * (S.table c a:S.K) :=
  (map_read _ S.D.ring.subtype _ _).trans (S.linear c a ha)

theorem measured_red (c : T.C) (a : Slot (T.m c)) :
    S.D.red (S.measured c a) =
      read (algebraMap k S.D.Res) (T.table c a.1 a.2.val) (S.D.red ∘ S.digit a.1) := by
  rw [measured,map_read,← S.compatible]
  rfl

theorem strict_zero (c : T.C) (a : Slot (T.m c))
    (ha : T.l c ≤ a.2.val) (hl : (a.2.val:ℝ) < γ a.1 * T.m c) :
    S.D.red (S.measured c a) = 0 := by
  have h : W.weight c a < W.cap a.1 :=
    (min_le_left _ _).trans_lt (W.strict c a.1 _ hl)
  have hn : (0:ℝ) < (W.cap a.1-W.weight c a:ℕ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt h)
  apply S.D.vanishes _ _ (add_pos_of_pos_of_nonneg (mul_pos hn S.pos) le_rfl)
  rw [S.measured_value c a ha]
  exact S.D.mul (S.value.pow _).high (S.D.nonnegative (S.table c a))

theorem digit_zero (hs : ∀ j, γ j ≤ 1) (j : Fin 2) (i : Fin (T.d j)) :
    S.D.red (S.digit j i) = 0 := by
  apply descend T (algebraMap k S.D.Res) j (S.D.red ∘ S.digit j) _ i
  intro c a ha hl
  have h : (a:ℝ) < T.m c :=
    hl.trans_le (mul_le_of_le_one_left (Nat.cast_nonneg _) (hs j))
  have hn : a < T.m c := by exact_mod_cast h
  let u : Slot (T.m c) := (j,⟨a,by omega⟩)
  exact (S.measured_red c u).symm.trans (S.strict_zero c u ha hl)

theorem high_zero (hs : ∀ j, γ j ≤ 1) (c : T.C) (a : Slot (T.m c))
    (h : ¬ W.low c a) : S.D.red (S.table c a) = 0 := by
  by_cases ha : T.l c ≤ a.2.val
  · have hw : W.weight c a = W.cap a.1 := min_eq_right (le_of_not_ge fun hl => h ⟨ha,hl⟩)
    have he : S.measured c a = S.table c a := by
      apply Subtype.ext
      rw [S.measured_value c a ha,hw,Nat.sub_self,pow_zero,one_mul]
    rw [← he,S.measured_red]
    exact read_zero _ _ _ (S.digit_zero hs _)
  rw [S.early c a (lt_of_not_ge ha),map_zero]

def projection (c : T.C) (i : Low W c) := S.D.red (S.table c i.val)

theorem upper (hs : ∀ j, γ j ≤ 1) :
    S.dim ≤ ∑ c, coordinateRank k (S.projection c) := by
  apply sum_rank k S.red S.projection
  intro i hi
  cases i with
  | inl a => exact False.elim (hi (S.digit_zero hs a.1 a.2))
  | inr a =>
    have hl : W.low a.1 a.2 := Classical.byContradiction fun h => hi (S.high_zero hs a.1 a.2 h)
    exact ⟨a.1,⟨a.2,hl⟩,rfl⟩

end Cone

end BeyondBox.PlaneGlobal
