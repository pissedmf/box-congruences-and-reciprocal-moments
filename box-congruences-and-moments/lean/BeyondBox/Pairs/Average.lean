module

public import BeyondBox.Pairs.Law

/-!
# A prime draw shared by all sixteen frequencies
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

variable {α : Type*} [Fintype α]

abbrev Ix := Fin 8 ⊕ Fin 8
abbrev Freq := Ix → ℤ
abbrev Signs := Finset (Finset Ix)

theorem sixteen : Fintype.card Ix = 16 := by simp [Ix]

def active (k : Freq) (b : ℝ) : Signs := univ.filter fun s => |test k (sign s)| ≤ b

theorem mem_active {k : Freq} {s : Finset Ix} {b : ℝ} :
    s ∈ active k b ↔ |test k (sign s)| ≤ b := by simp [active]

theorem origin {k : Freq} {b : ℝ} (hk : ∑ i, k i = 0) (hb : 0 ≤ b) :
    univ ∈ active k b := by
  rw [mem_active]
  change |phase (fun i => (k i:ℝ)) univ| ≤ b
  simpa [phase,sign,← Int.cast_sum,hk] using hb

structure Bin (α : Type*) [Fintype α] where
  law : Law α
  angle : α → ℝ

namespace Bin

variable (B : Bin α)

def joint (k : Freq) := B.law.avg (fun p => ∏ i, cos (k i * B.angle p))

def oscillation (x : ℝ) := B.law.avg (fun p => cos (x*B.angle p))

theorem trivial (x : ℝ) : |B.oscillation x| ≤ 1 :=
  B.law.abs_le.trans (B.law.bound fun _ => abs_cos_le_one _)

theorem exact_average (k : Freq) :
    ∑ s : Finset Ix, B.oscillation (test k (sign s)) = 65536 * B.joint k := by
  rw [joint,← Law.mul]
  unfold oscillation
  rw [← Law.sum _ _ (fun p s => cos (test k (sign s) * B.angle p))]
  congr 1
  funext p
  simpa only [phase,test,LinearMap.coe_mk,AddHom.coe_mk,sixteen,show (2:ℝ)^16=65536 by norm_num] using
    cosine_average (fun i => (k i:ℝ)) (B.angle p)

theorem via_signs {k : Freq} {b : ℝ}
    (h : ∀ s, b < |test k (sign s)| → |B.oscillation (test k (sign s))| ≤ allowance) :
    |B.joint k| ≤ ((active k b).card:ℝ)/65536 + allowance := by
  have hu := abs_sum_le_sum_abs (fun s => B.oscillation (test k (sign s))) univ
  rw [exact_average,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<65536)] at hu
  have hd (s : Finset Ix) (_ : s ∈ univ) : |B.oscillation (test k (sign s))| ≤
      (if s ∈ active k b then 1 else 0) + allowance := by
    split
    · have ha : 0 ≤ allowance := by unfold allowance; positivity
      linarith [B.trivial (test k (sign s))]
    rename_i hn
    rw [zero_add]
    exact h _ (lt_of_not_ge (mt mem_active.mpr hn))
  have hh := hu.trans (sum_le_sum hd)
  rw [sum_add_distrib,sum_boole,filter_mem_eq_inter,univ_inter,
    sum_const,card_univ,Fintype.card_finset,sixteen,nsmul_eq_mul] at hh
  norm_num at hh
  linarith

end Bin

end BeyondBox.Pairs
