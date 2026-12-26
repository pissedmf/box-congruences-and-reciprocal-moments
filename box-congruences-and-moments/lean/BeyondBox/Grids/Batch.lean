module

public import BeyondBox.Grids.Grid

/-!
# A family of pairwise coprime prime-power grids for the next generation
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

open Hyperbola (congr complete_row)
namespace Grids

variable {b M P r : ℕ} {U V X Y Z Δ : ℝ}

def scale (d : ℕ) := (8:ℝ)^d

structure Batch (d : ℕ) (R : ℝ) where
  P : ℕ
  S : Finset ℕ
  X : ℝ
  eq : X = (P:ℝ)^d
  valid : ∀ p ∈ S, p.Prime ∧ P < p ∧ p ≤ 8*P
  many : (P:ℝ) ≤ S.card*log (8*P)
  large : 100*scale d*R ≤ P
  room : 10000*(scale d)^2*R*S.card ≤ X
  depth : R^2 ≤ log P
  degree : 2 ≤ d
  base : 1 ≤ R

theorem scale_one (d : ℕ) : 1 ≤ scale d := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8)

theorem scale_pos (d : ℕ) : 0 < scale d := zero_lt_one.trans_le (scale_one d)

namespace Batch

variable (g : Batch d R)

def gap := 1/(100*(scale d)^2*R*g.S.card*g.X)

def next := (scale d*g.X)^2

def capacity := (g.S.card:ℝ)*g.X/(16*R)

include g in
theorem rp : 0 < R := zero_lt_one.trans_le g.base

theorem largeR : 100*R ≤ g.P := by
  have := g.rp
  nlinarith [scale_one d,g.large]

theorem pp : 100 ≤ (g.P:ℝ) := by linarith [g.largeR,g.base]

theorem pos : 0 < (g.P:ℝ) := by linarith [g.pp]

theorem sp : 1 ≤ (g.S.card:ℝ) := by
  have h : g.S.card ≠ 0 := by
    intro he
    have ht := g.many
    rw [he,Nat.cast_zero,zero_mul] at ht
    exact g.pos.not_ge ht
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

theorem xp : (g.P:ℝ) ≤ g.X := by
  rw [g.eq]
  exact le_self_pow₀ (by linarith [g.pp]) (by have := g.degree; omega)

theorem xr : 100*R ≤ g.X := g.largeR.trans g.xp

theorem big : 100 ≤ g.X := g.pp.trans g.xp

theorem positive : 0 < g.X := g.pos.trans_le g.xp

theorem bounds (h : p ∈ g.S) :
    g.X ≤ (p:ℝ)^d ∧ (p:ℝ)^d ≤ scale d*g.X := by
  obtain ⟨_,ha,hb⟩ := g.valid _ h
  rw [g.eq,scale,← mul_pow]
  constructor
  · exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast ha.le) _
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hb) _

theorem space : 100/g.X^2 ≤ g.gap := by
  have hr := g.rp
  have := g.positive
  have hm := zero_lt_one.trans_le g.sp
  have hs := scale_pos d
  unfold gap
  field_simp
  linarith [g.room]

theorem cap : 4 ≤ g.capacity := by
  unfold capacity
  rw [le_div_iff₀ (mul_pos (by norm_num) g.rp)]
  linarith [mul_le_mul_of_nonneg_right g.sp g.positive.le,g.xr,g.rp]

theorem grow : 2*R ≤ g.next := by
  rw [next]
  have ht := le_mul_of_one_le_left g.positive.le (scale_one d)
  nlinarith [g.xr,g.big]
end Batch

end Grids

end Correlation

end BeyondBox.Pairs
