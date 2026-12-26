module

public import BeyondBox.Grids.Primes

/-!
# Pruning nearby fractions leaves many choices in every parent interval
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

namespace Batch

variable (g : Batch d R)

def zone {d : ℕ} {R : ℝ} (x : ℝ) (p : ℕ) :=
  band (p^d) (x+1/(4*R)) (x+3/(4*R))

def discard (p : ℕ) :=
  g.S.biUnion fun r => small (p^d) (r^d) ((scale d*g.X)^2*g.gap)

def kept (x : ℝ) (p : ℕ) :=
  zone (d:=d) (R:=R) x p \ (Sieve.multiples (segmentN (p^d)) p ∪ g.discard p)

theorem removed (h : p ∈ g.S) :
    ((g.discard p).card:ℝ) ≤ g.X/(40*R) := by
  have hr := g.rp
  have hx := g.positive
  have hs := scale_pos d
  have hm := zero_lt_one.trans_le g.sp
  have hd : 0 < g.gap := by unfold gap; positivity
  have ht := sum_le_card_nsmul g.S
    (fun r => ((small (p^d) (r^d) ((scale d*g.X)^2*g.gap)).card:ℝ))
    (2*((scale d*g.X)^2*g.gap))
    (fun r _ => size_small (pow_pos (g.valid p h).1.pos d) _ (by positivity))
  rw [nsmul_eq_mul,← Nat.cast_sum] at ht
  refine (Nat.cast_le.mpr card_biUnion_le).trans (ht.trans ?_)
  rw [gap]
  field_simp
  norm_num

theorem nonunits (h : p ∈ g.S) :
    ((Sieve.multiples (segmentN (p^d)) p).card:ℝ) ≤ g.X/(100*R) := by
  rw [multiple_count]
  have hr := g.rp
  have hx := g.positive
  have hp : (g.P:ℝ) < p := by exact_mod_cast (g.valid p h).2.1
  have hu := g.pos.trans hp
  refine Nat.cast_div_le.trans ?_
  rw [Nat.cast_pow,div_le_div_iff₀ hu (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (g.bounds h).2 (show 0 ≤ 100*R by positivity),
    mul_le_mul_of_nonneg_right (g.large.trans hp.le) hx.le]

theorem plentiful (h : p ∈ g.S) (hx : 0 ≤ x) (he : x+1/R ≤ 1) :
    g.X/(4*R) ≤ ((g.kept x p).card:ℝ) := by
  let q := p^d
  let U := Sieve.multiples (segmentN q) p
  have hr := g.rp
  have hl : x+3/(4*R) ≤ 1 := by linarith [show 3/(4*R) ≤ 1/R by field_simp; norm_num]
  have ht := band_lower (pow_pos (g.valid p h).1.pos d)
    (by positivity : 0 < x+1/(4*R)) hl
  have hz : g.X/(2*R)-1 ≤ ((zone (d:=d) (R:=R) x p).card:ℝ) := by
    refine le_trans ?_ ht
    rw [Nat.cast_pow]
    field_simp
    linarith [(g.bounds h).1]
  have hs : zone (d:=d) (R:=R) x p ⊆ g.kept x p ∪ (U ∪ g.discard p) := by
    intro i hi
    by_cases hh : i ∈ U ∪ g.discard p
    · exact mem_union_right _ hh
    exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,hh⟩)
  have hh := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _))
  have hu := g.nonunits h
  have hd := g.removed h
  have hv := Nat.cast_le (α:=ℝ) |>.mpr hh
  push_cast at hv
  change (U.card:ℝ) ≤ _ at hu
  have hy : 100 ≤ g.X/R := (le_div_iff₀ hr).mpr g.xr
  field_simp at hz hd hu hy ⊢
  linarith [mul_le_mul_of_nonneg_left hv hr.le]

end Batch

end Grids

end Correlation

end BeyondBox.Pairs
