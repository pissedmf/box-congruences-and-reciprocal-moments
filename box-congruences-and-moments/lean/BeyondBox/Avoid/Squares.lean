module

public import BeyondBox.Avoid.Localize

/-!
# The sparse set of denominators with a large square divisor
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

open Grids
namespace Cantor

variable {b M P r : ℕ} {U V X Y Z Δ : ℝ}

def dyad (n : ℕ) := Ico (2^n) (2^(n+1))

def squares (n : ℕ) := (dyad n).filter (fun b => ∃ s : ℕ, n^2 < 4*s ∧ s^2 ∣ b)

theorem dyadic (h : b ∈ dyad n) : (2:ℝ)^n ≤ b ∧ (b:ℝ) < 2^(n+1) := by
  exact_mod_cast mem_Ico.mp h

private theorem power (hn : 4 ≤ n) : n^2 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ 2]; nlinarith

theorem few_squares (hn : 4 ≤ n) :
    ((squares n).card:ℝ) ≤ 32*(2:ℝ)^n/(n:ℝ)^2 := by
  let m := n^2/4
  let D := 2^(n+1)
  let T := Ico m (D+1)
  have hl : 8 ≤ n^2 := by nlinarith
  have hm : 2 ≤ m := by unfold m; omega
  have h₁ : (n:ℝ)^2 ≤ 8*m := by
    exact_mod_cast (show n^2 ≤ 8*m by unfold m; omega)
  have hv : m ≤ D := by
    have he := power hn
    exact (Nat.div_le_self _ _).trans (he.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hs : squares n ⊆ T.biUnion (fun s => Sieve.multiples (segmentN D) (s^2)) := by
    intro b h
    obtain ⟨hb,s,hh,hd⟩ := mem_filter.mp h
    obtain ⟨hu,ht⟩ := mem_Ico.mp hb
    have hp := (by positivity : 0 < 2^n).trans_le hu
    have hq := Nat.le_of_dvd hp hd
    have hD : b < D := ht
    refine mem_biUnion.mpr ⟨s,mem_Ico.mpr ⟨by unfold m; omega,?_⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,ht.le⟩,hd⟩⟩
    nlinarith
  have hc := (card_le_card hs).trans card_biUnion_le
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_sum]
  let f := fun i : ℕ => (D:ℝ)/i
  have hu (s : ℕ) (h : s ∈ T) :
      ((Sieve.multiples (segmentN D) (s^2)).card:ℝ) ≤ 2*(f s-f (s+1)) := by
    have hp : 0 < s := by have := mem_Ico.mp h; omega
    rw [multiple_count]
    refine Nat.cast_div_le.trans ?_
    rw [Nat.cast_pow s 2]
    unfold f
    rw [Nat.cast_succ]
    have hD : 0 < (D:ℝ) := by unfold D; positivity
    field_simp
    have hv : (1:ℝ) ≤ s := by exact_mod_cast hp
    linarith [mul_le_mul_of_nonneg_left hv (show 0 ≤ (D:ℝ)*s by positivity)]
  refine (sum_le_sum hu).trans ?_
  rw [← Finset.mul_sum]
  have hh : ∑ i ∈ T, (f i-f (i+1)) = f m-f (D+1) := by
    rw [show T = Ico m (D+1) from rfl,sum_Ico_eq_sub _ (by omega),
      sum_range_sub',sum_range_sub']
    ring
  rw [hh]
  refine le_trans (b:=2*f m) (by unfold f; linarith [show 0 ≤ (D:ℝ)/(D+1:ℕ) by positivity]) ?_
  unfold f D
  rw [Nat.cast_pow,Nat.cast_ofNat,pow_succ (2:ℝ) n]
  have : 0 < m := by omega
  have : 0 < n := by omega
  field_simp
  linarith

end Cantor

end Correlation

end BeyondBox.Pairs
