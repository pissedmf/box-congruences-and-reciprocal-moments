module

public import BeyondBox.ApproxPath.Rational
public import BeyondBox.ApproxPath.Powers

/-!
# Quadratic counts at an irrational coefficient from six tests
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs BeyondBox.Pairs.Limit
open scoped Classical

namespace BeyondBox.ApproxPath

variable {N : ℕ} {α β ε s σ ρ ν C t : ℝ} {r : ℚ}

theorem perturb (h : |α-β| * (N:ℝ)^2 ≤ ε) (t : ℝ) :
    (pairs (closeZero α t) N).card ≤ (pairs (closeZero β (t+ε)) N).card := by
  apply card_le_card
  rintro ⟨i,j⟩ hp
  obtain ⟨hi,hj,hN,k,hk⟩ := mem_pairs.mp hp
  refine mem_pairs.mpr ⟨hi,hj,hN,k,?_⟩
  have hx : ((j^2-i^2:ℕ):ℝ) ≤ (N:ℝ)^2 := by
    exact_mod_cast (Nat.sub_le (j^2) (i^2)).trans (Nat.pow_le_pow_left hN 2)
  have he : |β*((j^2-i^2:ℕ):ℝ)-α*((j^2-i^2:ℕ):ℝ)| ≤ ε := by
    rw [← sub_mul,abs_mul,abs_sub_comm,abs_of_nonneg (by positivity : 0 ≤ ((j^2-i^2:ℕ):ℝ))]
    exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans h
  rw [abs_le] at he hk ⊢
  constructor <;> linarith

def polygonCost (σ ρ C s : ℝ) := 5*(4*s+8*rectCost σ ρ C s)

theorem rational_pair (h : ∀ j ∈ signs, BoxTest (j*r) N s σ ρ C)
    (hN : 0 < N) (hσ : 0 < σ) (hν : 0 < ν) (hs : 0 < s) (hC : 0 < C)
    (hρ : 2*ν ≤ ρ) (hρ' : ρ ≤ 1) (hl : s/2 ≤ t) (hu : t ≤ 2*s)
    (ht' : 2*(t*(N:ℝ)^(-σ)) < 1) :
    |((pairs (closeZero r (t*(N:ℝ)^(-σ))) N).card : ℝ) - t*(N:ℝ)^(2-σ)| ≤
      polygonCost σ ρ C s * (N:ℝ)^(2-σ-ν) := by
  let m := ⌈(N:ℝ)^ν⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity)
  have hN' : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp : (0:ℝ) < N := by positivity
  have ht : 0 < t := by linarith
  have h₁ : (N:ℝ)^ν ≤ m := Nat.le_ceil _
  have h₂ : (m:ℝ) ≤ 2*(N:ℝ)^ν := by
    have hh : (m:ℝ) < (N:ℝ)^ν+1 := Nat.ceil_lt_add_one (by positivity)
    linarith [Real.one_le_rpow hN' hν.le]
  have hc := rectCost_pos σ ρ hC hs
  have hmain : 2*t*(N:ℝ)^(2-σ) / m ≤ 4*s*(N:ℝ)^(2-σ-ν) := by
    rw [Real.rpow_sub hp (2-σ),← mul_div_assoc]
    exact div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith : 2*t ≤ 4*s) (by positivity))
      (by positivity) h₁
  have herr : 4*m*(rectCost σ ρ C s * (N:ℝ)^(2-σ-ρ)) ≤
      8*rectCost σ ρ C s * (N:ℝ)^(2-σ-ν) := by
    calc
      _ ≤ 4*(2*(N:ℝ)^ν)*(rectCost σ ρ C s * (N:ℝ)^(2-σ-ρ)) := by gcongr
      _ = 8*rectCost σ ρ C s * (N:ℝ)^(ν+(2-σ-ρ)) := by rw [Real.rpow_add hp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hN' (by linarith)) (by positivity)
  have hz := pair_bound (P:=closeZero r (t*(N:ℝ)^(-σ)))
    (six_corners h hN hσ (by linarith) hρ' hl hu ht ht') hN hm (by positivity) (by positivity)
  rw [show 2*t*(N:ℝ)^(2-σ)/2=t*(N:ℝ)^(2-σ) by ring] at hz
  refine hz.trans ?_
  unfold polygonCost
  linarith only [hmain,herr]

theorem ApproxTest.pair (h : ApproxTest α σ ρ ν s) (hσ : 0 < σ) (hν : 0 < ν)
    (hs : 0 < s) (hρ : 2*ν ≤ ρ) (hu : ρ ≤ 1) : PairSaving α σ ν s := by
  obtain ⟨C,hC,h⟩ := h
  have hc := rectCost_pos σ ρ hC hs
  refine ⟨polygonCost σ ρ C s+C,by unfold polygonCost; positivity,?_⟩
  filter_upwards [h,decay (A:=C) (neg_neg_of_pos hν) (half_pos hs),
    decay (A:=4*s) (neg_neg_of_pos hσ) zero_lt_one,eventually_gt_atTop (0:ℕ)]
    with N hh hν' hσ' hN
  obtain ⟨r,hr,hb⟩ := hh
  have hp : (0:ℝ) < N := by positivity
  let e := C*(N:ℝ)^(-ν)
  have he : e < s/2 := hν'
  have he' : 0 < e := by unfold e; positivity
  have ha : |α-(r:ℝ)| * (N:ℝ)^2 ≤ e*(N:ℝ)^(-σ) := by
    refine (mul_le_mul_of_nonneg_right hr (by positivity)).trans_eq ?_
    unfold e
    rw [mul_assoc,mul_assoc,← Real.rpow_add hp,
      ← Real.rpow_two (N:ℝ),← Real.rpow_add hp]
    congr 2
    ring
  have ha' : |(r:ℝ)-α| * (N:ℝ)^2 ≤ e*(N:ℝ)^(-σ) := by rwa [abs_sub_comm]
  have up := Nat.cast_le (α:=ℝ) |>.mpr (perturb ha (s*(N:ℝ)^(-σ)))
  have lo := Nat.cast_le (α:=ℝ) |>.mpr (perturb ha' ((s-e)*(N:ℝ)^(-σ)))
  rw [← add_mul] at up
  rw [← add_mul,sub_add_cancel] at lo
  have ht : 2*((s+e)*(N:ℝ)^(-σ)) < 1 := by
    linarith [mul_le_mul_of_nonneg_right he.le (show 0 ≤ (N:ℝ)^(-σ) by positivity),
      mul_nonneg hs.le (show 0 ≤ (N:ℝ)^(-σ) by positivity)]
  have ht' : 2*((s-e)*(N:ℝ)^(-σ)) < 1 := by
    linarith [mul_pos he' (show 0 < (N:ℝ)^(-σ) by positivity)]
  have h₁ := (abs_le.mp (rational_pair hb hN hσ hν hs hC hρ hu
    (by linarith) (by linarith) ht)).2
  have h₂ := (abs_le.mp (rational_pair hb hN hσ hν hs hC hρ hu
    (by linarith) (by linarith) ht')).1
  have heq : e*(N:ℝ)^(2-σ) = C*(N:ℝ)^(2-σ-ν) := by
    unfold e
    rw [mul_assoc,← Real.rpow_add hp,show -ν+(2-σ)=2-σ-ν by ring]
  rw [abs_le]
  constructor <;> linarith only [up,lo,h₁,h₂,heq]

end BeyondBox.ApproxPath
