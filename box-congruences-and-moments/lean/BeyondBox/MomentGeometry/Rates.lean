module

public import BoxMoments.Expansion.Local

/-!
# The precise extra orders and a uniform valuation margin
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.MomentGeometry.Contact

/-- The valuation is divided by θ so that the maximal displacement
coefficient has pole order one. The first substitution has slope r/m. -/
structure Rates (θ r v : ℝ) : Prop where
  pos : 0 < θ
  step : 2 / 3 ≤ r
  gain : 1 < r * θ
  base : 0 ≤ v
  gap : r * v < 1

def surcharge (θ : ℝ) (d : ℕ) := max 0 (d * θ - 1)

def price {J : Type*} [Fintype J] (θ : ℝ) (d : J → ℕ) := ∑ j, surcharge θ (d j)

def extras (θ : ℝ) (d m : ℕ) : ℕ := ⌈surcharge θ d * m⌉₊

variable {θ r v : ℝ} {m : ℕ}

theorem Rates.rpos (H : Rates θ r v) : 0 < r := (by norm_num : (0:ℝ) < 2 / 3).trans_le H.step

theorem Rates.saved (H : Rates θ r v) : 0 < r - 1 / θ :=
  sub_pos.mpr ((div_lt_iff₀ H.pos).mpr H.gain)

theorem Rates.order (H : Rates θ r v) (hm : 0 < m) (d : ℕ) :
    r - 1 / θ ≤ -(d : ℝ) + (m + (extras θ d m : ℝ)) * (r / m) := by
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hx : r * (1 + surcharge θ d) ≤ (m + (extras θ d m : ℝ)) * (r / m) := by
    rw [← mul_div_assoc,le_div_iff₀ hp]
    have hh : surcharge θ d * m ≤ (extras θ d m : ℝ) := Nat.le_ceil _
    calc
      _ = (m + surcharge θ d * m) * r := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) H.rpos.le
  have hθ := H.pos
  unfold surcharge at hx
  rcases le_total (d * θ - 1) 0 with hd|hd
  · rw [max_eq_left hd,add_zero,mul_one] at hx
    have hh : (d : ℝ) ≤ 1 / θ := (le_div_iff₀ hθ).mpr (by linarith)
    linarith
  rw [max_eq_right hd,show (1 : ℝ) + (d * θ - 1) = d * θ by ring] at hx
  have hh := mul_le_mul_of_nonneg_right (show 1 ≤ d * θ by linarith) H.saved.le
  rw [one_mul,mul_sub,show d * θ * (1 / θ) = (d : ℝ) by field_simp] at hh
  linarith

theorem extras_cost {J : Type*} [Fintype J] (d : J → ℕ) (m : ℕ) (θ : ℝ) :
    (∑ j, (extras θ (d j) m : ℝ)) ≤ price θ d * m + Fintype.card J := by
  have hx := sum_le_sum (s := univ) fun j _ =>
    (Nat.ceil_lt_add_one (mul_nonneg (le_max_left (0:ℝ) (d j * θ - 1)) (Nat.cast_nonneg m))).le
  simpa only [extras,surcharge,price,sum_add_distrib,← sum_mul,sum_const,card_univ,
    nsmul_eq_mul,mul_one] using hx

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {K N : ℕ}

/-- Precision of the original integral path test at the new slope. -/
structure Buffer (Λ : Finset (ι → ℕ)) (K N : ℕ) (θ r v : ℝ) where
  C : ℕ
  estimate : Witness.Estimate Λ K C
  length : 0 < K
  large : 2 ≤ N
  choice : (C + Cluster.degree Λ + 1 : ℝ) * r / N <
    min (r - 1 / θ) ((1 - r * v) / K)

theorem buffer (Λ : Finset (ι → ℕ)) (hk : 0 < K) (H : Rates θ r v) :
    ∃ N, Nonempty (Buffer Λ K N θ r v) := by
  obtain ⟨C,hc⟩ := Witness.estimate Λ K
  let u := min (r - 1 / θ) ((1 - r * v) / K)
  have hu : 0 < u := lt_min H.saved (div_pos (sub_pos.mpr H.gap) (Nat.cast_pos.mpr hk))
  obtain ⟨N,hN⟩ := exists_nat_gt (max 2 ((C + Cluster.degree Λ + 1 : ℝ) * r / u))
  obtain ⟨hN',hl⟩ := max_lt_iff.mp hN
  refine ⟨N,⟨C,hc,hk,by exact_mod_cast hN'.le,?_⟩⟩
  rw [div_lt_iff₀ (show (0:ℝ) < N by linarith),mul_comm (min _ _)]
  exact (div_lt_iff₀ hu).mp hl

theorem Buffer.gap (P : Buffer Λ K N θ r v) (H : Rates θ r v)
    {a : ℕ} (hm : N * a < m) {g : ℝ} (hg : 1 - r * v ≤ g) :
    P.C * (r / m * a) <
      min (r - 1 / θ) (g/K - ((Cluster.degree Λ : ℝ)+1)*(r / m * a)) := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (by have := P.large; omega)
  have hp : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hr := H.rpos
  have hs : r / m * a < r / N := by
    rw [div_mul_eq_mul_div,div_lt_div_iff₀ hp hn,mul_assoc,mul_comm (a:ℝ)]
    apply mul_lt_mul_of_pos_left _ hr
    exact_mod_cast hm
  have hl := mul_lt_mul_of_pos_left hs (by positivity :
    (0:ℝ) < P.C + Cluster.degree Λ + 1)
  rw [← mul_div_assoc] at hl
  obtain ⟨ha,hb⟩ := lt_min_iff.mp (hl.trans P.choice)
  have ht := hb.trans_le (div_le_div_of_nonneg_right hg (Nat.cast_pos.mpr P.length).le)
  have hu : 0 ≤ ((Cluster.degree Λ:ℝ)+1)*(r / m * a) := by positivity
  apply lt_min <;> linarith

end BeyondBox.MomentGeometry.Contact
