module

public import BeyondBox.CommonFrequency.Strata
public import BeyondBox.CommonFrequency.Period

/-!
# The constant term and its uniform rounding error
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q g H z i n L R : ℕ}

def countRows (q g z i n : ℕ) : ℕ :=
  ((Ioc (offset g z i) (offset g z (i+n))).filter
    fun x => (z/g+x).Coprime (q/g)).card

theorem stratum_size (q g z i n R : ℕ) :
    (stratum q g z i n R).card = R/g * countRows q g z i n := by
  rw [stratum,sites,card_product,segment_card]
  rfl

theorem countRows_eq (hg : g ∈ q.divisors) (z i n : ℕ) :
    countRows q g z i n = ((Ioc (z+i) (z+i+n)).filter fun u => u.gcd q = g).card := by
  have hp := Nat.pos_of_mem_divisors hg
  have hd := Nat.dvd_of_mem_divisors hg
  let f (x : ℕ) := g*(z/g+x)
  have he (x : ℕ) : x ∈ ((Ioc (offset g z i) (offset g z (i+n))).filter
      fun x => (z/g+x).Coprime (q/g)) ↔
      f x ∈ ((Ioc (z+i) (z+i+n)).filter fun u => u.gcd q = g) := by
    have he : (g*(z/g+x)).gcd q = g ↔ (z/g+x).Coprime (q/g) := by
      conv => lhs; lhs; rhs; rw [← Nat.mul_div_cancel' hd]
      rw [Nat.gcd_mul_left,Nat.coprime_iff_gcd_eq_one]
      exact ⟨fun h => Nat.mul_left_cancel hp (h.trans (mul_one g).symm),
        fun h => by rw [h,mul_one]⟩
    rw [mem_filter,mem_filter,offset_mem hp]
    exact and_congr_right fun _ => he.symm
  refine card_bij (fun x _ => f x) (fun x hx => (he x).mp hx)
    (fun _ _ _ _ h => Nat.add_left_cancel (Nat.mul_left_cancel hp h)) ?_
  intro u hu
  have hm := mem_filter.mp hu
  have hl : z/g ≤ u/g := Nat.div_le_div_right
    (le_trans (Nat.le_add_right _ _) (mem_Ioc.mp hm.1).1.le)
  have hd' : g ∣ u := by rw [← hm.2]; exact Nat.gcd_dvd_left _ _
  have h : f (u/g-z/g) = u := by simp only [f,Nat.add_sub_of_le hl,Nat.mul_div_cancel' hd']
  exact ⟨_,(he _).mpr (h.symm ▸ hu),h⟩

theorem countRows_total [NeZero q] (z i n : ℕ) :
    ∑ g ∈ q.divisors, countRows q g z i n = n := by
  rw [sum_congr rfl fun g hg => countRows_eq hg z i n]
  have h : (Ioc (z+i) (z+i+n)).card =
      ∑ g ∈ q.divisors, ((Ioc (z+i) (z+i+n)).filter fun u => u.gcd q = g).card :=
    card_eq_sum_card_fiberwise (f := fun u : ℕ => u.gcd q)
      (fun _ _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,NeZero.ne _⟩)
  simpa only [Nat.card_Ioc,Nat.add_sub_cancel_left] using h.symm

theorem countRows_le (hg : 0 < g) (z : ℕ) (hi : i+n ≤ H) :
    g * countRows q g z i n ≤ H + g := by
  have hb : countRows q g z i n ≤ offset g z H := by
    refine le_trans (card_filter_le _ _) ?_
    rw [Nat.card_Ioc]
    exact (Nat.sub_le _ _).trans (offset_mono _ _ hi)
  exact (Nat.mul_le_mul_left _ hb).trans (offset_bounds hg _ _).1

theorem bias_le [NeZero q] (hg : g ∈ q.divisors) (z : ℕ) (hi : i+n ≤ H)
    (hL : L ≤ H) (hR : R ≤ H) :
    |mass (stratum q g z i n R) (q/g) L - (countRows q g z i n : ℝ) * R * L / q| ≤
      2 * (H : ℝ)^2 / q := by
  have hp := Nat.pos_of_mem_divisors hg
  have hd := Nat.dvd_of_mem_divisors hg
  have hq : (0 : ℝ) < q := by exact_mod_cast NeZero.pos q
  have hgp : (0 : ℝ) < g := by exact_mod_cast hp
  let c := countRows q g z i n
  have hc : g*c ≤ H+g := countRows_le hp z hi
  have ht : R%g * c ≤ 2*H := by
    rcases le_or_gt g H with h|h
    · exact (Nat.mul_le_mul_right _ (Nat.mod_lt _ hp).le).trans (hc.trans (by omega))
    · have h' : c ≤ 1 := by
        by_contra! he
        have := Nat.mul_le_mul_left g (show 2 ≤ c from he)
        omega
      exact (Nat.mul_le_mul (Nat.mod_le _ _) h').trans (by omega)
  have hr : (R : ℝ) = ↑(R%g) + g * ((R/g : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div R g).symm
  have hf : (R%g : ℕ) * (c : ℝ) * L ≤ 2*(H : ℝ)^2 := by
    exact_mod_cast (Nat.mul_le_mul ht hL).trans_eq (show 2*H*H = 2*H^2 by ring)
  rw [mass,stratum_size,Nat.cast_mul,Nat.cast_div hd hgp.ne']
  have he : ((R/g : ℕ) : ℝ) * c * L / ((q : ℝ) / g) - c * (R : ℝ) * L / q =
      -(↑(R%g) * (c : ℝ) * L / q) := by
    rw [hr]
    field_simp
    ring
  rw [he,abs_neg,abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right hf hq.le

end BeyondBox.CommonFrequency
