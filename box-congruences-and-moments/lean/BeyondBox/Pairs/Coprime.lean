module

public import BeyondBox.Pairs.B03
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Recombining coprime factors without dropping any divisors
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open BeyondBox.Pairs.Fourier

namespace Divisor

open ArithmeticFunction

variable {m r : ℕ}

theorem tau (n : ℕ) : n.divisors.card ≤ 2^cardFactors n := by
  have hh : n.divisors ⊆ n.primeFactorsList.sublists.toFinset.image List.prod := by
    intro d hd
    have h := Nat.mem_divisors.mp hd
    exact mem_image.mpr ⟨d.primeFactorsList,
      List.mem_toFinset.mpr (List.mem_sublists.mpr (Nat.primeFactorsList_sublist_of_dvd h.1 h.2)),
      Nat.prod_primeFactorsList (Nat.pos_of_mem_divisors hd).ne'⟩
  refine (card_le_card hh).trans (card_image_le.trans ?_)
  rw [cardFactors_apply,← List.length_sublists]
  exact List.toFinset_card_le _

theorem only (h : m.Coprime r) {a b c d : ℕ} (ha : a ∣ m) (hd : d ∣ r)
    (he : a*b = c*d) : a ∣ c :=
  ((h.coprime_dvd_left ha).coprime_dvd_right hd).dvd_of_dvd_mul_right
    (he ▸ dvd_mul_right _ _)

theorem factor_unique (h : m.Coprime r) :
    Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) (↑(m.divisors ×ˢ r.divisors)) := by
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  obtain ⟨ha,hb⟩ := mem_product.mp hab
  obtain ⟨hc,hd⟩ := mem_product.mp hcd
  obtain rfl : a = c := Nat.dvd_antisymm
    (only h (Nat.mem_divisors.mp ha).1 (Nat.mem_divisors.mp hd).1 he)
    (only h (Nat.mem_divisors.mp hc).1 (Nat.mem_divisors.mp hb).1 he.symm)
  exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors ha) he)

theorem factor_all (h : m.Coprime r) :
    (m.divisors ×ˢ r.divisors).image (fun x => x.1*x.2) = (m*r).divisors := by
  apply eq_of_subset_of_card_le
  · intro d hd
    obtain ⟨⟨x,y⟩,he,rfl⟩ := mem_image.mp hd
    obtain ⟨hx,hy⟩ := mem_product.mp he
    obtain ⟨hx,hm⟩ := Nat.mem_divisors.mp hx
    obtain ⟨hy,hr⟩ := Nat.mem_divisors.mp hy
    exact Nat.mem_divisors.mpr ⟨mul_dvd_mul hx hy,mul_ne_zero hm hr⟩
  rw [card_image_of_injOn (factor_unique h),card_product,h.card_divisors_mul]

theorem recombine (h : m.Coprime r) (H : ℝ → ℂ) (x : ℝ) :
    value H (m*r) x = ∑ e ∈ r.divisors, value H m (x + log e) := by
  rw [value,← factor_all h,sum_image (factor_unique h),sum_product,sum_comm]
  refine sum_congr rfl fun e he => sum_congr rfl fun d hd => ?_
  change H (x + log ((↑(d*e:ℕ)):ℝ)) = H (x + log e + log d)
  rw [Nat.cast_mul,log_mul (by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne')
    (by exact_mod_cast (Nat.pos_of_mem_divisors he).ne')]
  congr 1
  ring

end Divisor

end BeyondBox.Pairs
