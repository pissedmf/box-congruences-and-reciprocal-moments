module

public import BeyondBox.CrossModuli.Base

/-!
# Removing one prescribed prime
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.CrossModuli

open scoped Topology

variable {L n p : ℕ} {T : ℝ} {r : ℕ → ℕ}

theorem divide_mem (hp : p.Prime) (hn : n ∈ dyad L T) (hd : p ∣ n) :
    n / p ∈ dyad L (T/p) := by
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have he : (n/p:ℕ) * (p:ℝ) = (n:ℝ) := by exact_mod_cast Nat.div_mul_cancel hd
  obtain ⟨h,h₁,h₂⟩ := mem_dyad.mp hn
  apply mem_dyad.mpr
  rw [← mul_div_assoc,div_le_iff₀ hp',lt_div_iff₀ hp',he]
  exact ⟨h.of_dvd (Nat.div_dvd_of_dvd hd),h₁,h₂⟩

theorem divide_value (hp : p.Prime) (hn : Squarefree n) (hd : p ∣ n) :
    value r n = (r p:ℝ) * value r (n/p) := by
  have he := Nat.mul_div_cancel' hd
  have hc := (Nat.squarefree_mul_iff.mp (he.symm ▸ hn : Squarefree (p*(n/p)))).1
  have hpn : p ∉ (n/p).primeFactors := fun h =>
    (hp.coprime_iff_not_dvd.mp hc) (Nat.mem_primeFactors.mp h).2.1
  have hh : n.primeFactors = insert p (n/p).primeFactors := by
    have hn' : 0 < n/p := Nat.pos_of_mul_pos_left (he.symm ▸ Nat.pos_of_ne_zero hn.ne_zero)
    have hs := Nat.primeFactors_mul hp.ne_zero hn'.ne'
    rw [he,hp.primeFactors,singleton_union] at hs
    exact hs
  rw [value,value,hh,prod_insert hpn,Nat.cast_mul]

def divisible (r : ℕ → ℕ) (L : ℕ) (T : ℝ) (p : ℕ) :=
  ∑ n ∈ dyad L T with p ∣ n, value r n

theorem divisible_le (hp : p.Prime) (hr : r p ≤ 4) :
    divisible r L T p ≤ 4 * total r L (T/p) := by
  rw [divisible,total,mul_sum]
  apply sum_le_sum_of_injOn (fun n => n/p)
  · intro n hn m hm he
    have hn' := (mem_filter.mp hn).2
    have hm' := (mem_filter.mp hm).2
    exact (Nat.div_mul_cancel hn').symm.trans
      ((congrArg (· * p) he).trans (Nat.div_mul_cancel hm'))
  · intro n hn
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hn
    exact divide_mem hp (mem_filter.mp hm).1 (mem_filter.mp hm).2
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    rw [divide_value hp (mem_dyad.mp hn).1.1 hd]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (value_nonneg ..)
  · exact fun n _ _ => mul_nonneg (by norm_num) (value_nonneg ..)

end BeyondBox.CrossModuli
