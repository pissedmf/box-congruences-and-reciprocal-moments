module

public import BeyondBox.CommonFrequency.Rows

/-!
# Exact reduction of the translated row to reduced inverse products
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q g z i n R a : ℕ}

theorem offset_mem (hg : 0 < g) (z i n x : ℕ) :
    x ∈ Ioc (offset g z i) (offset g z (i+n)) ↔
      g*(z/g+x) ∈ Ioc (z+i) (z+i+n) := by
  rw [mem_Ioc,mem_Ioc,add_assoc,mul_comm g,← Nat.div_lt_iff_lt_mul hg,
    ← Nat.le_div_iff_mul_le hg,← offset_add,← offset_add]
  omega

theorem lift_mem (hg : 0 < g) (hd : g ∣ q) (z i n R : ℕ) (p : ℕ × ℕ) :
    p ∈ stratum q g z i n R ↔
      liftPair g z p ∈ fiber q g ((segmentN R) ×ˢ Ioc (z+i) (z+i+n)) := by
  have he : (g*(z/g+p.2)).gcd q = g ↔ (z/g+p.2).Coprime (q/g) := by
    conv => lhs; lhs; rhs; rw [← Nat.mul_div_cancel' hd]
    rw [Nat.gcd_mul_left,Nat.coprime_iff_gcd_eq_one]
    exact ⟨fun h => Nat.mul_left_cancel hg (h.trans (mul_one g).symm),
      fun h => by rw [h,mul_one]⟩
  simp only [stratum,sites,fiber,mem_filter,mem_product,liftPair,he,offset_mem hg]
  have h : p.1 ∈ segmentN (R/g) ↔ g*p.1 ∈ segmentN R := by
    rw [segmentN,segmentN,mem_Icc,mem_Icc,Nat.le_div_iff_mul_le hg,mul_comm p.1]
    simp only [Nat.one_le_iff_ne_zero,mul_ne_zero_iff,hg.ne',ne_eq,not_false_eq_true,true_and]
  rw [h,and_assoc]

variable [NeZero q]

def selected (q g z i n R a : ℕ) (v : ZMod q) : Finset (ℕ × ℕ) :=
  (stratum q g z i n R).filter fun p =>
    (v.val : ZMod (q/g)) = (a : ZMod (q/g))⁻¹ * point (q/g) (z/g) p

theorem selected_card (hg : g ∈ q.divisors) (hc : a.Coprime q) (z i n R : ℕ) (v : ZMod q) :
    (selected q g z i n R a v).card =
      (fiber q g (raw (Ioc (z+i) (z+i+n)) R a v)).card := by
  have hg' := Nat.pos_of_mem_divisors hg
  have hd := Nat.dvd_of_mem_divisors hg
  have he (p : ℕ × ℕ) : p ∈ selected q g z i n R a v ↔
      liftPair g z p ∈ fiber q g (raw (Ioc (z+i) (z+i+n)) R a v) := by
    have eq : (liftPair g z p ∈ fiber q g (raw (Ioc (z+i) (z+i+n)) R a v)) ↔
        liftPair g z p ∈ fiber q g ((segmentN R) ×ˢ Ioc (z+i) (z+i+n)) ∧
          (a : ZMod q) * ↑(g*(z/g+p.2)) * v = ↑(g*p.1) := by
      simp only [fiber,raw,mem_filter,liftPair]
      tauto
    rw [selected,mem_filter,eq,← lift_mem hg' hd]
    refine and_congr_right fun hp => ?_
    have hu := (mem_filter.mp (mem_product.mp hp).2).2
    exact (scaled_congruence hg' (Nat.mul_div_cancel' hd).symm hc hu _ _).symm
  refine card_bij (fun p _ => liftPair g z p) (fun p hp => (he p).mp hp) ?_ ?_
  · intro p _ r _ e
    exact Prod.ext (Nat.mul_left_cancel hg' (congrArg Prod.fst e))
      (Nat.add_left_cancel (Nat.mul_left_cancel hg' (congrArg Prod.snd e)))
  · intro r hr
    obtain ⟨hraw,heq⟩ := mem_filter.mp hr
    obtain ⟨hs,hv⟩ := mem_filter.mp hraw
    have hd₂ : g ∣ r.2 := by rw [← heq]; exact Nat.gcd_dvd_left _ _
    have hd₁ : g ∣ r.1 := by
      have h : a*r.2*v.val ≡ r.1 [MOD q] := by
        rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul,ZMod.natCast_zmod_val]
        exact hv
      exact ((h.of_dvd hd).dvd_iff dvd_rfl).mp
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd₂ _) _)
    have hzr : z/g ≤ r.2/g := Nat.div_le_div_right
      (le_trans (Nat.le_add_right _ _) (mem_Ioc.mp (mem_product.mp hs).2).1.le)
    let p := (r.1/g,r.2/g-z/g)
    have eq : liftPair g z p = r := by
      simp only [liftPair,p,Nat.add_sub_of_le hzr,Nat.mul_div_cancel' hd₁,Nat.mul_div_cancel' hd₂]
    exact ⟨p,(he p).mpr (eq.symm ▸ hr),eq⟩

theorem row_split (hc : a.Coprime q) (z i n R : ℕ) (v : ZMod q) :
    row (Ioc (z+i) (z+i+n)) R a v =
      ∑ g ∈ q.divisors, ((selected q g z i n R a v).card : ℝ) / R := by
  rw [row,← sum_div]
  congr 1
  have h : (raw (Ioc (z+i) (z+i+n)) R a v).card =
      ∑ g ∈ q.divisors, (selected q g z i n R a v).card := by
    rw [sum_congr rfl fun g hg => selected_card hg hc z i n R v]
    exact card_eq_sum_card_fiberwise (f := fun p : ℕ × ℕ => p.2.gcd q)
      (fun p _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,NeZero.ne _⟩)
  exact_mod_cast h

end BeyondBox.CommonFrequency
