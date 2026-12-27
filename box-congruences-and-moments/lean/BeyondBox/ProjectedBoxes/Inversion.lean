module

public import BeyondBox.ProjectedBoxes.Base

/-!
# Möbius inversion on positive representatives
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProjectedBoxes

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

variable {q d : ℕ} {I J : Band}

theorem row_card (a : ZMod q) (hd : 0 < d) (I J : Band) :
    (row a I J d).card =
    ((hits a I J).filter fun z => d ∣ z.1 ∧ d ∣ z.2).card := by
  apply card_bij (fun z _ => (d * z.1, d * z.2))
  · intro z hz
    obtain ⟨⟨hx,hy⟩,he⟩ := mem_row.mp hz
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨(Band.mem_quot hd).mp hx, (Band.mem_quot hd).mp hy⟩,?_⟩,
      dvd_mul_right _ _,dvd_mul_right _ _⟩
    change ((d * z.1 : ℕ) : ZMod q) * ((d * z.2 : ℕ) : ZMod q) = a
    rw [Nat.cast_mul, Nat.cast_mul, ← he]
    ring
  · intro z _ w _ h
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hd (congrArg Prod.fst h))
      (Nat.eq_of_mul_eq_mul_left hd (congrArg Prod.snd h))
  · rintro ⟨x,y⟩ h
    obtain ⟨hz,hx,hy⟩ := mem_filter.mp h
    obtain ⟨hxy,he⟩ := mem_filter.mp hz
    obtain ⟨hI,hJ⟩ := mem_product.mp hxy
    change d ∣ x at hx
    change d ∣ y at hy
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    refine ⟨(u,v),mem_row.mpr ⟨⟨(Band.mem_quot hd).mpr hI,
      (Band.mem_quot hd).mpr hJ⟩,?_⟩,rfl⟩
    change ((d * u : ℕ) : ZMod q) * ((d * v : ℕ) : ZMod q) = a at he
    rw [Nat.cast_mul, Nat.cast_mul] at he
    change (d : ZMod q)^2 * u * v = a
    rw [← he]
    ring

theorem visible_indicator {x y : ℕ} (hx : 0 < x) (h : x ≤ q) :
    (if x.Coprime y then (1 : ℝ) else 0) =
      ∑ d ∈ Ioc 0 q, if d ∣ x ∧ d ∣ y then (μ d : ℝ) else 0 := by
  have he : (Ioc 0 q).filter (fun d => d ∣ x ∧ d ∣ y) = (Nat.gcd x y).divisors := by
    ext d
    rw [mem_filter, mem_Ioc, Nat.mem_divisors]
    have hn := (Nat.gcd_pos_of_pos_left y hx).ne'
    constructor
    · exact fun hd => ⟨Nat.dvd_gcd hd.2.1 hd.2.2, hn⟩
    · rintro ⟨hd,_⟩
      have hx' := hd.trans (Nat.gcd_dvd_left x y)
      exact ⟨⟨Nat.pos_of_dvd_of_pos hx' hx, (Nat.le_of_dvd hx hx').trans h⟩,
        hx', hd.trans (Nat.gcd_dvd_right x y)⟩
  rw [← sum_filter, he, ← Int.cast_sum, ← coe_mul_zeta_apply,
    moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  by_cases hc : x.Coprime y
  · rw [ite_eq_left hc, ite_eq_left hc.gcd_eq_one, Int.cast_one]
  · rw [ite_eq_right hc, ite_eq_right (mt Nat.coprime_iff_gcd_eq_one.mpr hc), Int.cast_zero]

theorem visible_eq (a : ZMod q) (hI : I.top ≤ q) (J : Band) :
    (visible a I J : ℝ) = ∑ d ∈ Ioc 0 q, (μ d : ℝ) * mass a I J d := by
  calc
    _ = ∑ z ∈ hits a I J, if z.1.Coprime z.2 then (1 : ℝ) else 0 := by
      rw [← sum_filter]
      simp [visible]
    _ = ∑ z ∈ hits a I J, ∑ d ∈ Ioc 0 q,
        if d ∣ z.1 ∧ d ∣ z.2 then (μ d : ℝ) else 0 := by
      refine sum_congr rfl fun z hz => ?_
      have h := Band.mem.mp (mem_product.mp (mem_filter.mp hz).1).1
      exact visible_indicator ((Nat.zero_le _).trans_lt h.1) (h.2.trans hI)
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mass, row_card a (mem_Ioc.mp hd).1,
        mul_comm]

end BeyondBox.ProjectedBoxes
