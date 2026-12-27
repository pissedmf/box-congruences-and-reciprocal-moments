module

public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Finset.Prod

/-!
# An obstruction for boxes with unrestricted shifts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProjectedBoxes

variable {q : ℕ}

private theorem shift_aux (hq : 0 < q) (S : Finset (ℕ × ℕ)) :
    ∃ M U V : ℕ, 0 < M ∧ q ∣ M ∧ q ∣ U ∧ q ∣ V ∧
      ∀ z ∈ S, ∃ p : ℕ, p.Prime ∧ ¬ p ∣ q ∧ p ∣ M ∧ p ∣ U + z.1 ∧ p ∣ V + z.2 := by
  induction S using Finset.induction_on with
  | empty => exact ⟨q, 0, 0, hq, dvd_refl _, dvd_zero _, dvd_zero _, by simp⟩
  | @insert z S _ ih =>
    obtain ⟨M,U,V,hM,hqM,hU,hV,H⟩ := ih
    obtain ⟨p,hp,pp⟩ := Nat.exists_infinite_primes (M + z.1 + z.2 + 1)
    have hcp := (pp.coprime_iff_not_dvd.mpr
      (show ¬ p ∣ M from fun h => by have := Nat.le_of_dvd hM h; omega)).symm
    obtain ⟨u,hu,hu'⟩ := Nat.chineseRemainder hcp U (p - z.1)
    obtain ⟨v,hv,hv'⟩ := Nat.chineseRemainder hcp V (p - z.2)
    refine ⟨M*p, u, v, Nat.mul_pos hM pp.pos, dvd_mul_of_dvd_left hqM _,
      Nat.modEq_zero_iff_dvd.mp ((hu.of_dvd hqM).trans (Nat.modEq_zero_iff_dvd.mpr hU)),
      Nat.modEq_zero_iff_dvd.mp ((hv.of_dvd hqM).trans (Nat.modEq_zero_iff_dvd.mpr hV)), ?_⟩
    intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · refine ⟨p,pp,fun h => pp.coprime_iff_not_dvd.mp hcp.symm (h.trans hqM), dvd_mul_left _ _, ?_, ?_⟩
      · have hr := hu'.add_right w.1
        rw [Nat.sub_add_cancel (show w.1 ≤ p by omega)] at hr
        exact Nat.modEq_zero_iff_dvd.mp (hr.trans Nat.modulus_modEq_zero)
      · have hr := hv'.add_right w.2
        rw [Nat.sub_add_cancel (show w.2 ≤ p by omega)] at hr
        exact Nat.modEq_zero_iff_dvd.mp (hr.trans Nat.modulus_modEq_zero)
    · obtain ⟨r,pr,hq',hr,hx,hy⟩ := H w hw
      exact ⟨r,pr,hq',dvd_mul_of_dvd_left hr _,
        Nat.modEq_zero_iff_dvd.mp (((hu.of_dvd hr).add_right _).trans
          (Nat.modEq_zero_iff_dvd.mpr hx)),
        Nat.modEq_zero_iff_dvd.mp (((hv.of_dvd hr).add_right _).trans
          (Nat.modEq_zero_iff_dvd.mpr hy))⟩

/-- The two shifts preserve every modular product. Every shifted pair has a
common prime divisor outside the modulus, even for a nonrectangular set. -/
theorem shift_obstruction (hq : 0 < q) (S : Finset (ℕ × ℕ)) :
    ∃ U V : ℕ, q ∣ U ∧ q ∣ V ∧ ∀ z ∈ S,
      Nat.ModEq q ((U + z.1) * (V + z.2)) (z.1 * z.2) ∧
      ¬ Nat.Coprime (U + z.1) (V + z.2) ∧
      ∃ p : ℕ, p.Prime ∧ ¬ p ∣ q ∧ p ∣ U + z.1 ∧ p ∣ V + z.2 := by
  obtain ⟨_,U,V,_,_,hU,hV,H⟩ := shift_aux hq S
  refine ⟨U,V,hU,hV,fun z hz => ?_⟩
  obtain ⟨p,pp,hp,_,hx,hy⟩ := H z hz
  refine ⟨?_,fun hc => ?_, p,pp,hp,hx,hy⟩
  · simpa using ((Nat.modEq_zero_iff_dvd.mpr hU).add_right z.1).mul
      ((Nat.modEq_zero_iff_dvd.mpr hV).add_right z.2)
  · exact pp.ne_one (Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hx hy))

end BeyondBox.ProjectedBoxes
