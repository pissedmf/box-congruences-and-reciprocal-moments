module

public import BeyondBox.WeightedDiagonal.Binary

/-!
# Encoding square factors and common factors as forbidden cells
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open Filter Icosahedron SquareAlgebra
namespace Rational

variable {M a : ℕ} {H ε : ℝ}

def ord (i : Place M) (x : Point 1) := (value x).factorization i.val

theorem positive_of_meets {i : Place M} {x : Point 1} (h : 0 < ord i x) :
    0 < value x := by
  by_contra! hn
  simp [ord,Nat.eq_zero_of_le_zero hn] at h

theorem divides_of_meets {i : Place M} {x : Point 1} (h : 0 < ord i x) :
    (i.val : ℤ) ∣ R (x 0) (x 1) (x 2) := by
  have hp := positive_of_meets h
  exact divides_branch hp ((i.property.1.dvd_iff_one_le_factorization hp.ne').mpr h)

theorem square_dvd {i : Place M} {x : Point 1} (h : 1 < ord i x) :
    i.val^2 ∣ value x := by
  have hp := positive_of_meets (Nat.zero_lt_of_lt h)
  exact (i.property.1.pow_dvd_iff_le_factorization hp.ne').mpr h

theorem forbidden_of_bad (i : Place M) (x : Point 1)
    (h : Forbidden base (support M) ord i x) : residue i x ∈ forbidden i.val := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change R (x 0 : ZMod (i.val^2)) (x 1) (x 2) = 0 ∨
    (((x 0 : ZMod (i.val^2)),(x 1 : ZMod (i.val^2))) ∈ rare i.val ∧
      reduce i.val (R (x 0 : ZMod (i.val^2)) (x 1) (x 2)) = 0)
  rcases h with hs | ⟨hb,hr⟩
  · left
    rw [← cast_R,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact divides_branch (positive_of_meets (Nat.zero_lt_of_lt hs)) (square_dvd hs)
  · right
    constructor
    · refine mem_filter.mpr ⟨mem_univ _,?_⟩
      have hb' := Nat.dvd_of_mem_primeFactors (mem_subtype.mp hb)
      have hb'' : (i.val : ℤ) ∣ binary (base x) := Int.natAbs_dvd_natAbs.mp
        (by simpa only [Int.natAbs_natCast] using hb')
      change reduce i.val ((x 0 : ZMod (i.val^2)) * J (x 0 : ZMod (i.val^2)) (x 1)) = 0
      rw [← cast_J,← Int.cast_mul,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hb''
    · rw [← cast_R,map_intCast,ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact divides_of_meets hr

theorem detected (L : Level a) (hε : 0 < ε) (hε' : ε ≤ 1) (hreg : Region ε)
    {x : Point 1} (hx : x ∈ box L ε H) {p : ℕ} (hp : p.Prime) (hd : p ∣ value x) :
    5 < p ∧ ∃ i : Place L.m, i.val = p ∧ ord i x = (value x).factorization p ∧
      ((p : ℤ) ∣ x 0 * J (x 0) (x 1) → i ∈ support L.m (base x)) := by
  have hH : 0 < H := zero_lt_one.trans (box_mem L hx).1
  have hn : 0 < value x := Nat.cast_pos.mp
    (lt_of_le_of_lt (by positivity) (near_value hreg hH (box_near L hε hx)).2.2.1)
  let i : Place L.m := ⟨p,hp,outside_level L hx hp (divides_branch hn hd)⟩
  refine ⟨above_five L.divisible i,i,rfl,rfl,fun h => mem_subtype.mpr ?_⟩
  have hb : 0 < binary (base x) := (binary_bound L hε' hx).1
  refine Nat.mem_primeFactors.mpr ⟨hp,?_,Int.natAbs_ne_zero.mpr hb.ne'⟩
  change p ∣ (x 0 * J (x 0) (x 1)).natAbs
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr h

theorem packing (L : Level a) (hε : 0 < ε) (hε' : ε ≤ 1) (hH : 1 < H)
    (b : ℤ × ℤ) (i : Place L.m) :
    (((box L ε H).filter fun x => base x = b ∧ Meets ord i x).card : ℝ) ≤
      8 * (1 + H^3 / i.val) := by
  have hp : 0 < (i.val : ℝ) := by exact_mod_cast i.property.1.pos
  have hh : 0 < H := zero_lt_one.trans hH
  let T := (box L ε H).filter fun x => base x = b ∧ Meets ord i x
  let V : Finset (ZMod i.val) := univ.filter fun z => R (b.1 : ZMod i.val) b.2 z = 0
  let f := fun x : Point 1 => (x 2 : ZMod i.val)
  have hV : V.card ≤ 3 := roots_card_field _ _
    (three_ne_zero (above_five L.divisible i).le) _ (fun _ hz => (mem_filter.mp hz).2)
  have hmap : ∀ x ∈ T, f x ∈ V := by
    intro x hx
    obtain ⟨_,hb,hx'⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [← hb]
    change R (x 0 : ZMod i.val) (x 1) (x 2) = 0
    rw [← cast_R,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact divides_of_meets hx'
  have hcell (z : ZMod i.val) :
      ((T.filter fun x => f x = z).card : ℝ) ≤ 1 + H^3/i.val := by
    let E := T.filter fun x => f x = z
    have hib : E.card ≤ ((vStrip L ε H).filter fun t : ℤ => (t : ZMod i.val) = z).card := by
      refine card_le_card_of_injOn (fun x => x 2) ?_ ?_
      · intro x hx
        obtain ⟨h,h'⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨(box_mem L (mem_filter.mp h).1).2.2.2.2,h'⟩
      · intro x hx y hy hxy
        have he := ((mem_filter.mp (mem_filter.mp hx).1).2.1).trans
          (mem_filter.mp (mem_filter.mp hy).1).2.1.symm
        funext j
        fin_cases j
        · exact congrArg Prod.fst he
        · exact congrArg Prod.snd he
        · exact hxy
    refine (Nat.cast_le.mpr hib).trans ((strip_upper i.property.1.pos
      (show 0 ≤ ε/2*H^3 by positivity) z).trans ?_)
    rw [add_comm]
    have hle : ε/2*H^3 ≤ H^3 := mul_le_of_le_one_left (by positivity) (by linarith)
    gcongr
  change (T.card : ℝ) ≤ _
  rw [card_eq_sum_card_fiberwise (f := f) (t := V) hmap,Nat.cast_sum]
  refine (sum_le_sum (s := V) fun z _ => hcell z).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show V.card ≤ 8 by omega))
    (by positivity)

end Rational

end BeyondBox.WeightedDiagonal
