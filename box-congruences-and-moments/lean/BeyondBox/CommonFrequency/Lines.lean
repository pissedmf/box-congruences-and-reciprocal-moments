module

public import BeyondBox.CommonFrequency.Orthogonality

/-!
# An injection for translated product collisions
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {T U j l : ℕ}

theorem quotient_unique {m u v : ℕ} (h : u ≡ v [MOD m]) (hq : u/m = v/m) : u = v := by
  have he := Nat.mod_add_div u m
  rw [show u % m = v % m from h,hq,Nat.mod_add_div] at he
  exact he.symm

/-- The coordinates `u,v` are offsets from the same arbitrary translation. -/
def lines (T U j l : ℕ) (z : ZMod T) : Finset (ℕ × ℕ) :=
  ((segmentN U) ×ˢ (segmentN U)).filter fun uv =>
    (j : ZMod T) * (z + uv.2) = (l : ZMod T) * (z + uv.1)

def heightAt (U j l : ℕ) (p : ℕ × ℕ) : ℕ := j * p.2 + l * (U-p.1)

theorem heightAt_cast (z : ZMod T) {p : ℕ × ℕ} (h : p ∈ lines T U j l z) :
    (heightAt U j l p : ZMod T) = (l : ZMod T) * (z + U) - j * z := by
  obtain ⟨hs,he⟩ := mem_filter.mp h
  have hU : p.1 ≤ U := (mem_Icc.mp (mem_product.mp hs).1).2
  rw [heightAt,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hU]
  linear_combination he

theorem lines_card (z : ZMod T) (hj : 0 < j) (hl : l ≤ j) :
    (lines T U j l z).card ≤ (U / (j / j.gcd l) + 1) * (2 * j * U / T + 1) := by
  let f (p : ℕ × ℕ) := (p.1 / (j / j.gcd l),heightAt U j l p / T)
  let B := range (U / (j / j.gcd l) + 1) ×ˢ range (2 * j * U / T + 1)
  have hm : Set.MapsTo f (lines T U j l z) B := by
    intro p hp
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hp).1
    have hu' := (mem_Icc.mp hu).2
    have hv' := (mem_Icc.mp hv).2
    have he : heightAt U j l p ≤ 2*j*U := calc
      _ ≤ j*U+j*U := Nat.add_le_add (Nat.mul_le_mul_left j hv')
        (Nat.mul_le_mul hl (Nat.sub_le _ _))
      _ = _ := by ring
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hu')),
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right he))⟩
  have hi : Set.InjOn f (lines T U j l z) := by
    intro p hp r hr e
    have ht : heightAt U j l p = heightAt U j l r :=
      quotient_unique ((ZMod.natCast_eq_natCast_iff _ _ _).mp
        ((heightAt_cast z hp).trans (heightAt_cast z hr).symm)) (congrArg Prod.snd e)
    have hpu := (mem_Icc.mp (mem_product.mp (mem_filter.mp hp).1).1).2
    have hru := (mem_Icc.mp (mem_product.mp (mem_filter.mp hr).1).1).2
    have hjm := congrArg (fun t : ℕ => (t : ZMod j)) ht
    simp only [heightAt,Nat.cast_add,Nat.cast_mul,Nat.cast_sub hpu,Nat.cast_sub hru,
      ZMod.natCast_self,zero_mul,zero_add,mul_sub] at hjm
    have he : l*p.1 ≡ l*r.1 [MOD j] := by
      rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul]
      exact sub_right_inj.mp hjm
    have hu : p.1 = r.1 := quotient_unique (he.cancel_left_div_gcd hj) (congrArg Prod.fst e)
    rw [heightAt,heightAt,hu] at ht
    exact Prod.ext hu (Nat.mul_left_cancel hj (Nat.add_right_cancel ht))
  have h := card_le_card_of_injOn f hm hi
  simpa only [B,card_product,card_range] using h

theorem line_cost [NeZero T] (z : ZMod T) (hj : 0 < j) (hl : l ≤ j) (hu : j ≤ U) :
    ((lines T U j l z).card : ℝ) ≤
      ((2 * U / (j : ℝ)) + 4 * U ^ 2 / (T : ℝ)) * (j.gcd l : ℝ) := by
  have ht : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have hd := Nat.gcd_dvd_left j l
  have hg := Nat.pos_of_dvd_of_pos hd hj
  have hg' : (0 : ℝ) < j.gcd l := by exact_mod_cast hg
  have hdiv : ((j / j.gcd l : ℕ) : ℝ) = j / (j.gcd l : ℝ) := Nat.cast_div hd hg'.ne'
  have he : ((U / (j / j.gcd l) : ℕ) : ℝ) ≤ U * (j.gcd l : ℝ) / j := by
    refine Nat.cast_div_le.trans_eq ?_
    rw [hdiv]
    field_simp
  have hf : (((2*j*U) / T : ℕ) : ℝ) ≤ 2 * (j : ℝ) * U / T := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using
      (Nat.cast_div_le (m := 2*j*U) (n := T) (α := ℝ))
  have h₁ : 1 ≤ U * (j.gcd l : ℝ) / j := by
    rw [le_div_iff₀ hj',one_mul]
    exact_mod_cast hu.trans (Nat.le_mul_of_pos_right _ hg)
  refine (Nat.cast_le.mpr (lines_card (U := U) z hj hl)).trans ?_
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one]
  refine (mul_le_mul (show _ ≤ 2 * (U * (j.gcd l : ℝ) / j) by linarith only [he,h₁])
    (add_le_add_left hf 1) (by positivity) (by positivity)).trans_eq ?_
  field_simp
  ring

end BeyondBox.CommonFrequency
