module

public import BeyondBox.TwistExtended.Other

/-!
# Exclusion of rational zero directions from ordinary rows
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistExtended

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open BeyondBox.TwistCensus.Branch BeyondBox.TwistEuler

variable {A B : ℤ} (hd : 4*A^3+27*B^2 ≠ 0) {x : Item hd} {v : Vec}

private theorem coord_lower {d : ℕ} {t : ℤ} (ht : t ≠ 0) (hd : (d:ℤ)^2 ∣ t) :
    (d:ℝ)^2 ≤ |(t:ℝ)| := by
  have hp := Nat.le_of_dvd (Int.natAbs_pos.mpr ht) (int_sq_dvd.mp hd)
  simpa using (Nat.cast_le (α := ℝ)).mpr hp

theorem other_bound (hr : x.2.2 ∈ (colors hd).lift x.1 x.2.1)
    (hn : v ≠ 0) (hv : Span (u hd x) x.2.2 v) {i : I A B} (hc : cross v (vec i) = 0) :
    (other hd x i:ℝ)^2 ≤ H v := by
  by_cases h : v.1 = 0
  · have h' : v.2 ≠ 0 := fun he => hn (Prod.ext h he)
    exact (coord_lower h' (other_dvd hd i hr hv hc Prod.snd (Or.inr rfl))).trans (le_max_right ..)
  · exact (coord_lower h (other_dvd hd i hr hv hc Prod.fst (Or.inl rfl))).trans (le_max_left ..)

theorem ordinary_nonzero (F : Dedekind (colors hd).r (colors hd).bad)
    (hr : x.2.2 ∈ (colors hd).lift x.1 x.2.1)
    (ho : ¬ ((colors hd).model hd F).Exceptional (J A B) x.1 (lam hd x))
    (hn : v ≠ 0) (hv : Span (u hd x) x.2.2 v) (hh : H v ≤ lam hd x) :
    Q A B v ≠ 0 := by
  intro h
  obtain ⟨i,hi⟩ := zero_direction h
  have hle := (other_bound hd hr hn hv hi).trans hh
  apply ho
  refine ⟨index A B i, mem_image_of_mem _ (mem_univ i), ?_⟩
  change (m x.1:ℝ)^2 ≤ lam hd x * ((m0 x.1:ℝ) * mi x.1 (index A B i))^2
  rw [split hd i x,Nat.cast_mul,Nat.cast_mul,mul_pow _ (other hd x i:ℝ),mul_comm]
  exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)

/-- The modulus, divisor and compatible root recover the row label. -/
theorem recover {y : Item hd} (hx : x.2.2 ∈ (colors hd).lift x.1 x.2.1)
    (hy : y.2.2 ∈ (colors hd).lift y.1 y.2.1)
    (he : (u hd x,x.2.1,x.2.2) = (u hd y,y.2.1,y.2.2)) : x = y := by
  rcases x with ⟨q,k,r⟩
  rcases y with ⟨q',k',r'⟩
  have hq := (colors hd).lift_mem ((colors hd).lift_spec hx) |>.mp hx
  have hq' := (colors hd).lift_mem ((colors hd).lift_spec hy) |>.mp hy
  have hp := ((colors hd).lift_spec hx).1
  change (m q*k,k,r) = (m q'*k',k',r') at he
  obtain ⟨hm,ht⟩ := Prod.mk.inj he
  obtain ⟨hk,hr⟩ := Prod.mk.inj ht
  subst k' r'
  have H : m q = m q' := Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left hp) hm
  dsimp only at hq hq'
  rw [H] at hq
  rw [hq.symm.trans hq']

end BeyondBox.TwistExtended
