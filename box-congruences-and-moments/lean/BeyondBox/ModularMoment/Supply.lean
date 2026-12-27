module

public import BeyondBox.ModularMoment.Spread
public import BeyondBox.ModularMoment.Bound

/-!
# A uniform family of square estimates under removal of small divisors
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.ModularMoment.Pair

open Hyperbola
open scoped Topology

/-- All scales required by the finite composite argument. -/
structure Supply (R N : ℝ) (q H : ℕ) : Prop where
  large : 1 ≤ R
  site : 1 ≤ N
  pos : 0 < q
  lower : R^8*N ≤ q
  upper : (q:ℝ) ≤ N^2
  side : 0 < H
  short : (H:ℝ) ≤ (1/R^20)*N
  tau : ∀ n : ℕ, 0 < n → (n:ℝ) ≤ R^2*N^2 → (n.divisors.card:ℝ) ≤ R
  square : ∀ d : ℕ, d ∣ q → (d:ℝ) ≤ R^8 →
    ∀ c : ℤ, IsCoprime c ((q/d:ℕ):ℤ) → ∀ u v,
      |discrepancy c (q/d) H u v| ≤ (1/R^20)*scale (q/d) H

variable {R N X Y : ℝ} {q H d : ℕ} {a c : ℤ}

namespace Supply

variable (s : Supply R N q H)

include s

theorem n_le : N ≤ (q:ℝ) :=
  (le_mul_of_one_le_left (zero_le_one.trans s.site) (one_le_pow₀ s.large)).trans s.lower

theorem divisors {b : ℕ} (hb : b ∣ q) : (b.divisors.card:ℝ) ≤ R := by
  have h : (b:ℝ) ≤ q := Nat.cast_le.mpr (Nat.le_of_dvd s.pos hb)
  exact s.tau _ (Nat.pos_of_dvd_of_pos hb s.pos)
    ((h.trans s.upper).trans (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ s.large)))

theorem level : 1/R^20 ≤ 1 :=
  div_le_self (by norm_num) (one_le_pow₀ s.large)

theorem reduce (hd : d ∣ q) (hs : (d:ℝ) ≤ R^8)
    (a : ℤ) (hc : IsCoprime c ((q/d:ℕ):ℤ)) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ ≤ 1/((q/d:ℕ):ℝ) ∧
      ∀ u v, Relative a c (q/d) ρ (1/R^20) u v H H := by
  by_cases ha : IsCoprime a ((q/d:ℕ):ℤ)
  · obtain ⟨b,hb,hh⟩ := unit_change ha hc
    refine ⟨density (q/d),density_nn _,density_le (quotient_pos s.pos hd),?_⟩
    intro u v
    have h := s.square _ hd hs b hb u v
    unfold Relative rect points
    rw [hh]
    simpa only [discrepancy,rect,points,scale,sq,← mul_div_assoc,mul_assoc] using h
  refine ⟨0,le_rfl,by positivity,?_⟩
  intro u v
  have he : points a c (q/d) u v H H = ∅ := by
    apply filter_eq_empty_iff.mpr
    rintro ⟨i,j⟩ _ ⟨k,hk⟩
    obtain ⟨r,t,hh⟩ := hc
    refine ha ⟨r*i*j,t-r*k,?_⟩
    change a*i*j-c = ((q/d:ℕ):ℤ)*k at hk
    linear_combination r*hk + hh
  simp only [Relative,rect,he,card_empty,Nat.cast_zero,mul_zero,sub_zero,abs_zero]
  positivity

end Supply

end BeyondBox.ModularMoment.Pair
