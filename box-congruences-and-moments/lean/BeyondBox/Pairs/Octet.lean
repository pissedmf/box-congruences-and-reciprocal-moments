module

public import BeyondBox.Pairs.Draws

/-!
# Grouping the eighth power by total frequency
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

abbrev Octet := Fin 8 → ℤ

namespace Octet

def words (s : Finset ℤ) : Finset Octet := Fintype.piFinset fun _ => s

def freq (u : Octet) := ∑ i, u i

def totals (s : Finset ℤ) := (words s).image freq

def layer (s : Finset ℤ) (r : ℤ) := (words s).filter fun u => freq u = r

def coeff (a : ℤ → ℂ) (u : Octet) := ∏ i, a (u i)

def poly (s : Finset ℤ) (a : ℤ → ℂ) (x : ℝ) := ∑ k ∈ s, a k * wave (k * x)

variable {s : Finset ℤ} {u : Octet} {r : ℤ} {H : ℝ}

theorem entry (h : u ∈ layer s r) : ∀ i, u i ∈ s :=
  Fintype.mem_piFinset.mp (mem_filter.mp h).1

theorem at_freq (h : u ∈ layer s r) : freq u = r := (mem_filter.mp h).2

theorem amount (hh : 1 ≤ H) (hs : ∀ k ∈ s, |(k:ℝ)| ≤ H) :
    ((totals s).card:ℝ) ≤ 20*H := by
  have h : ∀ x ∈ totals s, |(x:ℝ)| ≤ 2 * (4*H) := by
    intro x hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hx
    rw [freq,Int.cast_sum]
    have h' := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ)
      fun i _ => hs (v i) (Fintype.mem_piFinset.mp hv i))
    simpa [show (2:ℝ)*(4*H) = 8 * H by ring] using h'
  have he := interval (fun k : ℤ => (k:ℝ)) (show 1 ≤ 4*H by linarith)
    (fun x _ => ⟨x,rfl⟩) h
  rw [card_image_of_injective _ Int.cast_injective] at he
  linarith

theorem eighth (s : Finset ℤ) (a : ℤ → ℂ) (x : ℝ) :
    poly s a x ^ 8 = ∑ r ∈ totals s, (∑ v ∈ layer s r, coeff a v) * wave (r * x) := by
  have hh : ∀ u ∈ words s, freq u ∈ totals s := fun u h => mem_image_of_mem _ h
  have hp : poly s a x ^ 8 = ∑ v ∈ words s, coeff a v * wave (freq v * x) := by
    have he := prod_univ_sum (fun _ : Fin 8 => s)
      (fun _ (k : ℤ) => a k * wave (k * x))
    simpa only [prod_const,card_univ,Fintype.card_fin,words,coeff,freq,poly,
      Int.cast_sum,sum_mul,wave_sum,prod_mul_distrib] using he
  rw [hp,← sum_fiberwise_of_maps_to hh]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun _ h => by rw [(mem_filter.mp h).2]

theorem uniform (s : Finset ℤ) (a : ℤ → ℂ) (x : ℝ) :
    ‖poly s a x‖^16 ≤ (totals s).card * ∑ r ∈ totals s, ‖∑ v ∈ layer s r, coeff a v‖^2 := by
  let b (r : ℤ) := ∑ v ∈ layer s r, coeff a v
  have hc := sum_mul_sq_le_sq_mul_sq (totals s) (fun _ => (1:ℝ)) (fun r => ‖b r‖)
  rw [show 16 = 8 * 2 by rfl,pow_mul,← norm_pow,eighth]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,abs_wave,mul_one]
  simpa only [b,one_pow,one_mul,sum_const,nsmul_eq_mul,mul_one] using hc

end Octet

end BeyondBox.Pairs
