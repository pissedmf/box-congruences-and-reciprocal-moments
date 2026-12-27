module

public import BeyondBox.CommonFrequency.Series

/-!
# Finite tests on signed blocks and exceptional multiplier counts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

def ceilingBlock (q g z H K a : ℕ) : ℝ :=
  if h : q/g = 0 then 0 else
    have : NeZero (q/g) := ⟨h⟩
    signedRoof q (q/g) (z/g) (offset g z H) (K/g) H (a : ZMod (q/g))⁻¹

theorem ceilingBlock_nn (q g z H K a : ℕ) : 0 ≤ ceilingBlock q g z H K a := by
  unfold ceilingBlock
  split
  · exact le_rfl
  · rename_i h
    have : NeZero (q/g) := ⟨h⟩
    exact signedRoof_nn _ _ _ _ _ _

variable {q H r K g : ℕ} {D : ℝ} [NeZero q]

theorem ceilingBlock_sum (hd : Loss q D) (hK : K ≤ H) (hH : H ≤ q) (hk : H*K ≤ q)
    {A : Finset ℕ} (ha : Reduced q A) (hg : g ∈ q.divisors) (z : ℕ) :
    ∑ a ∈ A, ceilingBlock q g z H K a ≤ 80 * D^10 * H^2 * K := by
  have hg' := Nat.pos_of_mem_divisors hg
  have hq := Nat.dvd_of_mem_divisors hg
  have hQ : q/g ∣ q := Nat.div_dvd_of_dvd hq
  have hpQ := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hq) hg'
  have : NeZero (q/g) := ⟨hpQ.ne'⟩
  have he : q/(q/g) = g := Nat.div_div_self hq (NeZero.ne q)
  have hp := shifted_product hg' hK z
  have hp' : offset g z H * (K/g) ≤ 2*(q/g) := by
    apply Nat.le_of_mul_le_mul_left _ hg'
    rw [mul_left_comm g 2,Nat.mul_div_cancel' hq]
    exact hp.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hk)
  have hu : K/g ≤ offset g z H :=
    (Nat.div_le_div_right hK).trans (offset_bounds hg' z H).2
  have hm := (Nat.div_le_self K g).trans (hK.trans hH)
  simp only [ceilingBlock,dite_eq_right hpQ.ne']
  refine (inverse_lift hQ ha _ (signedRoof_nn _ _ _ _ _)).trans ?_
  rw [he]
  refine (mul_le_mul_of_nonneg_left
    (signedRoof_total hd (Nat.div_le_self _ _) hm hu hp' H (z/g)) (Nat.cast_nonneg _)).trans ?_
  have hp'' : (g : ℝ) * (offset g z H * ((K/g : ℕ) : ℝ)) ≤ 2*H*K := by exact_mod_cast hp
  convert mul_le_mul_of_nonneg_left hp'' (show (0 : ℝ) ≤ 40*D^10*H by positivity) using 1 <;> ring

theorem block_covered (hr : 0 < r) (hK : K ≤ H) (hH : H ≤ q) (hg : g ∈ q.divisors)
    {x : Choice} (hx : x.valid H r K) {F : Finset ℕ} (hF : F ⊆ Ico 1 (q/g))
    (hD : 0 ≤ D) (G : ℝ) (z a : ℕ) :
    blockNorm q g z a x F D G ≤ ceilingBlock q g z H K a / (r:ℝ)^2 := by
  have hp := Nat.pos_of_mem_divisors hg
  have hq := Nat.dvd_of_mem_divisors hg
  have hQ := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hq) hp
  have : NeZero (q/g) := ⟨hQ.ne'⟩
  obtain ⟨hi,hL,hl,hR⟩ := hx
  simp only [blockNorm,ceilingBlock,dite_eq_right hQ.ne']
  refine (signedBlock_bound (R := x.R)
    (offset_mono g z (Nat.le_add_right x.i x.n)) (offset_mono g z hi)
    (Nat.div_le_div_right hR) ((offset_small hp z H).trans hH)
    ((Nat.div_le_self K g).trans (hK.trans hH)) hL _ _ hF hD).trans ?_
  exact div_le_div_of_nonneg_left (signedRoof_nn _ _ _ _ _ _)
    (by positivity) (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hl) _)

/-- One majorant controls all cutoff choices, even if the frequency set and
the divisor vary independently at each multiplier. -/
theorem signed_uniform (hd : Loss q D) (hr : 0 < r) (hK : K ≤ H) (hH : H ≤ q) (hk : H*K ≤ q)
    (hscale : (H : ℝ)^2 * K ≤ D*q*r^2) (z : ℕ)
    {A : Finset ℕ} (ha : Reduced q A) (V : ℕ → ℝ)
    (hv : ∀ a ∈ A, ∃ g ∈ q.divisors, ∃ x : Choice, x.valid H r K ∧
      ∃ F ⊆ Ico 1 (q/g), ∃ d G : ℝ, 0 ≤ d ∧ V a ≤ blockNorm q g z a x F d G) :
    ∑ a ∈ A, V a ≤ 80 * D^12 * q := by
  have h₁ (a : ℕ) (ha : a ∈ A) : V a ≤
      (∑ g ∈ q.divisors, ceilingBlock q g z H K a) / (r:ℝ)^2 := by
    obtain ⟨g,hg,x,hx,F,hF,d,G,hd,h⟩ := hv a ha
    exact (h.trans (block_covered hr hK hH hg hx hF hd G z a)).trans
      (div_le_div_of_nonneg_right (single_le_sum (fun d _ => ceilingBlock_nn q d z H K a) hg)
        (sq_nonneg _))
  refine (sum_le_sum h₁).trans ?_
  rw [← sum_div,sum_comm,div_le_iff₀ (by positivity : (0:ℝ) < r^2)]
  refine (sum_le_sum fun g hg => ceilingBlock_sum hd hK hH hk ha hg z).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hn := hd.nn
  refine (mul_le_mul_of_nonneg_right (hd.small le_rfl) (by positivity)).trans ?_
  convert mul_le_mul_of_nonneg_left hscale (show (0:ℝ) ≤ 80*D^11 by positivity) using 1 <;>
    ring

end BeyondBox.CommonFrequency
