module

public import BeyondBox.CommonFrequency.Peak
public import BeyondBox.CommonFrequency.Peaks

/-!
# The pointwise cap entering the character average
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q Q T U M : ℕ} {D : ℝ} [NeZero T]

theorem expanded (Q z l u m : ℕ) (t : ZMod T) :
    ∑ i ∈ sites Q z l u m, (1:ℂ) * char (point T z i * t) =
      ∑ a ∈ (Ioc l u).filter (fun a => (z+a).Coprime Q),
        progression (t * ((z+a : ℕ) : ZMod T)⁻¹) m := by
  rw [sites,sum_product,sum_comm]
  refine sum_congr rfl fun a _ => ?_
  unfold progression
  exact sum_congr rfl fun j _ => by
    rw [one_mul,point]
    congr 1
    ring

theorem peak_cap (hd : Loss q D) (hT : T ∣ Q) (hQ : Q ∣ q) (hq : T ≤ q) (hT' : 1 < T)
    (hU : U ≤ q) (hu : M ≤ U) (z : ℕ) (hz : z=0 ∨ BoxBound q D)
    (t : ZMod T) (ht : IsUnit t) :
    peak Q z U M t ≤ 64*D^4*U^2 := by
  refine peak_le t fun l u m _ h₁ h₂ => ?_
  let S := (Ioc l u).filter fun a => (z+a).Coprime Q
  let v (a : ℕ) := t * ((z+a : ℕ) : ZMod T)⁻¹
  have hs : S ⊆ segmentN U := by
    intro a ha
    have h := mem_Ioc.mp (mem_filter.mp ha).1
    exact mem_Icc.mpr ⟨by omega,h.2.trans h₁⟩
  have hv (a : ℕ) (ha : a ∈ S) : ((z+a : ℕ) : ZMod T) * v a = t := by
    have hc := (mem_filter.mp ha).2.coprime_dvd_right hT
    unfold v
    rw [mul_left_comm,ZMod.coe_mul_inv_eq_one _ hc,mul_one]
  have h' (a : ℕ) (ha : a ∈ S) : ‖progression (v a) m‖ ≤
      damp M T (v a).val + damp M T (-(v a)).val :=
    two_ends _ (unit_positive (isUnit_of_mul_isUnit_right ((hv _ ha).symm ▸ ht)) hT') h₂
  have h₃ := box_damped hd (hT.trans hQ) hT' hq hU z hz t ht S hs v hv M
  have h₄ := box_damped hd (hT.trans hQ) hT' hq hU z hz (-t) ht.neg S hs
    (fun a => -(v a)) (fun a ha => by rw [mul_neg,hv _ ha]) M
  have hh := (harmonic_le T).trans (hd.logs T (hq.trans
    ((Nat.le_succ _).trans (loss_room q))))
  have hd' := hd.nn
  have hm : (M:ℝ) ≤ U*D := by
    exact (Nat.cast_le.mpr hu).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hd.one)
  have h₅ : ‖∑ a ∈ S, progression (v a) m‖ ≤ 8*D^2*U := by
    refine ((norm_sum_le _ _).trans (sum_le_sum h')).trans ?_
    rw [sum_add_distrib]
    have hl := mul_le_mul_of_nonneg_left hm hd'
    have hr := mul_le_mul_of_nonneg_left hh (show (0:ℝ) ≤ U*D by positivity)
    linarith only [h₃,h₄,hl,hr]
  rw [energy,expanded]
  exact (pow_le_pow_left₀ (norm_nonneg _) h₅ 2).trans_eq (by ring)

end BeyondBox.CommonFrequency
