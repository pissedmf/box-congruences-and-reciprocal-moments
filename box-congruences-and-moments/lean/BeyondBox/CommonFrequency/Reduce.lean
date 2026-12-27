module

public import BeyondBox.CommonFrequency.Peak
public import BeyondBox.CommonFrequency.Lifts

/-!
# Reduction of the additive character to its exact modulus
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {Q T d : ℕ} [NeZero Q] [NeZero T]

theorem char_reduce (h : Q = d*T) (hd : T ∣ Q) (x : ZMod Q) :
    char ((d : ZMod Q) * x) = char (ZMod.castHom hd (ZMod T) x) := by
  have hp := NeZero.pos Q
  have hd' : 0 < d := Nat.pos_of_mul_pos_right (h ▸ hp)
  rw [← ZMod.natCast_zmod_val x,← Nat.cast_mul,map_natCast,char,char,
    ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,ZMod.toCircle_natCast,ZMod.toCircle_natCast]
  push_cast
  have he : (Q:ℂ) = d*T := by exact_mod_cast h
  rw [he]
  field_simp

theorem progression_reduce (h : Q = d*T) (l L : ℕ) :
    progression ((d*l : ℕ) : ZMod Q) L = progression (l : ZMod T) L := by
  have hd : T ∣ Q := by rw [h]; exact dvd_mul_left _ _
  refine sum_congr rfl fun j _ => ?_
  rw [Nat.cast_mul,mul_assoc,char_reduce h hd,map_mul,map_natCast,map_natCast]

theorem coefficient_reduce (h : Q = d*T) (a z l : ℕ) (ha : a.Coprime Q)
    {s : Finset (ℕ × ℕ)} (hs : ∀ i ∈ s, (z+i.2).Coprime Q) :
    ‖sound s z (a : ZMod Q)⁻¹ (↑(d*l : ℕ))‖^2 =
      energy s (point T z) (fun _ => 1) (-((a : ZMod T)⁻¹ * l)) := by
  have hd : T ∣ Q := by rw [h]; exact dvd_mul_left _ _
  have hv (r : ℕ) (hr : r.Coprime Q) :
      ZMod.castHom hd (ZMod T) (r : ZMod Q)⁻¹ = (r : ZMod T)⁻¹ := by
    rw [ZMod.castHom_apply,ZMod.cast_eq_val]
    exact inverse_cast hd hr
  unfold sound energy
  congr 2
  refine sum_congr rfl fun i hi => ?_
  rw [one_mul,Nat.cast_mul,neg_mul_eq_mul_neg,mul_assoc,char_reduce h hd,
    map_mul,map_neg,map_natCast,map_mul,hv _ ha,point,map_mul,map_natCast,hv _ (hs i hi),point]
  congr 1
  ring

theorem reduced_cost {u m l U M : ℕ} (h : Q = d*T) (a z j : ℕ) (ha : a.Coprime Q)
    (hl : l ≤ u) (hu : u ≤ U) (hm : m ≤ M) (L : ℕ) :
    ‖progression ((d*j : ℕ) : ZMod Q) L‖^2 *
        ‖sound (sites Q z l u m) z (a : ZMod Q)⁻¹ (↑(d*j : ℕ))‖^2 ≤
      ‖progression (j : ZMod T) L‖^2 *
        peak Q z U M ((a : ZMod T)⁻¹ * (j : ZMod T)) := by
  rw [progression_reduce h,coefficient_reduce (s := sites Q z l u m) h a z j ha
    (fun _ hi => (mem_filter.mp (mem_product.mp hi).2).2)]
  exact mul_le_mul_of_nonneg_left ((peak_ge hl hu hm Q z _).trans_eq (peak_neg _ _ _ _ _))
    (sq_nonneg _)

omit [NeZero T] in
theorem group_frequencies (f : ℕ → ℝ) :
    ∑ k ∈ Ico 1 Q, f k =
      ∑ d ∈ Q.divisors, ∑ l ∈ Ico 1 (Q/d), if l.Coprime (Q/d) then f (d*l) else 0 := by
  rw [← sum_fiberwise_of_maps_to (g := fun k => Nat.gcd k Q)
    (t := Q.divisors) (fun _ _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _,NeZero.ne _⟩)]
  refine sum_congr rfl fun d hd => ?_
  have hp := Nat.pos_of_mem_divisors hd
  have hv := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
  rw [← sum_filter]
  symm
  refine sum_bij (fun l _ => d*l) ?_ (fun _ _ _ _ h => Nat.mul_left_cancel hp h) ?_
    (fun _ _ => rfl)
  · intro l hl
    obtain ⟨hl,hc⟩ := mem_filter.mp hl
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp hl
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.mul_pos hp h₁,?_⟩,?_⟩
    · exact (Nat.mul_lt_mul_of_pos_left h₂ hp).trans_eq hv
    · conv => lhs; rhs; rw [← hv]
      rw [Nat.gcd_mul_left,hc.gcd_eq_one,mul_one]
  intro k hk
  obtain ⟨hk,hg⟩ := mem_filter.mp hk
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp hk
  subst d
  have hi := Nat.mul_div_cancel' (Nat.gcd_dvd_left k Q)
  have hlt : k/k.gcd Q < Q/k.gcd Q := by
    by_contra! hh
    have h := Nat.mul_le_mul_left (k.gcd Q) hh
    rw [hi,hv] at h
    exact h₂.not_ge h
  exact ⟨k/(k.gcd Q),mem_filter.mpr ⟨mem_Ico.mpr
    ⟨Nat.div_pos (Nat.le_of_dvd h₁ (Nat.gcd_dvd_left _ _)) hp,hlt⟩,
      Nat.coprime_div_gcd_div_gcd hp⟩,hi⟩

end BeyondBox.CommonFrequency
