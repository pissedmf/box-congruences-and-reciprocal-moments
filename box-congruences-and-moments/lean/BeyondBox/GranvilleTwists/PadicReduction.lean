module

public import BeyondBox.GranvilleTwists.Haar
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Algebra.Group.Prod

/-!
# Reduction of additive Haar probability on one or two p-adic coordinates
-/

@[expose] public section

noncomputable section

open Finset PadicInt
open scoped Classical

namespace BeyondBox.GranvilleTwists

namespace PadicReduction

variable (p : ℕ) [Fact p.Prime] (e : ℕ)

def red := (toZModPow (p := p) e).toAddMonoidHom

def pair := (red p e).prodMap (red p e)

theorem onto : Function.Surjective (red p e) := by
  intro y
  obtain ⟨a,rfl⟩ := ZMod.intCast_surjective y
  exact ⟨a,map_intCast (toZModPow e) a⟩

theorem closed_zero : IsClosed (red p e ⁻¹' {0}) := by
  have he : red p e ⁻¹' {0} = {x : ℤ_[p] | ‖x‖ ≤ (p:ℝ)^(-(e:ℤ))} := by
    ext x
    change toZModPow e x = 0 ↔ ‖x‖ ≤ _
    rw [norm_le_pow_iff_mem_span_pow,← ker_toZModPow,RingHom.mem_ker]
  rw [he]
  exact isClosed_le continuous_norm continuous_const

theorem pair_onto : Function.Surjective (pair p e) := by
  rintro ⟨u,v⟩
  obtain ⟨x,hx⟩ := onto p e u
  obtain ⟨y,hy⟩ := onto p e v
  exact ⟨(x,y),Prod.ext hx hy⟩

theorem pair_closed_zero : IsClosed (pair p e ⁻¹' {0}) := by
  have he : pair p e ⁻¹' {0} = (red p e ⁻¹' {0}) ×ˢ (red p e ⁻¹' {0}) := by
    ext z
    exact Prod.ext_iff
  rw [he]
  exact (closed_zero p e).prod (closed_zero p e)

theorem line_cylinder (S : Finset (ZMod (p^e))) :
    normalizedHaar (red p e ⁻¹' (S : Set (ZMod (p^e)))) =
      (S.card:ℝ)/Fintype.card (ZMod (p^e)) :=
  cylinder (red p e) (onto p e) (closed_zero p e) S

theorem pair_cylinder (S : Finset (ZMod (p^e) × ZMod (p^e))) :
    normalizedHaar (pair p e ⁻¹' (S : Set (ZMod (p^e) × ZMod (p^e)))) =
      (S.card:ℝ)/Fintype.card (ZMod (p^e) × ZMod (p^e)) :=
  cylinder (pair p e) (pair_onto p e) (pair_closed_zero p e) S

variable {p e} {a : ℤ} {x : ℤ_[p]}

theorem reduce_le {m : ℕ} (hm : m ≤ e) (he : toZModPow e x = (a:ZMod (p^e))) :
    toZModPow m x = (a:ZMod (p^m)) := by
  rw [← zmod_cast_comp_toZModPow m e hm,RingHom.comp_apply,he,map_intCast]

theorem divides (he : toZModPow e x = (a:ZMod (p^e))) :
    (p:ℤ_[p])^e ∣ x ↔ p^e ∣ a.natAbs := by
  rw [← Ideal.mem_span_singleton,← ker_toZModPow,RingHom.mem_ker,he,
    ZMod.intCast_zmod_eq_zero_iff_dvd,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]

theorem prime_divides (h : 1 ≤ e) (he : toZModPow e x = (a:ZMod (p^e))) :
    (p:ℤ_[p]) ∣ x ↔ (p:ℤ) ∣ a := by
  have hh := divides (reduce_le h he)
  rw [pow_one,pow_one] at hh
  rw [hh,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]

end PadicReduction

end BeyondBox.GranvilleTwists
