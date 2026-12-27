module

public import BeyondBox.CrossModuli.Recover

/-!
# Unit separation from every other branch
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossModuli

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections BeyondBox.TwistFrames
open BeyondBox.TwistCensus.Branch BeyondBox.TwistEuler

open BeyondBox.TwistCensus BeyondBox.CrossBase

variable {A B : ℤ} (hd : 4*A^3 + 27*B^2 ≠ 0)

open TwistRootBounds

variable {L p : ℕ} {x : Choice A B} {r : Root} {z : ℤ}
  (hL : Large A B L) (h : Eligible L x) (hr : r ∈ seeds x)

include hd in
theorem rational_label (hz : binary A B z 1 = 0) :
    2 ≤ factorCount A B ∧
      ∃ (i : Label A B) (b : I A B), vec b = (z,1) ∧ label A B i = index A B b := by
  have ht : (z:ℚ) ∈ finiteBranches A B := by
    apply (branches_exact A B _).mpr
    simp [binary] at hz
    unfold cubic
    exact_mod_cast hz
  let b := some (⟨z,ht⟩ : ↥(finiteBranches A B))
  have hh : 0 < (finiteBranches A B).card := card_pos.mpr ⟨_,ht⟩
  have hn : index A B b ≠ infinity A B :=
    fun he => by have hn : b = none := (index A B).injective he; simp [b] at hn
  obtain ⟨i,hi⟩ := Fin.exists_succAbove_eq hn
  refine ⟨?_,i,b,by simp [b,vec,signed],hi⟩
  have hc := factor_cases hd
  unfold branchCount at hc
  omega

include hd hL h hr in
theorem root_info : r.2 < (modulus x)^2 ∧
    (modulus x:ℤ)^2 ∣ TwistRootBounds.f A B r.2 := by
  have ht := (restricted_mem.mp hr).1.2.2.2
  simpa [affine hd hL h hr, TwistRootBounds.f] using ht

include hd hL h hr in
theorem assigned_at (hz : binary A B z 1 = 0) {i : Label A B} {b : I A B}
    (hb : vec b = (z,1)) (hp : p ∈ (x (some i)).primeFactors) (he : (p:ℤ) ∣ z-r.2) :
    label A B i = index A B b := by
  have hpp := (Nat.mem_primeFactors.mp hp).1
  have hu := hL p ((h.rough _).2 p hp)
  have hq := (Nat.mem_primeFactors.mp (eligible_factor h hp)).2.1
  have hs := (restricted_mem.mp hr).1
  have hm := (pow_dvd_pow_of_dvd (by exact_mod_cast hq : (p:ℤ) ∣ (modulus x:ℤ)) 2).trans
    (root_info hd hL h hr).2
  have hf : (p:ℤ)^2 ∣ TwistRootBounds.f A B z := by
    simp [binary] at hz
    simp [TwistRootBounds.f,hz]
  have hdv := good_diff hpp (good hd hpp hu) hm hf he
  have ha := affine hd hL h hr
  have hp1 : (down p r).1 = 1 := by simp [down,ha]
  have hv : Span (modulus x) r (r.2,1) := by simp [Span,ha]
  have hv' : (p:ℤ)^2 ∣ (r.2:ℤ)-(down p r).2 := by
    simpa [hp1] using (span_down hq hs hv).2
  have hw : Span p (down p r) (vec b) := by
    rw [hb]
    simpa [Span,hp1] using dvd_add hdv hv'
  exact (seed_at h hr hp).symm.trans
    ((paint_iff hd hpp hu (down_root hq hs) b).mpr (tag_eq (prim b) (down_root hq hs) hw).symm)

end BeyondBox.CrossModuli
