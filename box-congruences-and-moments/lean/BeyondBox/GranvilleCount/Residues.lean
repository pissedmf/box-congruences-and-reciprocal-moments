module

public import BeyondBox.GranvilleCount.Trials
public import Mathlib.Data.ZMod.Basic

/-!
# Residues of a primitive pair and the Chinese remainder theorem
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.GranvilleCount

variable {X R : Type*} {q l : ℕ}

def classSet [Fintype R] (c : X → R) (P : X → Prop) : Finset R :=
  univ.filter fun r ↦ ∃ x, c x = r ∧ P x

theorem classSet_mem [Fintype R] {c : X → R} {P : X → Prop}
    (h : ∀ x y, c x = c y → (P x ↔ P y)) (x : X) : c x ∈ classSet c P ↔ P x := by
  rw [classSet, mem_filter, and_iff_right (mem_univ _)]
  exact ⟨fun ⟨y, hy, hP⟩ ↦ (h y x hy).mp hP, fun hx ↦ ⟨x, rfl, hx⟩⟩

theorem classSet_mono [Fintype R] (c : X → R) {P Q : X → Prop} (h : ∀ x, P x → Q x) :
    classSet c P ⊆ classSet c Q := by
  intro r hr
  obtain ⟨hu,x,hx,hP⟩ := mem_filter.mp hr
  exact mem_filter.mpr ⟨hu,x,hx,h x hP⟩

abbrev Vector := ℤ × ℤ
abbrev Residue (q : ℕ) := ZMod q × ZMod q

def reduce (q : ℕ) (v : Vector) : Residue q := (v.1, v.2)

def content (v : Vector) := v.1.natAbs.gcd v.2.natAbs

theorem dvd_content {v : Vector} : l ∣ content v ↔ (l:ℤ) ∣ v.1 ∧ (l:ℤ) ∣ v.2 := by
  rw [content, Nat.dvd_gcd_iff, ← Int.natAbs_dvd_natAbs, ← Int.natAbs_dvd_natAbs,
    Int.natAbs_natCast]

theorem content_congr {x y : Vector} (he : reduce q x = reduce q y) :
    Nat.gcd (content x) q = Nat.gcd (content y) q := by
  have h₁ := (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.fst he : (x.1:ZMod q) = y.1)
  have h₂ := (ZMod.intCast_eq_intCast_iff _ _ _).mp (congrArg Prod.snd he : (x.2:ZMod q) = y.2)
  have hd (d : ℕ) (hw : d ∣ q) : d ∣ content x ↔ d ∣ content y := by
    rw [dvd_content, dvd_content]
    have H {a b : ℤ} (hab : a ≡ b [ZMOD q]) : (d:ℤ) ∣ a ↔ (d:ℤ) ∣ b := by
      have h := hab.of_dvd (by exact_mod_cast hw : (d:ℤ) ∣ q)
      rw [← Int.modEq_zero_iff_dvd, ← Int.modEq_zero_iff_dvd]
      exact ⟨h.symm.trans, h.trans⟩
    exact and_congr (H h₁) (H h₂)
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd ((hd _ (Nat.gcd_dvd_right _ _)).mp (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))
    (Nat.dvd_gcd ((hd _ (Nat.gcd_dvd_right _ _)).mpr (Nat.gcd_dvd_left _ _)) (Nat.gcd_dvd_right _ _))

/-- Intersecting one residue class with a divisor condition on the gcd is
a single translated square lattice whenever the moduli are coprime. -/
theorem crt_pair (hc : l.Coprime q) (r : Residue q) :
    ∃ z : Residue (q*l), ∀ x : Vector,
      reduce (q*l) x = z ↔ reduce q x = r ∧ l ∣ content x := by
  let e := ZMod.chineseRemainder hc.symm
  refine ⟨(e.symm (r.1,0), e.symm (r.2,0)), fun x ↦ ?_⟩
  have h (u : ℤ) (a : ZMod q) :
      (u:ZMod (q*l)) = e.symm (a,0) ↔ (u:ZMod q) = a ∧ (l:ℤ) ∣ u := by
    rw [← e.injective.eq_iff, e.apply_symm_apply, map_intCast, Prod.ext_iff]
    simp [ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [reduce, Prod.mk.injEq, h, h, reduce, Prod.ext_iff, dvd_content]
  tauto

theorem content_bounds {v : Vector} {P : ℝ} (hv : v ≠ 0)
    (hx : (v.1.natAbs:ℝ) ≤ P) (hy : (v.2.natAbs:ℝ) ≤ P) :
    0 < content v ∧ (content v:ℝ) ≤ P := by
  by_cases h : v.1 = 0
  · have h' : v.2 ≠ 0 := fun he ↦ hv (Prod.ext h he)
    simpa only [content, h, Int.natAbs_zero, Nat.gcd_zero_left] using
      And.intro (Int.natAbs_pos.mpr h') hy
  · have h' := Int.natAbs_pos.mpr h
    exact ⟨Nat.gcd_pos_of_pos_left _ h',
      (Nat.cast_le.mpr (Nat.le_of_dvd h' (Nat.gcd_dvd_left _ _))).trans hx⟩

end BeyondBox.GranvilleCount
