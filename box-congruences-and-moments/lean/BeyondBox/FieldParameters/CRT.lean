module

public import BeyondBox.FieldParameters.Digits
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.Data.Int.ModEq

/-!
# Chinese remaindering for the primitive divisor expansion
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

namespace Modulus
variable (Z : Modulus)

theorem divides_all (v : ℕ) :
    Z.q ∣ v ↔ ∀ p : Z.U, Z.size p.val ∣ v := by
  constructor
  · intro h p
    exact ((p.val.property.pow_dvd_iff_le_factorization Z.pos.ne').mpr le_rfl).trans h
  · intro h
    by_cases hv : v = 0
    · exact hv.symm ▸ dvd_zero _
    refine (Nat.factorization_le_iff_dvd Z.pos.ne' hv).mp fun p ↦ ?_
    by_cases hp : p.Prime
    · by_cases hd : p ∣ Z.q
      · let u : Z.U := ⟨⟨p,hp⟩, (Z.support _).mpr hd⟩
        exact (hp.pow_dvd_iff_le_factorization hv).mp (h u)
      · rw [Nat.factorization_eq_zero_of_not_dvd hd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

theorem primewise (a b : ℤ) :
    a ≡ b [ZMOD Z.q] ↔ ∀ p : Z.U, a ≡ b [ZMOD Z.size p.val] := by
  simp only [Int.modEq_iff_dvd, Int.natCast_dvd]
  exact Z.divides_all _

theorem simultaneous {h : ℕ} (hc : h.Coprime Z.q) (z : Z.U → ℕ) :
    ∃ r : ℕ, ∀ v : ℤ, v ≡ r [ZMOD (h*Z.q : ℕ)] ↔
      (h:ℤ) ∣ v ∧ ∀ p : Z.U, v ≡ z p [ZMOD Z.size p.val] := by
  have hp (p : Z.U) : Z.size p.val ≠ 0 := pow_ne_zero _ p.val.property.ne_zero
  let a := Nat.chineseRemainderOfFinset z (fun p : Z.U ↦ Z.size p.val) univ
    (fun p _ ↦ hp p) (fun p _ q _ h ↦
      ((Nat.coprime_primes p.val.property q.val.property).mpr
        (fun he ↦ h (Subtype.ext (Subtype.ext he)))).pow _ _)
  let r := Nat.chineseRemainder hc 0 a.val
  have hr₁ : (r.val:ℤ) ≡ 0 [ZMOD h] := by
    simpa using (Int.natCast_modEq_iff.mpr r.property.1)
  have hr₂ : (r.val:ℤ) ≡ a.val [ZMOD Z.q] := Int.natCast_modEq_iff.mpr r.property.2
  have hr₃ (p : Z.U) : (r.val:ℤ) ≡ z p [ZMOD Z.size p.val] :=
    ((Z.primewise _ _).mp hr₂ p).trans (Int.natCast_modEq_iff.mpr (a.property p (mem_univ p)))
  refine ⟨r.val, fun v ↦ ?_⟩
  have he : (h:ℤ).natAbs.Coprime (Z.q:ℤ).natAbs := by simpa using hc
  rw [Nat.cast_mul, ← Int.modEq_and_modEq_iff_modEq_mul he,
    Z.primewise, ← Int.modEq_zero_iff_dvd]
  exact ⟨fun hv ↦ ⟨hv.1.trans hr₁, fun p ↦ (hv.2 p).trans (hr₃ p)⟩,
    fun hv ↦ ⟨hv.1.trans hr₁.symm, fun p ↦ (hv.2 p).trans (hr₃ p).symm⟩⟩

def digit (n : ℕ) (hn : 0 < n) (v : ℤ) : Fin n :=
  ⟨(v % (n:ℤ)).toNat, by
    have h₁ := Int.emod_lt_of_pos v (by exact_mod_cast hn : 0 < (n:ℤ))
    omega⟩

theorem digit_eq {n : ℕ} (hn : 0 < n) (v : ℤ) (z : Fin n) :
    digit n hn v = z ↔ v ≡ z.val [ZMOD n] := by
  have h := Int.emod_nonneg v (by positivity : (n:ℤ) ≠ 0)
  have h' : (z.val : ℤ) < (n:ℤ) := by exact_mod_cast z.isLt
  rw [Fin.ext_iff, Int.ModEq, Int.emod_eq_of_lt (by positivity) h']
  change (v % (n:ℤ)).toNat = z.val ↔ v % (n:ℤ) = (z.val:ℤ)
  omega

def read (a b : ℤ) : Z.Tuple := fun p ↦
  (digit _ (pow_pos p.val.property.pos _) a, digit _ (pow_pos p.val.property.pos _) b)

theorem read_eq (a b : ℤ) (z : Z.Tuple) :
    Z.read a b = z ↔ (∀ p : Z.U, a ≡ (z p).1.val [ZMOD Z.size p.val]) ∧
      ∀ p : Z.U, b ≡ (z p).2.val [ZMOD Z.size p.val] := by
  constructor
  · intro h
    rw [← h]
    exact ⟨fun p ↦ (digit_eq (pow_pos p.val.property.pos _) _ _).mp rfl, fun p ↦ (digit_eq (pow_pos p.val.property.pos _) _ _).mp rfl⟩
  · intro h
    funext p
    exact Prod.ext ((digit_eq (pow_pos p.val.property.pos _) _ _).mpr (h.1 p)) ((digit_eq (pow_pos p.val.property.pos _) _ _).mpr (h.2 p))

theorem combined {h : ℕ} (hc : h.Coprime Z.q) (z : Z.Tuple) :
    ∃ r s : ℕ, ∀ a b : ℤ,
      (Z.read a b = z ∧ ((h:ℤ) ∣ a ∧ (h:ℤ) ∣ b)) ↔
        a ≡ r [ZMOD (h*Z.q : ℕ)] ∧ b ≡ s [ZMOD (h*Z.q : ℕ)] := by
  obtain ⟨r, hr⟩ := Z.simultaneous hc (fun p ↦ (z p).1.val)
  obtain ⟨s, hs⟩ := Z.simultaneous hc (fun p ↦ (z p).2.val)
  refine ⟨r, s, fun a b ↦ ?_⟩
  rw [Z.read_eq, hr, hs]
  tauto

end Modulus

end BeyondBox.FieldParameters
