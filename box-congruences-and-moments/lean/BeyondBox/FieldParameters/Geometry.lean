module

public import BeyondBox.FieldParameters.Canonical
public import BeyondBox.FieldParameters.Translate

/-!
# Primitive coordinates and the prime support of the correction
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open BranchFactors BoxMoments.Geometry

namespace Canonical

variable {τ ι : Type*} [Fintype ι] {R : Reduced τ} {m B b : ℕ}
    {pairs : Datum → Prop} (Z : Cover R ι m B) (hv : Truncated pairs)
    (M : Models pairs R) (hb : 0 < b) (hz : Z.bad ∣ b)

/-- One chosen primitive representative per parameter. -/
structure Coordinates (τ : Type*) where
  u : τ → ℤ
  v : τ → ℤ
  coprime : ∀ t, IsCoprime (u t) (v t)

def coord (a : τ → ℤ) (w : Vector τ) : ℤ :=
  if w.2.1 then w.2.2 * a w.1 else -((w.2.2 : ℤ) * a w.1)

theorem coord_dvd (a : τ → ℤ) (w : Vector τ) (h : ℕ) :
    (h:ℤ) ∣ coord a w ↔ (h:ℤ) ∣ (w.2.2 : ℤ) * a w.1 := by
  unfold coord
  split <;> simp

def plane (J : Coordinates τ) : Plane (model Z hv M hb hz) where
  u := coord J.u
  v := coord J.v
  common := by
    intro w h
    change h ∣ w.2.2 ↔ (h:ℤ) ∣ coord J.u w ∧ (h:ℤ) ∣ coord J.v w
    rw [coord_dvd, coord_dvd, ← Int.natCast_dvd_natCast]
    constructor
    · exact fun h ↦ ⟨dvd_mul_of_dvd_left h _, dvd_mul_of_dvd_left h _⟩
    · rintro ⟨hu, hv⟩
      obtain ⟨x, y, he⟩ := J.coprime w.1
      have hh := dvd_add (dvd_mul_of_dvd_right hu x) (dvd_mul_of_dvd_right hv y)
      rwa [mul_left_comm x, mul_left_comm y, ← mul_add, he, mul_one] at hh

end Canonical

namespace Modulus
variable (Z : Modulus)

def primitiveDigit (p : Z.U) (z : Z.Pair p.val) : Prop :=
  ¬ ((p.val.val:ℤ) ∣ z.1.val ∧ (p.val.val:ℤ) ∣ z.2.val)

theorem primitiveDigit_iff {τ ν : Type*} {A : Parameters τ ν} (J : Plane A)
    (p : Z.U) (w : ν) :
    Z.primitiveDigit p (Z.read (J.u w) (J.v w) p) ↔ ¬p.val.val ∣ A.content w := by
  have hd : 0 < Z.q.factorization p.val.val :=
    p.val.property.factorization_pos_of_dvd Z.pos.ne' ((Z.support _).mp p.property)
  have h : (p.val.val:ℤ) ∣ (Z.size p.val:ℤ) := by
    exact_mod_cast dvd_pow_self p.val.val hd.ne'
  have he := (Z.read_eq (J.u w) (J.v w) _).mp rfl
  rw [primitiveDigit, J.common, ((he.1 p).of_dvd h).dvd_iff, ((he.2 p).of_dvd h).dvd_iff]

variable {Z} {b k d : ℕ}

theorem restrict_product (hq : Z.q = b * k ^ 3 * d ^ 2) (h : 0 < b*k) (f : ℕ → ℝ) :
    (∏ p : Z.U, if p.val.val ∣ b*k then f p.val.val else 1) =
      ∏ p ∈ (b*k).primeFactors, f p := by
  have he : (Z.U.filter fun p ↦ p.val ∣ b*k).image (fun p ↦ p.val) = (b*k).primeFactors := by
    ext i
    constructor
    · intro hi
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
      exact Nat.mem_primeFactors.mpr ⟨p.property, (mem_filter.mp hp).2, h.ne'⟩
    · intro hi
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hi
      exact mem_image.mpr ⟨⟨i,hp⟩, mem_filter.mpr
        ⟨include_primes hq ⟨i,hp⟩ (.inl hd), hd⟩, rfl⟩
  rw [← he, prod_image (f := f) (g := fun p : Nat.Primes ↦ p.val)
    (fun _ _ _ _ h ↦ Subtype.ext h), prod_filter]
  exact prod_coe_sort Z.U (fun p ↦ if p.val ∣ b*k then f p.val else 1)

theorem amount_eq (hq : Z.q = b * k ^ 3 * d ^ 2) (h : 0 < b*k)
    (H : Predicates Z) (z : Z.Tuple) (a e : ℕ)
    (hc : ∀ p : Z.U, p.val.val ∣ b*k → H.charge p (z p) =
      (p.val.val:ℝ) ^ a.factorization p.val.val / (p.val.val:ℝ) ^ e.factorization p.val.val) :
    partialQ a e (b*k) = H.amount b k z := by
  unfold partialQ Predicates.amount
  rw [← restrict_product hq h]
  refine prod_congr rfl fun p _ ↦ ?_
  split
  · exact (hc _ ‹_›).symm
  · rfl

end Modulus

end BeyondBox.FieldParameters
