module

public import BeyondBox.FieldParameters.Valuations
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.BigOperators

/-!
# Local digits and the exact number of joint labels
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

/-- Local moduli indexed by the primes dividing q. -/
structure Modulus where
  q : ℕ
  pos : 0 < q
  U : Finset Nat.Primes
  support : ∀ p : Nat.Primes, p ∈ U ↔ p.val ∣ q

namespace Modulus
variable (Z : Modulus)

def ofNat (q : ℕ) (hq : 0 < q) : Modulus where
  q := q
  pos := hq
  U := q.primeFactors.attach.image fun p ↦
    (⟨p.val, Nat.prime_of_mem_primeFactors p.property⟩ : Nat.Primes)
  support := by
    intro p
    constructor
    · intro h
      obtain ⟨u, _, hu⟩ := mem_image.mp h
      have he : u.val = p.val := congrArg (fun v : Nat.Primes ↦ v.val) hu
      rw [← he]
      exact (Nat.mem_primeFactors.mp u.property).2.1
    · intro h
      exact mem_image.mpr ⟨⟨p.val, Nat.mem_primeFactors.mpr ⟨p.property, h, hq.ne'⟩⟩,
        mem_attach _ _, Subtype.ext rfl⟩

def size (p : Nat.Primes) := p.val ^ Z.q.factorization p.val
abbrev Pair (p : Nat.Primes) := Fin (Z.size p) × Fin (Z.size p)
abbrev Tuple := (p : Z.U) → Z.Pair p.val

theorem size_product : (∏ p ∈ Z.U, Z.size p) = Z.q := by
  have he : Z.U.image (fun p : Nat.Primes ↦ p.val) = Z.q.primeFactors := by
    ext i
    constructor
    · intro hi
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hi
      exact Nat.mem_primeFactors.mpr ⟨p.property, (Z.support p).mp hp, Z.pos.ne'⟩
    · intro hi
      obtain ⟨hp, hd, _⟩ := Nat.mem_primeFactors.mp hi
      exact mem_image.mpr ⟨⟨i, hp⟩, (Z.support _).mpr hd, rfl⟩
  have h := Nat.prod_primeFactors_pow_factorization Z.pos.ne'
  rw [← he] at h
  exact (Finset.prod_image (f := fun p : ℕ ↦ p ^ Z.q.factorization p)
    (g := fun p : Nat.Primes ↦ p.val) (s := Z.U) (fun _ _ _ _ h ↦ Subtype.ext h)).symm.trans h.symm

theorem card_tuple : Fintype.card Z.Tuple = Z.q ^ 2 := by
  unfold Tuple Pair
  rw [Fintype.card_pi]
  simp only [Fintype.card_prod, Fintype.card_fin, ← sq]
  rw [prod_pow, prod_coe_sort Z.U Z.size, Z.size_product]

def encode (z : Z.Tuple) : ℕ := (Fintype.equivFin Z.Tuple z).val

def decode (i : ℕ) : Z.Tuple :=
  if h : i < Fintype.card Z.Tuple then (Fintype.equivFin Z.Tuple).symm ⟨i,h⟩ else
    fun p ↦ (⟨0, pow_pos p.val.property.pos _⟩, ⟨0, pow_pos p.val.property.pos _⟩)

theorem decode_encode (z : Z.Tuple) : Z.decode (Z.encode z) = z := by
  unfold decode encode
  rw [dite_eq_left (Fintype.equivFin Z.Tuple z).isLt]
  exact (Fintype.equivFin Z.Tuple).symm_apply_apply z

theorem injective : Function.Injective Z.encode :=
  Function.LeftInverse.injective (Z.decode_encode)

def labels (good : Z.Tuple → Prop) : Finset ℕ := (univ.filter good).image Z.encode

theorem labels_range (good : Z.Tuple → Prop) : Z.labels good ⊆ range (Z.q^2) := by
  intro i hi
  obtain ⟨z, _, rfl⟩ := mem_image.mp hi
  rw [mem_range, ← Z.card_tuple]
  exact (Fintype.equivFin Z.Tuple z).isLt

theorem mem_labels (good : Z.Tuple → Prop) (z : Z.Tuple) :
    Z.encode z ∈ Z.labels good ↔ good z := by
  constructor
  · intro h
    obtain ⟨w, hw, he⟩ := mem_image.mp h
    exact Z.injective he ▸ (mem_filter.mp hw).2
  · intro h
    exact mem_image.mpr ⟨z, mem_filter.mpr ⟨mem_univ z, h⟩, rfl⟩

theorem of_label {good : Z.Tuple → Prop} {i : ℕ} (hi : i ∈ Z.labels good) :
    Z.encode (Z.decode i) = i ∧ good (Z.decode i) := by
  obtain ⟨z, hz, rfl⟩ := mem_image.mp hi
  rw [Z.decode_encode]
  exact ⟨rfl, (mem_filter.mp hz).2⟩

end Modulus

end BeyondBox.FieldParameters

/-! ## Prime-by-prime tests producing the accepted labels -/

namespace BeyondBox.FieldParameters

open ArithmeticFunction
open scoped Moebius

theorem squarefree_dvd {d K : ℕ} (hd : Squarefree d) (hK : 0 < K) :
    d ∣ K ↔ ∀ p : ℕ, p.Prime → p ∣ d → 1 ≤ K.factorization p := by
  constructor
  · exact fun h p hp hpd ↦ hp.factorization_pos_of_dvd hK.ne' (hpd.trans h)
  · intro h
    refine (Nat.factorization_le_iff_dvd hd.ne_zero hK.ne').mp fun p ↦ ?_
    by_cases hp : p.Prime
    · by_cases hpd : p ∣ d
      · exact (hd.natFactorization_le_one p).trans (h p hp hpd)
      · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
        exact Nat.zero_le _
    · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact Nat.zero_le _

variable {Z : Modulus} {B k d K : ℕ}

theorem Modulus.include_primes (hq : Z.q = B * k ^ 3 * d ^ 2) (p : Nat.Primes)
    (h : p.val ∣ B*k ∨ p.val ∣ d) : p ∈ Z.U := by
  rw [Z.support, hq]
  rcases h with h | h
  · refine dvd_mul_of_dvd_left ?_ _
    rcases p.property.dvd_mul.mp h with h | h
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right (dvd_pow h (by decide)) _
  · exact dvd_mul_of_dvd_right (dvd_pow h (by decide)) _

/-- The local predicates inspect only a single pair of digits. At a bad
prime the same label also determines the correction factor. -/
structure Predicates (Z : Modulus) where
  primitive : ∀ p : Z.U, Z.Pair p.val → Prop
  exactAt : ∀ p : Z.U, Z.Pair p.val → Prop
  deep : ∀ p : Z.U, Z.Pair p.val → Prop
  charge : ∀ p : Z.U, Z.Pair p.val → ℝ
  pos : ∀ p z, 0 < charge p z

namespace Predicates
variable (H : Predicates Z)

def valid (B k d : ℕ) (z : Z.Tuple) : Prop :=
  (B*k).Coprime d ∧ ∀ p : Z.U, H.primitive p (z p) ∧
    (p.val.val ∣ B*k → H.exactAt p (z p)) ∧ (p.val.val ∣ d → H.deep p (z p))

def amount (B k : ℕ) (z : Z.Tuple) : ℝ :=
  ∏ p : Z.U, if p.val.val ∣ B*k then H.charge p (z p) else 1

theorem amount_pos (B k : ℕ) (z : Z.Tuple) : 0 < H.amount B k z := by
  refine prod_pos fun p _ ↦ ?_
  split
  · exact H.pos _ _
  · exact one_pos

theorem valid_iff (hq : Z.q = B * k ^ 3 * d ^ 2) (hk : 0 < k) (hd : μ d ≠ 0)
    (hK : 0 < K) (z : Z.Tuple)
    (hp : ∀ p : Z.U, H.primitive p (z p))
    (he : ∀ p : Z.U, p.val.val ∣ B*k →
      (H.exactAt p (z p) ↔ K.factorization p.val.val = k.factorization p.val.val))
    (hs : ∀ p : Z.U, p.val.val ∣ d → (H.deep p (z p) ↔ 1 ≤ K.factorization p.val.val)) :
    H.valid B k d z ↔ accepts B K k d := by
  rw [accepts_iff hK hk, squarefree_dvd (moebius_ne_zero_iff_squarefree.mp hd) hK]
  constructor
  · rintro ⟨hc, hl⟩
    refine ⟨hc, ?_, ?_⟩
    · intro p hprime hpb
      let u : Z.U := ⟨⟨p,hprime⟩, Modulus.include_primes hq ⟨p,hprime⟩ (.inl hpb)⟩
      exact (he u hpb).mp ((hl u).2.1 hpb)
    · intro p hprime hpd
      let u : Z.U := ⟨⟨p,hprime⟩, Modulus.include_primes hq ⟨p,hprime⟩ (.inr hpd)⟩
      exact (hs u hpd).mp ((hl u).2.2 hpd)
  · rintro ⟨hc, h1, h2⟩
    exact ⟨hc, fun p ↦ ⟨hp p, fun hh ↦ (he p hh).mpr (h1 _ p.val.property hh),
      fun hh ↦ (hs p hh).mpr (h2 _ p.val.property hh)⟩⟩

end Predicates

end BeyondBox.FieldParameters
