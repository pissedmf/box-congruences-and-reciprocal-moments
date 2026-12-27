module

public import BeyondBox.HyperCompletion.Base
public import Mathlib.Data.ZMod.Units

/-!
# Embedding of a shorter residue circle into a longer one
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Pairs.Size BeyondBox.Pairs.Targets
open scoped Classical

namespace BeyondBox.HyperCompletion

variable {Q m : ℕ} [NeZero Q] [NeZero m]

/-- Multiply a residue by the index of the subgroup of the larger circle. -/
def expand (_h : Q ∣ m) (x : ZMod Q) : ZMod m :=
  ((m / Q : ℕ) : ZMod m) * x.val

theorem index_pos (h : Q ∣ m) : 0 < m / Q :=
  Nat.div_pos (Nat.le_of_dvd (NeZero.pos _) h) (NeZero.pos _)

theorem val_expand (h : Q ∣ m) (x : ZMod Q) :
    (expand h x).val = m / Q * x.val := by
  rw [expand, ← Nat.cast_mul, ZMod.val_natCast_of_lt]
  exact (Nat.mul_lt_mul_of_pos_left x.val_lt (index_pos h)).trans_eq (Nat.div_mul_cancel h)

theorem expand_injective (h : Q ∣ m) : Function.Injective (expand h) := by
  intro x y hxy
  apply ZMod.val_injective Q
  apply Nat.eq_of_mul_eq_mul_left (index_pos h)
  rw [← val_expand h, ← val_expand h, hxy]

omit [NeZero Q] [NeZero m] in
@[simp] theorem expand_zero (h : Q ∣ m) : expand h 0 = 0 := by simp [expand]

theorem char_expand (h : Q ∣ m) (x : ZMod Q) : char (expand h x) = char x := by
  rw [expand, ← Nat.cast_mul, char, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  conv_rhs => rw [← ZMod.natCast_zmod_val x, char, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  rw [Nat.cast_mul, Nat.cast_div_charZero h]
  congr 1
  have hm : (m : ℂ) ≠ 0 := NeZero.ne _
  have hQ : (Q : ℂ) ≠ 0 := NeZero.ne _
  field_simp

omit [NeZero Q] in
theorem expand_cast (h : Q ∣ m) (x : ZMod m) :
    expand h (ZMod.castHom h (ZMod Q) x) = ((m / Q : ℕ) : ZMod m) * x := by
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective x
  rw [map_natCast, expand, ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div n Q, Nat.cast_add, Nat.cast_mul, mul_add,
    ← mul_assoc, ← Nat.cast_mul (m / Q) Q, Nat.div_mul_cancel h, ZMod.natCast_self, zero_mul, add_zero]

omit [NeZero Q] in
theorem expand_add (h : Q ∣ m) (x y : ZMod Q) :
    expand h (x+y) = expand h x + expand h y := by
  obtain ⟨a, rfl⟩ := ZMod.castHom_surjective h x
  obtain ⟨b, rfl⟩ := ZMod.castHom_surjective h y
  rw [← map_add, expand_cast, expand_cast, expand_cast, mul_add]

omit [NeZero Q] in
theorem expand_sub (h : Q ∣ m) (x y : ZMod Q) :
    expand h (x-y) = expand h x - expand h y := by
  obtain ⟨a, rfl⟩ := ZMod.castHom_surjective h x
  obtain ⟨b, rfl⟩ := ZMod.castHom_surjective h y
  rw [← map_sub, expand_cast, expand_cast, expand_cast, mul_sub]

omit [NeZero Q] in
theorem expand_mul_cast (h : Q ∣ m) (x : ZMod Q) (y : ZMod m) :
    expand h (x * ZMod.castHom h (ZMod Q) y) = expand h x * y := by
  obtain ⟨a, rfl⟩ := ZMod.castHom_surjective h x
  rw [← map_mul, expand_cast, expand_cast, mul_assoc]

theorem char_expand_mul (h : Q ∣ m) (x : ZMod Q) (y : ZMod m) :
    char (expand h x * y) = char (x * ZMod.castHom h (ZMod Q) y) := by
  rw [← expand_mul_cast, char_expand]

theorem gcd_expand_unit (h : Q ∣ m) (b : (ZMod Q)ˣ) :
    Nat.gcd (expand h (b : ZMod Q)).val m = m / Q := by
  rw [val_expand]
  have ht := Nat.gcd_mul_left (m / Q) (b : ZMod Q).val Q
  rw [Nat.div_mul_cancel h, (ZMod.val_coe_unit_coprime b).gcd_eq_one, mul_one] at ht
  exact ht

theorem expand_eq_zero (h : Q ∣ m) (x : ZMod Q) : expand h x = 0 ↔ x = 0 := by
  rw [← (expand_injective h).eq_iff, expand_zero]

theorem expand_image (h : Q ∣ m) (x : ZMod m) :
    (∃ b : ZMod Q, expand h b = x) ↔ m / Q ∣ x.val := by
  constructor
  · rintro ⟨b, rfl⟩
    rw [val_expand]
    exact dvd_mul_right _ _
  rintro ⟨k, hk⟩
  have hk' := x.val_lt
  rw [hk] at hk'
  have hlt : k < Q := by
    by_contra! hle
    have hmul := Nat.mul_le_mul_left (m / Q) hle
    rw [Nat.div_mul_cancel h] at hmul
    exact (not_lt_of_ge hmul) hk'
  exact ⟨k, ZMod.val_injective m (by rw [val_expand, ZMod.val_natCast_of_lt hlt, hk])⟩

variable {q : ℕ}

/-- All conductors other than the constant mode. -/
def conductors (q : ℕ) := q.divisors.erase 1

theorem conductor_dvd (d : ↥(conductors q)) : d.val ∣ q :=
  Nat.dvd_of_mem_divisors (mem_erase.mp d.property).2

theorem conductor_lt (d : ↥(conductors q)) : 1 < d.val :=
  lt_of_le_of_ne (Nat.pos_of_mem_divisors (mem_erase.mp d.property).2)
    (mem_erase.mp d.property).1.symm

instance conductor_neZero (d : ↥(conductors q)) : NeZero d.val :=
  ⟨(zero_lt_one.trans (conductor_lt d)).ne'⟩

/-- A contribution from one denominator, evaluated on reductions of the translations. -/
def part (a : ℤ) (H K : ℕ) (x y : ZMod q) (d : ↥(conductors q)) : ℂ :=
  Dstar q a H K (ZMod.castHom (conductor_dvd d) (ZMod d.val) x)
    (ZMod.castHom (conductor_dvd d) (ZMod d.val) y)

/-- A reduced nonzero Fourier frequency. -/
abbrev Frequency (q : ℕ) := Σ d : ↥(conductors q), (ZMod d.val)ˣ

variable [NeZero q]

def unreduced (f : Frequency q) : ZMod q :=
  expand (conductor_dvd f.1) (f.2 : ZMod f.1.val)

theorem complement {d : ℕ} (hd : d ∣ q) : q / (q / d) = d := by
  have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos hd (NeZero.pos q)).ne'⟩
  apply Nat.eq_of_mul_eq_mul_left (index_pos hd)
  rw [Nat.mul_div_cancel' (Nat.div_dvd_of_dvd hd), Nat.div_mul_cancel hd]

theorem unreduced_nonzero (f : Frequency q) : unreduced f ≠ 0 := by
  have : Fact (1 < f.1.val) := ⟨conductor_lt _⟩
  rw [unreduced, Ne, expand_eq_zero]
  exact f.2.ne_zero

theorem unreduced_conductor (f : Frequency q) :
    q / Nat.gcd (unreduced f).val q = f.1.val := by
  rw [unreduced, gcd_expand_unit, complement (conductor_dvd _)]

theorem unreduced_injective : Function.Injective (unreduced (q := q)) := by
  rintro ⟨d, b⟩ ⟨e, c⟩ he
  have hde : d = e := Subtype.ext (by
    change (Sigma.mk d b : Frequency q).1.val = (Sigma.mk e c : Frequency q).1.val
    rw [← unreduced_conductor, ← unreduced_conductor (Sigma.mk e c), he])
  subst e
  have hbc : b = c := Units.ext ((expand_injective (conductor_dvd d)) he)
  rw [hbc]

theorem unreduced_surjective {t : ZMod q} (ht : t ≠ 0) : ∃ f : Frequency q, unreduced f = t := by
  let r := Nat.gcd t.val q
  have hr : 0 < r := Nat.gcd_pos_of_pos_right _ (NeZero.pos q)
  have hq : r ∣ q := Nat.gcd_dvd_right _ _
  have ht' : r ∣ t.val := Nat.gcd_dvd_left _ _
  have hne : q / r ≠ 1 := by
    intro h
    have hs := Nat.div_mul_cancel hq
    rw [h, one_mul] at hs
    exact (not_le_of_gt t.val_lt) (hs.ge.trans (Nat.le_of_dvd (ZMod.val_pos.mpr ht) ht'))
  let d : ↥(conductors q) := ⟨q/r, mem_erase.mpr ⟨hne,
    Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hq, NeZero.ne q⟩⟩⟩
  have : NeZero d.val := conductor_neZero d
  let b : (ZMod d.val)ˣ := ZMod.unitOfCoprime (t.val/r) (Nat.coprime_div_gcd_div_gcd hr)
  refine ⟨⟨d, b⟩, ?_⟩
  change expand (conductor_dvd d) (b : ZMod d.val) = t
  rw [show (b : ZMod d.val) = (↑(t.val/r) : ZMod d.val) from rfl,
    ← map_natCast (ZMod.castHom (conductor_dvd d) (ZMod d.val)), expand_cast,
    show d.val = q / r from rfl, complement hq, ← Nat.cast_mul, Nat.mul_div_cancel' ht',
    ZMod.natCast_zmod_val]

/-- Regroup the nonconstant characters by their reduced denominator. -/
theorem sum_conductors (f : ZMod q → ℂ) :
    ∑ t ∈ (univ : Finset (ZMod q)).erase 0, f t =
      ∑ d : ↥(conductors q), ∑ b : (ZMod d.val)ˣ,
        f (expand (conductor_dvd d) (b : ZMod d.val)) := by
  calc
    _ = ∑ p : Frequency q, f (unreduced p) := by
      symm
      apply sum_bij (fun p _ => unreduced p)
      · exact fun p _ => mem_erase.mpr ⟨unreduced_nonzero p, mem_univ _⟩
      · exact fun _ _ _ _ e => unreduced_injective e
      · intro t ht
        obtain ⟨p, hp⟩ := unreduced_surjective (mem_erase.mp ht).1
        exact ⟨p, mem_univ _, hp⟩
      · exact fun _ _ => rfl
    _ = _ := Fintype.sum_sigma _

end BeyondBox.HyperCompletion
