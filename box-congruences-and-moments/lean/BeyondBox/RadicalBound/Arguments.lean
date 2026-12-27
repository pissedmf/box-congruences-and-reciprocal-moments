module

public import BeyondBox.RadicalBound.Coordinates
public import BeyondBox.GranvilleTwists.Arguments
public import Mathlib.RingTheory.Int.Basic

/-!
# The growth estimate at the two arithmetic parametrizations
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open GranvilleTwists

/-- Integral arguments are represented by affine pairs. -/
def iRep {f : Polynomial ℤ} (x : IArg f) : Pair := Pair.affine x.val

theorem iRep_injective (f : Polynomial ℤ) : Function.Injective (iRep (f := f)) :=
  fun _ _ h => Subtype.ext (congrArg Pair.a h)

theorem iRep_primitive {f : Polynomial ℤ} (x : IArg f) :
    IsCoprime (iRep x).a (iRep x).b :=
  ⟨0, 1, by simp [iRep, Pair.affine]⟩

theorem iRep_height {f : Polynomial ℤ} (x : IArg f) : (iRep x).height = iHeight x := by
  rw [iRep, Pair.height_affine, iHeight, Pair.abs_cast]

theorem iRep_value {f : Polynomial ℤ} (x : IArg f) :
    Pair.value (Pair.coefficients f.natDegree f) (iRep x) = iValue f x :=
  Pair.eval_affine (f := f) (le_refl f.natDegree) x.val

def iGrowth (f : Polynomial ℤ) :
    Growth iHeight (fun x => (iValue f x).natAbs) f.natDegree := by
  have h := Pair.growth (iRep (f := f)) (Pair.coefficients f.natDegree f) iRep_primitive
    (fun x => by rw [iRep_value]; exact x.property)
  simpa only [iRep_height, iRep_value] using h

/-- Positive denominators on the affine chart, and the single
representative $(1,0)$ at infinity. -/
def representative : Option ℚ → Pair
  | none => ⟨1, 0⟩
  | some q => ⟨q.num, q.den⟩

theorem representative_slope (q : ℚ) : (representative (some q)).slope = q := by
  simp only [Pair.slope, representative, Int.cast_natCast, q.num_div_den]

theorem representative_injective : Function.Injective representative := by
  rintro (_ | x) (_ | y) he
  · rfl
  · have hb : (y.den : ℤ) = 0 := (congrArg Pair.b he).symm
    exact (y.den_nz (by exact_mod_cast hb)).elim
  · have hb : (x.den : ℤ) = 0 := congrArg Pair.b he
    exact (x.den_nz (by exact_mod_cast hb)).elim
  · have hs := congrArg Pair.slope he
    rw [representative_slope, representative_slope] at hs
    exact congrArg some hs

theorem representative_primitive (x : Option ℚ) :
    IsCoprime (representative x).a (representative x).b := by
  cases x with
  | none => exact ⟨1, 0, by simp [representative]⟩
  | some q =>
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa only [representative, Int.natAbs_natCast] using q.reduced

/-- The upper coefficient alone survives on the added direction. -/
theorem value_infinity (f : Polynomial ℤ) (n : ℕ) :
    Pair.value (Pair.coefficients n f) (representative none) = f.coeff n := by
  rw [Pair.value, sum_eq_single (Fin.last n)]
  · simp [Pair.coefficients, representative]
  · intro i _ hi
    have hi' : (i : ℕ) ≠ n := fun h => hi (Fin.ext h)
    have hne : n - (i : ℕ) ≠ 0 := by omega
    simp [representative, zero_pow hne]
  · simp

theorem representative_value (f : Polynomial ℤ) {n : ℕ} (hn : f.natDegree ≤ n)
    (x : Option ℚ) : Pair.value (Pair.coefficients n f) (representative x) = binary f n x := by
  cases x with
  | none => exact value_infinity f n
  | some q =>
    have hb : (representative (some q)).b ≠ 0 := by
      change (q.den : ℤ) ≠ 0
      exact_mod_cast q.den_nz
    apply Int.cast_injective (α := ℚ)
    rw [Pair.eval_binary hn _ hb, representative_slope, binary_eval f hn,
      Polynomial.eval_map, mul_comm]
    simp only [representative, Int.cast_natCast]

def rRep {f : Polynomial ℤ} {n : ℕ} (x : RArg f n) : Pair := representative x.val

theorem rRep_injective (f : Polynomial ℤ) (n : ℕ) :
    Function.Injective (rRep (f := f) (n := n)) :=
  fun _ _ h => Subtype.ext (representative_injective h)

theorem rRep_primitive {f : Polynomial ℤ} {n : ℕ} (x : RArg f n) :
    IsCoprime (rRep x).a (rRep x).b := representative_primitive x.val

theorem rRep_height {f : Polynomial ℤ} {n : ℕ} (x : RArg f n) :
    (rRep x).height = rHeight x := by
  rcases x with ⟨_ | q, hx⟩
  · simp [rRep, rHeight, Pair.height, representative]
  · simp [rRep, rHeight, Pair.height, representative]

theorem rRep_value {f : Polynomial ℤ} {n : ℕ} (hn : f.natDegree ≤ n) (x : RArg f n) :
    Pair.value (Pair.coefficients n f) (rRep x) = rValue f n x :=
  representative_value f hn x.val

def rGrowth (f : Polynomial ℤ) {n : ℕ} (hn : f.natDegree ≤ n) :
    Growth rHeight (fun x => (rValue f n x).natAbs) n := by
  have h := Pair.growth (rRep (f := f) (n := n)) (Pair.coefficients n f) rRep_primitive
    (fun x => by rw [rRep_value hn]; exact x.property)
  simpa only [rRep_height, rRep_value hn] using h

end BeyondBox.RadicalBound
