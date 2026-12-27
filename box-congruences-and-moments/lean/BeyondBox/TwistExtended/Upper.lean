module

public import BeyondBox.TwistLong.Presentation

/-!
# The all-cutoff upper bound from binary radical density
-/

@[expose] public section

noncomputable section

open Filter Asymptotics OAI.NumberTheory.Vojta
open scoped Classical

namespace BeyondBox.TwistExtended

open BeyondBox.TwistAsymptotic Finset

open GranvilleTwists RadicalBound

variable {A B : ℤ}

private theorem value_eq (p : Parameter A B) :
    rawQ A B p.val.2 = (parameterValue p:ℤ) := by
  rw [parameterValue,parameterSquare,Nat.cast_mul,Nat.cast_pow]
  exact p.property.2.2.2

def toArg (p : Parameter A B) : TwistLong.Arg A B :=
  ⟨some p.val.2, by
    rw [TwistLong.binary_at,value_eq p]
    exact_mod_cast (parameter_pos p).ne'⟩

theorem arg_height (p : Parameter A B) : rHeight (toArg p) = parameterHeight p := by
  simp [rHeight,toArg,parameterHeight,naive]

theorem arg_value (p : Parameter A B) :
    (rValue (TwistLong.polynomial A B) 4 (toArg p)).natAbs = parameterValue p := by
  change (binary _ _ (some p.val.2)).natAbs = _
  rw [TwistLong.binary_at,value_eq p,Int.natAbs_natCast]

theorem toArg_injective : Function.Injective (toArg (A:=A) (B:=B)) := by
  intro p q he
  have hx : p.val.2 = q.val.2 := Option.some.inj (congrArg Subtype.val he)
  have hv : parameterValue p = parameterValue q := by rw [← arg_value,he,arg_value]
  unfold parameterValue parameterSquare at hv
  rw [← hx] at hv
  exact Subtype.ext (Prod.ext (Nat.eq_of_mul_eq_mul_right (pow_pos p.property.2.2.1 _) hv) hx)

theorem parameter_density (hd : 4*A^3+27*B^2 ≠ 0) (P : TwistLong.Presentation A B)
    (v : TruncatedHeightInequality) :
    Density (parameterHeight (A := A) (B := B)) parameterValue 4 2 := by
  have hh := ((TwistLong.models hd P).estimates (rGrowth _ (TwistLong.padded A B)) v).2
  intro ε he
  obtain ⟨C,hc,h⟩ := hh ε he
  refine ⟨C,hc,?_⟩
  intro a b ha hb S hs
  rw [← card_image_of_injective S toArg_injective]
  apply h a b ha hb
  intro y hy
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
  simpa only [score,arg_height,arg_value] using hs p hp

theorem actual_upper (hd : 4*A^3+27*B^2 ≠ 0) (P : TwistLong.Presentation A B)
    (v : TruncatedHeightInequality) {α ε : ℝ} (ha : 0 < α) (he : 0 < ε) :
    countN A B α =O[atTop] fun X => X ^ (1 / 2 + ε) :=
  canonical_upper hd ha (parameter_density hd P v) he

end BeyondBox.TwistExtended
