module

public import BeyondBox.Series.Recurrence
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section

section

/-!
# Finite real orders and their closed valuation filtrations
-/

open BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.CurveValuation

/-- The value at zero is a dummy. All comparison statements on nonzero
elements use the additive convention. -/
structure Value (F : Type) [Field F] where
  v : F → ℝ
  zero : v 0 = 0
  mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → v (x*y) = v x + v y
  add : ∀ {x y}, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (v x) (v y) ≤ v (x+y)

namespace Value

variable {F : Type} [Field F] (D : Value F) {x y : F} {a b : ℝ}

theorem one : D.v 1 = 0 := by
  have h := D.mul (x := 1) (y := 1) one_ne_zero one_ne_zero
  rw [one_mul] at h
  linarith

theorem inv (x : F) : D.v x⁻¹ = -D.v x := by
  by_cases hx : x = 0
  · rw [hx,inv_zero,D.zero,neg_zero]
  have h := D.mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx,D.one] at h
  linarith

theorem neg (x : F) : D.v (-x) = D.v x := by
  by_cases hx : x = 0
  · rw [hx,neg_zero]
  have h := D.mul (neg_ne_zero.mpr hx) (neg_ne_zero.mpr hx)
  rw [neg_mul_neg,D.mul hx hx] at h
  linarith

theorem div (hx : x ≠ 0) (hy : y ≠ 0) :
    D.v (x/y) = D.v x - D.v y := by
  rw [div_eq_mul_inv,D.mul hx (inv_ne_zero hy),D.inv,sub_eq_add_neg]

theorem pow (hx : x ≠ 0) (n : ℕ) : D.v (x^n) = n * D.v x := by
  induction n with
  | zero => rw [pow_zero,D.one,Nat.cast_zero,zero_mul]
  | succ n ih => rw [pow_succ,D.mul (pow_ne_zero _ hx) hx,ih,Nat.cast_succ,add_mul,one_mul]

def high (x : F) (a : ℝ) := x ≠ 0 → a ≤ D.v x

theorem plus (hx : D.high x a) (hy : D.high y a) : D.high (x+y) a := by
  by_cases hx' : x = 0
  · rwa [hx',zero_add]
  by_cases hy' : y = 0
  · rwa [hy',add_zero]
  exact fun h => (le_min (hx hx') (hy hy')).trans (D.add hx' hy' h)

theorem times (hx : D.high x a) (hy : D.high y b) : D.high (x*y) (a+b) := by
  intro h
  obtain ⟨hx',hy'⟩ := mul_ne_zero_iff.mp h
  rw [D.mul hx' hy']
  exact add_le_add (hx hx') (hy hy')

def integral : ValuationSubring F where
  carrier := {x | D.high x 0}
  zero_mem' := fun h => (h rfl).elim
  one_mem' := fun _ => D.one.ge
  add_mem' h g := D.plus h g
  mul_mem' h g := show D.high _ 0 from by simpa only [add_zero] using D.times h g
  neg_mem' := by
    intro x hx hn
    rw [D.neg]
    exact hx (neg_ne_zero.mp hn)
  mem_or_inv_mem' x := (le_total 0 (D.v x)).imp (fun h _ => h)
    (fun h _ => by rw [D.inv]; exact neg_nonneg.mpr h)

def scale : Scale F where
  high := D.high
  zero _ h := (h rfl).elim
  integer z := intCast_mem D.integral z
  lower h hs hx := hs.trans (h hx)
  add h g := D.plus h g
  mul h g := D.times h g
  ring := D.integral
  integral _ := Iff.rfl
  root x n r hn h hx := by
    have he := h (pow_ne_zero _ hx)
    rw [D.pow hx] at he
    exact le_of_mul_le_mul_left he (Nat.cast_pos.mpr hn)
  strict _ hr h := hr.not_ge ((h one_ne_zero).trans_eq D.one)
  dual := by
    intro x r h
    unfold high at h
    push Not at h
    exact ⟨D.v x,h.2,fun _ => (D.inv x).ge⟩
  closed := by
    intro x r h hx
    by_contra! hlt
    obtain ⟨t,ht,ht'⟩ := exists_between hlt
    exact ht.not_ge (h t ht' hx)

theorem exact (hx : x ≠ 0) : D.scale.Exact x (D.v x) :=
  ⟨hx,fun _ => le_rfl,fun _ => (D.inv x).ge⟩

theorem real : Series.RealOrders D.scale := fun _ hx => ⟨_,D.exact hx⟩

theorem level (hx : x ≠ 0) : D.scale.high x a ↔ a ≤ D.v x := (D.exact hx).iff

end Value

end BeyondBox.CurveValuation

end

section

/-!
# Reading a real order from the contact valuation
-/

open BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F : Type} [Field F] {D : Scale F}

theorem equal_values {x : F} {r s : ℝ} (h : D.Exact x r) (g : D.Exact x s) :
    r = s := le_antisymm (g.bound h.high) (h.bound g.high)

def real_value (h : Series.RealOrders D) (x : F) :=
  if hx : x ≠ 0 then (h x hx).choose else 0

theorem realized (h : Series.RealOrders D) {x : F} (hx : x ≠ 0) :
    D.Exact x (real_value h x) := by
  rw [real_value,dite_eq_left hx]
  exact (h x hx).choose_spec

def ofScale (h : Series.RealOrders D) : Value F where
  v := real_value h
  zero := by simp [real_value]
  mul hx hy := equal_values (realized h (mul_ne_zero hx hy))
    ((realized h hx).mul (realized h hy))
  add hx hy hs := (realized h hs).bound
    (D.add (D.lower (realized h hx).high (min_le_left _ _))
      (D.lower (realized h hy).high (min_le_right _ _)))

theorem level (h : Series.RealOrders D) {x : F} {r : ℝ} :
    D.high x r ↔ (ofScale h).high x r := by
  by_cases hx : x = 0
  · rw [hx]
    exact iff_of_true (D.zero _) (fun hn => (hn rfl).elim)
  rw [(realized h hx).iff]
  exact ⟨fun hg _ => hg,fun hg => hg hx⟩

namespace Value

variable {L : Type} [Field L] (v : Value F)

def restrict (φ : L →+* F) : Value L where
  v x := v.v (φ x)
  zero := by rw [map_zero,v.zero]
  mul hx hy := by
    rw [map_mul]
    exact v.mul ((map_ne_zero_iff _ φ.injective).mpr hx) ((map_ne_zero_iff _ φ.injective).mpr hy)
  add hx hy hs := by
    have he := (map_ne_zero_iff _ φ.injective).mpr hs
    rw [map_add] at he ⊢
    exact v.add ((map_ne_zero_iff _ φ.injective).mpr hx)
      ((map_ne_zero_iff _ φ.injective).mpr hy) he

theorem high_restrict (φ : L →+* F) {x : L} {r : ℝ} :
    (v.restrict φ).high x r ↔ v.high (φ x) r := by
  unfold high
  rw [map_ne_zero_iff _ φ.injective]
  rfl

end Value

end BeyondBox.CurveValuation

end
