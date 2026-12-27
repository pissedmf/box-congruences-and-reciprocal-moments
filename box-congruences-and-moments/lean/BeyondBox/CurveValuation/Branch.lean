module

public import BeyondBox.CurveValuation.Gauss
public import BeyondBox.Discs.Charts
public import Mathlib.Tactic.FieldSimp

@[expose] public section

noncomputable section

section

/-!
# Coordinates on the two charts for finite Gauss discs
-/

open Polynomial BeyondBox.Discs
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F : Type} [Field F]

namespace Value

variable (D : Value F) {a b : F} {r : ℝ}

def order : Order F where
  v := D.v
  neg := D.neg
  add _ _ := D.add

theorem sub_of_lt (h : D.v a < D.v b) (ha : a ≠ 0) : D.v (a-b) = D.v a := by
  by_cases hb : b = 0
  · rw [hb,sub_zero]
  have he : a-b ≠ 0 := sub_ne_zero.mpr (fun h' => h.ne (congrArg D.v h'))
  have hl := D.add ha (neg_ne_zero.mpr hb) (by rwa [← sub_eq_add_neg])
  rw [← sub_eq_add_neg,D.neg,min_eq_left h.le] at hl
  have hu := D.add he hb (by rwa [sub_add_cancel])
  rw [sub_add_cancel] at hu
  exact le_antisymm ((min_le_iff.mp hu).resolve_right h.not_ge) hl

theorem swap (a b : F) : D.v (a-b) = D.v (b-a) := by
  rw [← D.neg,neg_sub]

theorem sub_nn (a b : F) (ha : 0 ≤ D.v a) (hb : 0 ≤ D.v b) :
    0 ≤ D.v (a-b) := by
  by_cases hz : a - b = 0
  · rw [hz,D.zero]
  have he : D.high (a-b) 0 := D.scale.sub (x := a) (y := b) (t := 0) (fun _ => ha) (fun _ => hb)
  exact he hz

theorem common (ha : 0 ≤ D.v a) (hb : 0 ≤ D.v b) :
    D.order.common a b r = if a=b then r else min r (D.v (a-b)) := by
  unfold Order.common
  rw [show D.order.v (a-b) = D.v (a-b) from rfl,max_eq_right (D.sub_nn _ _ ha hb)]

theorem tie (hr : 0 ≤ r) (h : D.order.common a 0 r = r) (b : F) :
    D.order.common a b r = D.order.common 0 b r := by
  have hh := D.order.triangle a 0 b hr
  have ht := D.order.triangle 0 a b hr
  rw [h,min_eq_right (D.order.nn _ _ hr).2] at hh
  rw [D.order.comm 0 a,h,min_eq_right (D.order.nn _ _ hr).2] at ht
  exact le_antisymm ht hh

end Value

structure Point {F : Type} [Field F] (D : Value F) where
  side : Bool
  z : F
  valid : 0 ≤ D.v z
  small : side = true → z ≠ 0 → 0 < D.v z

namespace Point

variable (D : Value F)

def infinity : Point D := ⟨true,0,D.zero.ge,fun _ h => (h rfl).elim⟩

def ofField (a : F) : Point D :=
  if ha : D.v a < 0 then
    ⟨true,a⁻¹,by rw [D.inv]; exact neg_nonneg.mpr ha.le,
      fun _ _ => by rw [D.inv]; exact neg_pos.mpr ha⟩
  else ⟨false,a,le_of_not_gt ha,by simp⟩

theorem side_zero : (ofField D 0).side = false := by simp [ofField,D.zero]

variable {D} (x y : Point D)

def overlap (r : ℝ) := if x.side = y.side then D.order.common x.z y.z r else 0

def loss (r : ℝ) := x.overlap (infinity D) r

def System (r : ℝ) (P : Poly D) :=
  ∀ a : F, P.v (X - C a) = min 0 (D.v a) + x.overlap (ofField D a) r - x.loss r

theorem finite_side (hx : x.side = false) {r : ℝ} (hr : 0 ≤ r) :
    x.System r ((D.gauss r).translate x.z) := by
  intro a
  rw [D.translated]
  have hl : x.loss r = 0 := by simp [loss,overlap,infinity,hx]
  rw [hl,sub_zero]
  by_cases ha : D.v a < 0
  · have hne : x.z ≠ a := fun h => ha.not_ge (h ▸ x.valid)
    have hn : a ≠ 0 := by intro h; rw [h,D.zero] at ha; exact lt_irrefl _ ha
    rw [ite_eq_right hne,D.swap,D.sub_of_lt (ha.trans_le x.valid) hn,min_eq_right (ha.le.trans hr),
      min_eq_right ha.le]
    simp [overlap,hx,ofField,ha]
  rw [min_eq_left (le_of_not_gt ha),zero_add,overlap,ofField,dite_eq_right ha,ite_eq_left hx]
  exact (D.common x.valid (le_of_not_gt ha)).symm

end Point

end BeyondBox.CurveValuation

end

section

/-!
# The reciprocal chart as an ordinary translated Gauss valuation
-/

open Polynomial BeyondBox.Discs
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F : Type} [Field F] {D : Value F}

namespace Value

variable (D : Value F) {r : ℝ}

theorem reciprocal {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) (he : u ≠ v) :
    D.v (u⁻¹ - v⁻¹) = D.v (u-v) - D.v u - D.v v := by
  rw [show u⁻¹ - v⁻¹ = (v-u)/(u*v) by field_simp,D.div (sub_ne_zero.mpr he.symm)
    (mul_ne_zero hu hv),D.mul hu hv,D.swap v u]
  ring

theorem reciprocal_depth {u v : F} (hu : u ≠ 0) (hv : v ≠ 0)
    (he : u ≠ v) (hr : D.v u < r) :
    min (r - 2*D.v u) (D.v (u⁻¹-v⁻¹)) =
      -D.v v + min r (D.v (u-v)) - D.v u := by
  rw [D.reciprocal hu hv he]
  rcases lt_trichotomy (D.v u) (D.v v) with h|h|h
  · rw [D.sub_of_lt h hu,min_eq_right hr.le,min_eq_right (by linarith)]
    ring
  · rw [h]
    by_cases hx : r ≤ D.v (u-v)
    · rw [min_eq_left hx,min_eq_left (by linarith)]
      ring
    rw [min_eq_right (le_of_not_ge hx),min_eq_right (by linarith)]
    ring
  rw [D.swap u v,D.sub_of_lt h hv,min_eq_right (h.trans hr).le,min_eq_right (by linarith)]
  ring

end Value

namespace Point

variable (x : Point D) {r : ℝ}

theorem central (hx : x.side = true) (hr : 0 ≤ r) (hl : x.loss r = r) :
    x.System r (D.gauss (-r)) := by
  intro a
  have he : (D.gauss (-r)).v (X-C a) =
      if a = 0 then -r else min (-r) (D.v a) := by
    rw [sub_eq_add_neg,← map_neg,D.linear,neg_eq_zero,D.neg]
  rw [he,hl]
  by_cases ha : D.v a < 0
  · have hn : a ≠ 0 := by rintro rfl; rw [D.zero] at ha; exact lt_irrefl _ ha
    have ht : D.order.common x.z 0 r = r := by simpa [loss,overlap,hx,infinity] using hl
    rw [ite_eq_right hn,min_eq_right ha.le,overlap,ofField,dite_eq_left ha,ite_eq_left hx]
    change min (-r) (D.v a) = D.v a + D.order.common x.z a⁻¹ r - r
    rw [D.tie hr ht,D.common (D.zero.ge) (by rw [D.inv]; linarith),
      ite_eq_right (Ne.symm (inv_ne_zero hn)),zero_sub,D.neg,D.inv]
    by_cases h : r ≤ -D.v a
    · rw [min_eq_left h,min_eq_right (by linarith)]
      ring
    rw [min_eq_right (le_of_not_ge h),min_eq_left (by linarith)]
    ring
  have hz : x.overlap (ofField D a) r = 0 := by simp [overlap,hx,ofField,ha]
  rw [hz,min_eq_left (le_of_not_gt ha),add_zero,zero_sub,min_eq_left (by linarith)]
  simp

theorem off_center (hx : x.side = true) (hn : x.z ≠ 0) (hd : D.v x.z < r) :
    x.System r ((D.gauss (r - 2*D.v x.z)).translate x.z⁻¹) := by
  intro a
  have hp := x.small hx hn
  have hl : x.loss r = D.v x.z := by
    rw [loss,overlap,ite_eq_left (show x.side = (infinity D).side from hx)]
    change D.order.common x.z 0 r = _
    rw [D.common x.valid D.zero.ge,ite_eq_right hn,sub_zero,min_eq_right hd.le]
  rw [D.translated,hl]
  by_cases ha : D.v a < 0
  · have hn' : a ≠ 0 := by rintro rfl; rw [D.zero] at ha; exact lt_irrefl _ ha
    have hb : 0 ≤ D.v a⁻¹ := by rw [D.inv]; linarith
    rw [min_eq_right ha.le,overlap,ofField,dite_eq_left ha,ite_eq_left hx]
    change _ = D.v a + D.order.common x.z a⁻¹ r - D.v x.z
    rw [D.common x.valid hb]
    by_cases h : x.z = a⁻¹
    · rw [ite_eq_left h,ite_eq_left (by rw [h,inv_inv]),h,D.inv]
      ring
    have he := D.reciprocal_depth hn (inv_ne_zero hn') h hd
    rw [inv_inv,D.inv,neg_neg] at he
    rw [ite_eq_right (fun hh => h (by rw [← hh,inv_inv])),ite_eq_right h]
    exact he
  have ht : D.v x.z⁻¹ < D.v a := by rw [D.inv]; linarith
  have hne : x.z⁻¹ ≠ a := fun hh => ht.ne (congrArg D.v hh)
  have hz : x.overlap (ofField D a) r = 0 := by simp [overlap,hx,ofField,ha]
  rw [ite_eq_right hne,D.sub_of_lt ht (inv_ne_zero hn),D.inv,min_eq_right (by linarith),
    hz,min_eq_left (le_of_not_gt ha),add_zero,zero_sub]

theorem exists_system (hr : 0 ≤ r) : ∃ P : Poly D, x.System r P := by
  cases hx : x.side with
  | false => exact ⟨_,x.finite_side hx hr⟩
  | true =>
    by_cases hl : x.loss r = r
    · exact ⟨_,x.central hx hr hl⟩
    have ht : D.order.common x.z 0 r ≠ r := by simpa [loss,overlap,hx,infinity] using hl
    rw [D.common x.valid D.zero.ge,sub_zero] at ht
    split at ht
    · contradiction
    next hn => exact ⟨_,x.off_center hx hn (lt_of_not_ge fun hg => ht (min_eq_left hg))⟩

end Point

end BeyondBox.CurveValuation

end
