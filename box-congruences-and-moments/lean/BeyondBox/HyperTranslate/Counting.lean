module

public import BeyondBox.HyperTranslate.Growth
public import BeyondBox.HyperCompletion.Base

/-!
# Coordinates, periodicity and monotonicity of the translated count
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Size (segmentN)
open Pairs.Hyperbola HyperCompletion

variable {q U H K x y : ℕ}

theorem strip_shift (x H : ℕ) : strip x (x+(H:ℝ)) = (segmentN H).image (x + ·) := by
  ext i
  rw [strip, ← Nat.cast_add, Nat.floor_natCast, Nat.floor_natCast, mem_Ioc, mem_image]
  simp only [segmentN, mem_Icc]
  constructor
  · exact fun h => ⟨i-x, by omega, by omega⟩
  · rintro ⟨j, hj, rfl⟩
    omega

theorem count_eq (a r : ℤ) (q U H x y : ℕ) :
    count a r q x (x+(U:ℝ)) y (y+(H:ℝ)) =
      ∑ u ∈ segmentN U, ∑ v ∈ segmentN H,
        if (a : ZMod q) * (x + (u:ZMod q)) * (y + (v:ZMod q)) = (r : ZMod q)
        then (1 : ℝ) else 0 := by
  rw [Pairs.Hyperbola.count, box, domain, ← sum_boole, sum_product, strip_shift, strip_shift,
    sum_image (add_right_injective x).injOn]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_image (add_right_injective y).injOn]
  refine sum_congr rfl fun v _ => ?_
  simp only [Pairs.Hyperbola.congr, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
    Int.cast_mul, Int.cast_add, Int.cast_natCast, Nat.cast_add, sub_eq_zero]

def zCount (a : ℤ) (U H K : ℕ) (x y : ZMod q) : ℝ :=
  ∑ r ∈ segmentN K, ∑ u ∈ segmentN U, ∑ v ∈ segmentN H,
    if (a : ZMod q) * (x + u) * (y + v) = (r : ZMod q) then (1 : ℝ) else 0

theorem rectSum_eq (a : ℤ) (q U H K x y : ℕ) :
    rectSum a q U H K x y = zCount a U H K (x:ZMod q) y := by
  simp only [rectSum, count_eq, Int.cast_natCast, zCount]

theorem delta_eq_disc (a : ℤ) (q H K x y : ℕ) :
    delta a q H H K x y = disc a H K (x:ZMod q) y := by
  rw [delta, rectSum_eq, disc, mass, sq]
  rfl

theorem delta_periodic (a : ℤ) (q U H K x y : ℕ) :
    delta a q U H K (x%q) (y%q) = delta a q U H K x y := by
  simp only [delta, rectSum_eq, ZMod.natCast_mod]

theorem sum_shift_le {s t : ℕ} {i : ℕ} (h : i + s ≤ t) (f : ℕ → ℝ) (hf : ∀ u, 0 ≤ f u) :
    (∑ u ∈ segmentN s, f (i+u)) ≤ ∑ u ∈ segmentN t, f u := by
  rw [← sum_image (add_right_injective i).injOn]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ => hf u)
  rintro z hz
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hz
  simp only [segmentN, mem_Icc] at hv ⊢
  omega

/-- Containment can be checked with offsets in the two cyclic coordinates,
even when one of the larger intervals wraps around the origin. -/
theorem rectSum_mono (a : ℤ) {V J z w i j : ℕ}
    (hx : (x:ZMod q) = z + (i:ZMod q)) (hy : (y:ZMod q) = w + (j:ZMod q))
    (hu : i + U ≤ V) (hh : j + H ≤ J) :
    rectSum a q U H K x y ≤ rectSum a q V J K z w := by
  rw [rectSum_eq, rectSum_eq, hx, hy]
  unfold zCount
  refine sum_le_sum fun r _ => ?_
  let f (u v : ℕ) : ℝ := if (a:ZMod q) * (z+(u:ZMod q)) * (w+(v:ZMod q)) =
      (r:ZMod q) then 1 else 0
  have hf (u v : ℕ) : 0 ≤ f u v := by unfold f; split <;> norm_num
  refine le_trans ?_ (sum_shift_le hu (fun u => ∑ v ∈ segmentN J, f u v)
    (fun u => sum_nonneg fun v _ => hf u v))
  refine sum_le_sum fun u _ => ?_
  simpa only [f, Nat.cast_add, ← add_assoc] using sum_shift_le hh (f (i+u)) (hf (i+u))



variable {z w e d : ℕ} {s : Bool} {t : ℝ} {a : ℤ}

def stepPoint (s : Bool) (x i : ℕ) : ZMod q :=
  if s then x - (i:ZMod q) else x + (i:ZMod q)

def nearby (q x d : ℕ) (s : Bool) : Finset ℕ :=
  (range (d+1)).image fun i => (stepPoint (q := q) s x i).val

def fromStart (q x z d : ℕ) (s : Bool) : Prop :=
  ∃ i ≤ d, (z:ZMod q) = stepPoint s x i

theorem fromStart.self (q x d : ℕ) (s : Bool) : fromStart q x x d s := by
  exact ⟨0, Nat.zero_le _, by cases s <;> simp [stepPoint]⟩

theorem mem_nearby [NeZero q] (h : z ∈ nearby q x d s) :
    fromStart q x z d s := by
  obtain ⟨i, hi, rfl⟩ := mem_image.mp h
  exact ⟨i, Nat.le_of_lt_succ (mem_range.mp hi), ZMod.natCast_zmod_val _⟩

theorem nearby_subset [NeZero q] (x d : ℕ) (s : Bool) :
    nearby q x d s ⊆ range q := by
  intro z hz
  obtain ⟨i, _, rfl⟩ := mem_image.mp hz
  exact mem_range.mpr (ZMod.val_lt _)

theorem nearby_card (hd : d < q) (x : ℕ) (s : Bool) :
    (nearby q x d s).card = d+1 := by
  have : NeZero q := ⟨by omega⟩
  rw [nearby, card_image_of_injOn, card_range]
  intro i hi j hj hij
  have h := congrArg (fun r : ℕ => (r : ZMod q)) hij
  simp only [ZMod.natCast_zmod_val] at h
  have hc : (i:ZMod q) = j := by
    cases s <;> simpa [stepPoint] using h
  have hi' : i < q := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hi)) hd
  have hj' : j < q := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp hj)) hd
  simpa only [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] using congrArg ZMod.val hc

theorem mass_shift_upper (he : (e:ℝ) ≤ t*U) (hd : (d:ℝ) ≤ t*H)
    (ht : t ≤ 1) (q : ℕ) :
    mass q (U+e) (H+d) ≤ (1+3*t)*mass q U H := by
  unfold mass
  rw [← mul_div_assoc, Nat.cast_add, Nat.cast_add]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h₀ := (Nat.cast_nonneg (α := ℝ) e).trans he
  calc
    _ ≤ (U+t*U) * (H+t*H : ℝ) :=
      mul_le_mul (by gcongr) (by gcongr) (by positivity) (by positivity)
    _ ≤ _ := by
      have h₁ : 0 ≤ (1-t)*(t*U)*H := by have := sub_nonneg.mpr ht; positivity
      linarith

theorem mass_shift_lower (he : (e:ℝ) ≤ t*U) (hd : (d:ℝ) ≤ t*H)
    (ht : t ≤ 1) (q : ℕ) :
    (1-3*t)*mass q U H ≤ mass q (U-e) (H-d) := by
  have he' : e ≤ U := by exact_mod_cast he.trans (mul_le_of_le_one_left (by positivity) ht)
  have hd' : d ≤ H := by exact_mod_cast hd.trans (mul_le_of_le_one_left (by positivity) ht)
  unfold mass
  rw [← mul_div_assoc, Nat.cast_sub he', Nat.cast_sub hd']
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have h₀ := (Nat.cast_nonneg (α := ℝ) e).trans he
  linarith [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α:=ℝ) H),
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) U),
    mul_nonneg h₀ (Nat.cast_nonneg (α:=ℝ) H), mul_nonneg (Nat.cast_nonneg (α:=ℝ) e)
      (Nat.cast_nonneg (α:=ℝ) d)]

theorem mass_nonneg (q U H : ℕ) : 0 ≤ mass q U H := by unfold mass; positivity

theorem mass_shift (he : (e:ℝ) ≤ t*U) (hd : (d:ℝ) ≤ t*H)
    (ht : t ≤ 1) (q : ℕ) (s : Bool) :
    mass q (shiftLen s U e) (shiftLen s H d) ≤ 4*mass q U H := by
  refine le_trans ?_ ((mass_shift_upper he hd ht q).trans
    (mul_le_mul_of_nonneg_right (by linarith) (mass_nonneg _ _ _)))
  unfold mass
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul (Nat.cast_le.mpr (by unfold shiftLen; split <;> omega))
    (Nat.cast_le.mpr (by unfold shiftLen; split <;> omega)) (by positivity) (by positivity)

def excess (s : Bool) (t M D : ℝ) : Prop := if s then 4*t*M < D else D < -(4*t*M)

/-- A large discrepancy propagates in the direction dictated by its sign. -/
theorem nearby_large (he : (e:ℝ) ≤ t*U) (hd : (d:ℝ) ≤ t*H) (ht : t ≤ 1)
    (h : excess s t (mass q U H) (delta a q U H K x y))
    (hx : fromStart q x z e s) (hy : fromStart q y w d s) :
    t * mass q U H ≤ |delta a q (shiftLen s U e) (shiftLen s H d) K z w| := by
  obtain ⟨i, hi, hx'⟩ := hx
  obtain ⟨j, hj, hy'⟩ := hy
  cases s
  · have he' : e ≤ U := by exact_mod_cast he.trans (mul_le_of_le_one_left (by positivity) ht)
    have hd' : d ≤ H := by exact_mod_cast hd.trans (mul_le_of_le_one_left (by positivity) ht)
    simp only [stepPoint, excess, shiftLen, Bool.false_eq_true, ↓reduceIte, delta] at hx' hy' h ⊢
    have hm := div_le_div_of_nonneg_right (rectSum_mono (K:=K) a hx' hy'
      (show i+(U-e) ≤ U by omega) (show j+(H-d) ≤ H by omega)) (Nat.cast_nonneg (α:=ℝ) K)
    refine le_trans ?_ (neg_le_abs _)
    linarith [mass_shift_lower he hd ht q]
  · simp only [stepPoint, excess, shiftLen, ↓reduceIte, delta] at hx' hy' h ⊢
    have hm := div_le_div_of_nonneg_right (rectSum_mono (K:=K) a
      (sub_eq_iff_eq_add.mp hx'.symm) (sub_eq_iff_eq_add.mp hy'.symm)
      (show i+U ≤ U+e by omega) (show j+H ≤ H+d by omega)) (Nat.cast_nonneg (α:=ℝ) K)
    refine le_trans ?_ (le_abs_self _)
    linarith [mass_shift_upper he hd ht q]

end BeyondBox.HyperTranslate
