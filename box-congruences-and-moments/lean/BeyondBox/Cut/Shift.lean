module

public import BeyondBox.Cut.Short

/-!
# Disjoint shifts of the shortened box

The shift step is allowed to have either sign in every digit. A common
offset keeps all the translates inside the doubled box without changing
the direction of their affine flat.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.Cut

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup W]
  {h g : Widths ι} {k : ℕ} {w : ι → ℤ} {j : ι}

def base (k : ℕ) (w : ι → ℤ) (i : ι) : ℤ := max (-(k : ℤ) * w i) 0

def shift (k : ℕ) (w : ι → ℤ) (z : (ι → ℤ) × ℕ) :=
  z.1 + (base k w + z.2 • w)

omit [Fintype ι] [DecidableEq ι] in
theorem base_bounds {r : ℕ} (hr : r < k) (i : ι) :
    0 ≤ base k w i + (r • w) i ∧ base k w i + (r • w) i ≤ (k : ℤ) * |w i| := by
  have hr' : (r : ℤ) ≤ k := by exact_mod_cast hr.le
  rw [base, Pi.smul_apply, nsmul_eq_mul, neg_mul]
  rcases le_total 0 (w i) with hp | hp
  · have hk := mul_nonneg (Int.natCast_nonneg k) hp
    rw [max_eq_right (neg_nonpos.mpr hk), abs_of_nonneg hp, zero_add]
    exact ⟨mul_nonneg (by positivity) hp, mul_le_mul_of_nonneg_right hr' hp⟩
  · have hk := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k) hp
    have hq := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg r) hp
    rw [max_eq_left (neg_nonneg.mpr hk), abs_of_nonpos hp, mul_neg]
    have := mul_le_mul_of_nonpos_right hr' hp
    omega

theorem shift_mem (hw : Short h k w)
    {x : ι → ℤ} (hx : x ∈ h.grid) {r : ℕ} (hr : r < k) :
    shift k w (x,r) ∈ h.double.grid := by
  apply h.mem_double.mpr
  intro i
  have := base_bounds (w := w) hr i
  have := (h.mem_grid _).mp hx i
  have := hw i
  change 0 ≤ x i + (base k w i + (r • w) i) ∧
    x i + (base k w i + (r • w) i) < 2 * h.side i
  omega

theorem shift_inj (hj : (g.side j : ℤ) = |w j|) {x y : ι → ℤ}
    (hx : x ∈ g.grid) (hy : y ∈ g.grid) {r s : ℕ}
    (e : shift k w (x,r) = shift k w (y,s)) : (x,r) = (y,s) := by
  have he : x j - y j = ((s : ℤ)-r) * w j := by
    have heq := congrFun e j
    simp only [shift, Pi.add_apply, Pi.smul_apply] at heq
    simp only [nsmul_eq_mul] at heq
    rw [sub_mul]
    linarith
  have hs : r = s := by
    by_contra hn
    have hz : (1 : ℤ) ≤ |(s : ℤ)-r| := by
      have hp := abs_pos.mpr (show (s : ℤ)-r ≠ 0 by omega)
      omega
    have hu : |x j - y j| < |w j| := by
      have := (g.mem_grid _).mp hx j
      have := (g.mem_grid _).mp hy j
      rw [abs_lt]
      omega
    rw [he, abs_mul] at hu
    exact hu.not_ge (le_mul_of_one_le_left (abs_nonneg _) hz)
  subst s
  exact Prod.ext (add_right_cancel e) rfl

variable [Finite W] (a : (ι → ℤ) →+ W) (t : ℝ)

theorem shift_density (hw : Short h k w) (hj : (g.side j : ℤ) = |w j|)
    (hs : g.grid ⊆ h.grid) (T : AddSubgroup W) (ha : a w ∈ T) :
    (k : ℝ) * density g a t T ≤ overhead (Fintype.card ι) * phi h.grid a t := by
  obtain ⟨b,hb⟩ := density_at g a t T
  have hc : (slice g.grid a T b ×ˢ range k).card ≤
      (slice h.double.grid a T (b + a (base k w))).card := by
    apply card_le_card_of_injOn (shift k w)
    · rintro ⟨x,r⟩ hz
      obtain ⟨hx,hr⟩ := mem_product.mp hz
      obtain ⟨hx,ha'⟩ := mem_slice.mp hx
      refine mem_slice.mpr ⟨shift_mem hw (hs hx) (mem_range.mp hr), ?_⟩
      change a (x + (base k w + r • w)) - (b + a (base k w)) ∈ T
      rw [map_add, map_add, map_nsmul, add_sub_add_comm, add_sub_cancel_left]
      exact T.add_mem ha' (T.nsmul_mem ha _)
    · rintro ⟨x,r⟩ hz ⟨y,s⟩ hz' e
      exact shift_inj hj (mem_slice.mp (mem_product.mp hz).1).1
        (mem_slice.mp (mem_product.mp hz').1).1 e
  rw [card_product, card_range] at hc
  have hs' := (Nat.cast_le (α := ℝ) |>.mpr hc).trans (double_bound h a T _ t)
  rw [Nat.cast_mul, hb, mul_comm _ (k : ℝ), ← mul_assoc, ← mul_assoc] at hs'
  exact le_of_mul_le_mul_right hs' (Lattice.charge_pos _ _)

end BeyondBox.Cut
