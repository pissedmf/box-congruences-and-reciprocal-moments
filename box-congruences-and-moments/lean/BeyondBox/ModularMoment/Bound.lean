module

public import BeyondBox.ModularMoment.Tiles

/-!
# From the square estimate to arbitrary real endpoints
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.ModularMoment.Pair

open Hyperbola
open scoped Topology

variable {a c : ℤ} {q H : ℕ} {ρ e D X Y : ℝ}

structure Approx (D e X x : ℝ) : Prop where
  base : 0 ≤ X
  top : X ≤ D
  lo : 0 ≤ x
  hi : x ≤ 2*D
  err : |x-X| ≤ e*D

theorem corners {x y : ℝ} (hx : Approx D e X x) (hy : Approx D e Y y) :
    |x*y - X*Y| ≤ 3*e*D^2 := by
  have hn := hx.base.trans hx.top
  have he := (abs_nonneg _).trans hx.err
  rw [show x*y-X*Y = (x-X)*y + X*(y-Y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg hy.lo,abs_of_nonneg hx.base]
  exact (add_le_add (mul_le_mul hx.err hy.hi hy.lo he)
    (mul_le_mul hx.top hy.err (abs_nonneg _) hn)).trans_eq (by ring)

theorem grid_error {x y : ℕ} (hx : Approx D e X x) (hy : Approx D e Y y)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/q) (he : 0 ≤ e)
    (h : Relative a c q ρ e 0 0 x y) :
    |Hyperbola.count a c q 0 x 0 y - X*Y*ρ| ≤ 7*e*D^2/q := by
  rw [← base_rect]
  refine (abs_sub_le _ ((x:ℝ)*y*ρ) _).trans ((add_le_add h (show _ ≤ 3*e*D^2/q from ?_)).trans ?_)
  · rw [← sub_mul,abs_mul,abs_of_nonneg hr]
    exact (mul_le_mul (corners hx hy) hr' hr
      (by positivity)).trans_eq (show 3*e*D^2*(1/q) = 3*e*D^2/q by ring)
  · have hd := hx.base.trans hx.top
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have hp := mul_le_mul hx.hi hy.hi hy.lo (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hp he]

theorem bracket (hh : 0 < H) (hx : 0 ≤ X) (ht : X ≤ D)
    (he : e ≤ 1) (hH : (H:ℝ) ≤ e*D) :
    ∃ r : ℕ, ((r*H:ℕ):ℝ) ≤ X ∧ X ≤ (((r+1)*H:ℕ):ℝ) ∧
      Approx D e X (r*H:ℕ) ∧ Approx D e X ((r+1)*H:ℕ) := by
  let r := ⌊X/H⌋₊
  have hp : (0:ℝ) < H := Nat.cast_pos.mpr hh
  have hi : (r:ℝ)*H ≤ X := (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hj : X < ((r:ℝ)+1)*H := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have hs := mul_le_mul_of_nonneg_right he (hx.trans ht)
  refine ⟨r,?_,?_,⟨hx,ht,by positivity,?_,?_⟩,⟨hx,ht,by positivity,?_,?_⟩⟩
  all_goals push_cast
  all_goals first | rw [abs_le]; constructor <;> linarith | linarith

theorem anchored_mono {x y : ℝ} (hx' : X ≤ x) (hy' : Y ≤ y) :
    Hyperbola.count a c q 0 X 0 Y ≤ Hyperbola.count a c q 0 x 0 y := by
  refine Nat.cast_le.mpr (card_le_card ?_)
  rintro ⟨i,j⟩ ht
  simp only [Hyperbola.box,domain,strip,mem_filter,mem_product,mem_Ioc] at ht ⊢
  exact ⟨⟨⟨ht.1.1.1,ht.1.1.2.trans (Nat.floor_mono hx')⟩,
    ⟨ht.1.2.1,ht.1.2.2.trans (Nat.floor_mono hy')⟩⟩,ht.2⟩

theorem rectangle_error (hh : 0 < H) (hx : 0 ≤ X) (hX : X ≤ D) (hy : 0 ≤ Y) (hY : Y ≤ D)
    (he : 0 ≤ e) (he' : e ≤ 1) (hH : (H:ℝ) ≤ e*D)
    (hr : 0 ≤ ρ) (hr' : ρ ≤ 1/q)
    (h : ∀ u v, Relative a c q ρ e u v H H) :
    |Hyperbola.count a c q 0 X 0 Y - X*Y*ρ| ≤ 7*e*D^2/q := by
  obtain ⟨r,h₁,h₂,h₃,h₄⟩ := bracket hh hx hX he' hH
  obtain ⟨s,h₅,h₆,h₇,h₈⟩ := bracket hh hy hY he' hH
  exact abs_le.mpr ⟨(abs_le.mp (grid_error h₃ h₇ hr hr' he (tile_grid h r s))).1.trans
    (sub_le_sub (anchored_mono h₁ h₅) le_rfl),
    (sub_le_sub (anchored_mono h₂ h₆) le_rfl).trans
      (abs_le.mp (grid_error h₄ h₈ hr hr' he (tile_grid h (r+1) (s+1)))).2⟩

end BeyondBox.ModularMoment.Pair
