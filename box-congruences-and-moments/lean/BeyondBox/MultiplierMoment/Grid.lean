module

public import BeyondBox.MultiplierMoment.Functional

/-!
# A common grid and simultaneous control of every subinterval
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment


variable {q M N K H : ℕ} {a : ℤ} {B : ℝ}

def mesh (M H : ℕ) : Finset ℕ :=
  (range (H + 1)).image fun j => min M (j * (M / H + 1))

theorem mesh_card (M H : ℕ) : (mesh M H).card ≤ H + 1 :=
  card_image_le.trans_eq (card_range _)

theorem mesh_inside {m : ℕ} (h : m ∈ mesh M H) : m ≤ M := by
  obtain ⟨j, _, rfl⟩ := mem_image.mp h
  exact min_le_left _ _

theorem bracket (hh : 0 < H) (hm : H ≤ M) {m : ℕ} (h : m ≤ M) :
    ∃ x ∈ mesh M H, ∃ y ∈ mesh M H, x ≤ m ∧ m ≤ y ∧
      (y : ℝ) - x ≤ 2 * M / (H : ℝ) := by
  let w := M / H + 1
  let j := m / w
  have hp : 0 < w := Nat.succ_pos _
  have hj : j < H := by
    refine (Nat.div_lt_iff_lt_mul hp).mpr (h.trans_lt ?_)
    unfold w
    rw [mul_add, mul_one, mul_comm H]
    exact Nat.lt_div_mul_add hh
  have hx : j * w ≤ m := Nat.div_mul_le_self _ _
  have hy : m < (j + 1) * w := by
    rw [add_mul, one_mul]
    exact Nat.lt_div_mul_add hp
  have h1 : min M (j * w) = j * w := min_eq_right (hx.trans h)
  refine ⟨_, mem_image_of_mem _ (mem_range.mpr (show j < H+1 by omega)),
    _, mem_image_of_mem _ (mem_range.mpr (show j+1 < H+1 by omega)), ?_, ?_, ?_⟩
  · exact (min_le_right _ _).trans hx
  · exact le_min h hy.le
  change ((min M ((j + 1) * w) : ℕ) : ℝ) - (min M (j * w) : ℕ) ≤ _
  rw [h1]
  have hv : (1 : ℝ) ≤ M / (H : ℝ) :=
    (one_le_div (by positivity)).mpr (Nat.cast_le.mpr hm)
  refine le_trans (b := (w : ℝ)) ?_ ?_
  · rw [sub_le_iff_le_add, ← Nat.cast_add]
    exact Nat.cast_le.mpr ((min_le_right _ _).trans_eq (by rw [add_mul, one_mul, add_comm]))
  rw [show (w : ℝ) = ((M / H : ℕ) : ℝ) + 1 by unfold w; simp, mul_div_assoc, two_mul]
  exact add_le_add Nat.cast_div_le hv

theorem F_mono {I J L U V W : Finset ℤ} (hi : I ⊆ U) (hj : J ⊆ V) (hl : L ⊆ W) :
    F q a I J L ≤ F q a U V W := by
  apply card_le_card
  intro x hx
  obtain ⟨h, h1⟩ := mem_filter.mp hx
  obtain ⟨hu, hv⟩ := mem_product.mp h
  obtain ⟨hv, hw⟩ := mem_product.mp hv
  exact mem_filter.mpr ⟨mem_product.mpr ⟨hi hu, mem_product.mpr ⟨hj hv, hl hw⟩⟩, h1⟩

theorem prefix_mono {m n k M N K : ℕ} (h1 : m ≤ M) (h2 : n ≤ N) (h3 : k ≤ K) :
    F q a (initial m) (initial n) (initial k) ≤ F q a (initial M) (initial N) (initial K) := by
  have hs {u v : ℕ} (h : u ≤ v) : initial u ⊆ initial v := by
    intro x hx
    obtain ⟨hl, hu⟩ := mem_initial.mp hx
    exact mem_initial.mpr ⟨hl, hu.trans (Nat.cast_le.mpr h)⟩
  exact F_mono (hs h1) (hs h2) (hs h3)

private theorem box_gap {x y z X Y Z : ℕ}
    (hx : x ≤ X) (hy : y ≤ Y) (hz : z ≤ Z) (hX : X ≤ M) (hY : Y ≤ N) (hZ : Z ≤ K)
    (h1 : (X : ℝ) - x ≤ 2 * M / (H : ℝ)) (h2 : (Y : ℝ) - y ≤ 2 * N / (H : ℝ))
    (h3 : (Z : ℝ) - z ≤ 2 * K / (H : ℝ)) :
    D q X Y Z - D q x y z ≤ 6 * D q M N K / H := by
  have hu : (0 : ℝ) ≤ (X : ℝ) - x := sub_nonneg.mpr (Nat.cast_le.mpr hx)
  have hv : (0 : ℝ) ≤ (Y : ℝ) - y := sub_nonneg.mpr (Nat.cast_le.mpr hy)
  have hw : (0 : ℝ) ≤ (Z : ℝ) - z := sub_nonneg.mpr (Nat.cast_le.mpr hz)
  have hm := hx.trans hX
  have hn := hy.trans hY
  have hk := hz.trans hZ
  calc
    _ = (((X : ℝ) - x) * Y * Z + x * ((Y : ℝ) - y) * Z + x * (y : ℝ) * (Z - (z : ℝ))) / q := by
      unfold D; ring
    _ ≤ (2 * M / (H : ℝ) * N * K + M * (2 * N / (H : ℝ)) * K +
        M * (N : ℝ) * (2 * K / (H : ℝ))) / q := by gcongr
    _ = _ := by unfold D; ring

def grid (M N K H : ℕ) := mesh M H ×ˢ (mesh N H ×ˢ mesh K H)

theorem grid_transfer (hh : 0 < H) (hm : H ≤ M) (hn : H ≤ N) (hk : H ≤ K)
    (hg : ∀ x ∈ grid M N K H,
      |value (discrepancy q a) (initial x.1) (initial x.2.1) (initial x.2.2)| ≤ B)
    {I J L : Finset ℤ} (hi : InWindow I M) (hj : InWindow J N) (hl : InWindow L K) :
    |value (discrepancy q a) I J L| ≤ 8 * (B + 6 * D q M N K / H) := by
  refine all_intervals _ ?_ hi.1 hi.2 hj.1 hj.2 hl.1 hl.2
  intro m hm' n hn' k hk'
  obtain ⟨x, h1, X, h2, hx, hX, hu⟩ := bracket hh hm hm'
  obtain ⟨y, h3, Y, h4, hy, hY, hv⟩ := bracket hh hn hn'
  obtain ⟨z, h5, Z, h6, hz, hZ, hw⟩ := bracket hh hk hk'
  have ha := hg (x, y, z) (mem_product.mpr ⟨h1, mem_product.mpr ⟨h3,h5⟩⟩)
  have hb := hg (X, Y, Z) (mem_product.mpr ⟨h2, mem_product.mpr ⟨h4,h6⟩⟩)
  simp only [value_discrepancy, card_initial] at ha hb ⊢
  have ht := box_gap (q := q) hx hy hz hm' hn' hk'
    ((sub_le_sub (Nat.cast_le.mpr hX) (le_refl (x : ℝ))).trans hu)
    ((sub_le_sub (Nat.cast_le.mpr hY) (le_refl (y : ℝ))).trans hv)
    ((sub_le_sub (Nat.cast_le.mpr hZ) (le_refl (z : ℝ))).trans hw)
  have hs := box_gap (q := q) hX hY hZ (mesh_inside h2) (mesh_inside h4) (mesh_inside h6)
    ((sub_le_sub le_rfl (Nat.cast_le.mpr hx)).trans hu)
    ((sub_le_sub le_rfl (Nat.cast_le.mpr hy)).trans hv)
    ((sub_le_sub le_rfl (Nat.cast_le.mpr hz)).trans hw)
  have hu' := Nat.cast_le (α := ℝ) |>.mpr (prefix_mono (q := q) (a := a) hX hY hZ)
  have hl' := Nat.cast_le (α := ℝ) |>.mpr (prefix_mono (q := q) (a := a) hx hy hz)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ha).1], by linarith [(abs_le.mp hb).2]⟩

def exceptions (q M N K : ℕ) (τ : ℝ) : Finset ℕ :=
  (units q).filter fun a => ∃ I J L, InWindow I M ∧ InWindow J N ∧ InWindow L K ∧
    τ < |value (discrepancy q a) I J L|

theorem grid_exception (hh : 0 < H) (hm : H ≤ M) (hn : H ≤ N) (hk : H ≤ K)
    {τ : ℝ} (ht : 56 * D q M N K / H ≤ τ)
    (hb : ∀ x ∈ grid M N K H, |mean q (initial x.1) (initial x.2.1) (initial x.2.2) -
      D q x.1 x.2.1 x.2.2| ≤ D q M N K / (2 * H))
    (hv : ∀ x ∈ grid M N K H,
      (∑ a ∈ units q, value (fluctuation q a) (initial x.1) (initial x.2.1)
        (initial x.2.2) ^ 2) ≤ B) :
    ((exceptions q M N K τ).card : ℝ) * (D q M N K / (2 * H)) ^ 2 ≤
      ((grid M N K H).card : ℝ) * B := by
  let g (a : ℕ) (x : ℕ × ℕ × ℕ) :=
    value (fluctuation q a) (initial x.1) (initial x.2.1) (initial x.2.2) ^ 2
  have h1 (a : ℕ) (ha : a ∈ exceptions q M N K τ) :
      (D q M N K / (2 * H)) ^ 2 ≤ ∑ x ∈ grid M N K H, g a x := by
    obtain ⟨_, I, J, L, hi, hj, hl, he⟩ := mem_filter.mp ha
    by_contra! hc
    refine (not_le.mpr he) ((grid_transfer hh hm hn hk (B := D q M N K / H) ?_
      hi hj hl).trans ((le_of_eq (by ring)).trans ht))
    intro x hx
    have hg := (single_le_sum (s := grid M N K H) (f := g a) (fun y _ => sq_nonneg _) hx).trans hc.le
    have hs : |value (fluctuation q a) (initial x.1) (initial x.2.1) (initial x.2.2)| ≤
        D q M N K / (2 * H) :=
      le_of_sq_le_sq (by rw [sq_abs]; exact hg) (by unfold D; positivity)
    rw [value_fluctuation] at hs
    rw [value_discrepancy, card_initial, card_initial, card_initial]
    exact ((abs_sub_le _ _ _).trans (add_le_add hs (hb x hx))).trans_eq (by ring)
  have h2 := sum_le_sum h1
  rw [sum_const, nsmul_eq_mul] at h2
  refine h2.trans ?_
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  rw [sum_comm]
  exact (sum_le_sum hv).trans_eq (by rw [sum_const, nsmul_eq_mul])

end BeyondBox.MultiplierMoment
