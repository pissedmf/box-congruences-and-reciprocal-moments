module

public import BeyondBox.FieldProducts.Scales
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.NormNum

/-!
# Root and discriminant bounds for the weighted polynomial box
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.FieldProducts

/-- The monic equation in the weighted coefficient box after one embedding. -/
def BoxRoot (n : ℕ) (T : ℝ) (z : ℂ) : Prop :=
  ∃ a : Fin n → ℂ, (∀ i, ‖a i‖ ≤ T ^ (i.val + 1)) ∧
    z ^ n + ∑ i, a i * z ^ (n - (i.val + 1)) = 0

/-- For T > 0, each root in this box has modulus at most nT. -/
theorem BoxRoot.bound {n : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 < T) {z : ℂ}
    (hz : BoxRoot n T z) : ‖z‖ ≤ n * T := by
  obtain ⟨a, ha, he⟩ := hz
  by_cases h : ‖z‖ ≤ T
  · exact h.trans (le_mul_of_one_le_left hT.le
      (by exact_mod_cast (show 1 ≤ n from hn)))
  have htz : T < ‖z‖ := lt_of_not_ge h
  have hpos := lt_trans hT htz
  have he' : z ^ n = - ∑ i, a i * z ^ (n - (i.val + 1)) := eq_neg_of_add_eq_zero_left he
  have hterm (i : Fin n) : ‖a i * z ^ (n - (i.val + 1))‖ ≤ T * ‖z‖ ^ (n - 1) := by
    rw [norm_mul, norm_pow]
    apply (mul_le_mul_of_nonneg_right (ha i) (by positivity)).trans
    rw [pow_succ', mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hT.le
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hT.le htz.le i.val)
      (by positivity)).trans
    rw [← pow_add, show i.val + (n - (i.val + 1)) = n - 1 by omega]
  apply le_of_mul_le_mul_right _ (pow_pos hpos (n - 1))
  calc
    ‖z‖ * ‖z‖ ^ (n - 1) = ‖z ^ n‖ := by
      rw [norm_pow, ← pow_succ', Nat.sub_add_cancel hn]
    _ = ‖∑ i, a i * z ^ (n - (i.val + 1))‖ := by rw [he', norm_neg]
    _ ≤ ∑ _i : Fin n, T * ‖z‖ ^ (n - 1) :=
      (norm_sum_le _ _).trans (sum_le_sum fun i _ ↦ hterm i)
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- The absolute norm of a monic polynomial discriminant, written as
the product of all ordered differences over the k embeddings. -/
def diffProduct {k n : ℕ} (z : Fin k → Fin n → ℂ) : ℝ :=
  ∏ j, ∏ e ∈ (univ : Finset (Fin n)).offDiag, ‖z j e.1 - z j e.2‖

theorem diffProduct_bound {n k : ℕ} (hn : 0 < n) {T : ℝ} (hT : 0 < T)
    (z : Fin k → Fin n → ℂ) (hz : ∀ j i, BoxRoot n T (z j i)) :
    diffProduct z ≤ (2 * (n : ℝ) * T) ^ (k * n * (n - 1)) := by
  let s := (univ : Finset (Fin n)).offDiag
  have hc : s.card = n * (n - 1) := by
    simp [s, offDiag_card, Nat.mul_sub]
  unfold diffProduct
  calc
    _ ≤ ∏ _j : Fin k, ∏ _e ∈ s, 2 * (n : ℝ) * T := by
      refine prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
      refine prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun e _ ↦ ?_
      exact (norm_sub_le _ _).trans
        (by linarith [(hz j e.1).bound hn hT, (hz j e.2).bound hn hT])
    _ = _ := by
      simp only [prod_const, card_univ, Fintype.card_fin, hc, ← pow_mul]
      congr 1
      ring

/-- Weighted coefficient volume over a degree-k field. -/
theorem sum_weights (n k : ℕ) :
    (∑ i : Fin n, (i.val + 1 : ℝ) * k) = k * (n : ℝ) * (n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih, Nat.cast_succ]
    ring

/-- Coordinate lattice estimates multiply to the expected power of T. -/
theorem coefficient_count {A : Type*} {n k : ℕ} (s : Fin n → Finset A)
    {T C : ℝ} (hT : 0 < T) (hC : 0 < C)
    (size : ∀ i, C * T ^ ((i.val + 1 : ℝ) * k) ≤ ((s i).card : ℝ)) :
    C ^ n * T ^ (k * (n : ℝ) * (n + 1) / 2) ≤ ((Fintype.piFinset s).card : ℝ) := by
  rw [Fintype.card_piFinset, Nat.cast_prod, ← sum_weights n k,
    rpow_sum_of_pos hT, show C ^ n = ∏ _i : Fin n, C by simp]
  rw [← prod_mul_distrib]
  exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ size i

end BeyondBox.FieldProducts

namespace BeyondBox.FieldProducts

variable {A E L : Type*} {d : ℕ}

/-- A real or imaginary coordinate belongs to a half-unit cell. -/
private def cell (R x : ℝ) : ℕ := ⌊2 * (x + R)⌋₊

private theorem cell_lt {R x : ℝ} (hx : |x| ≤ R) :
    cell R x < ⌊4 * R⌋₊ + 1 :=
  Nat.lt_succ_iff.mpr (Nat.floor_mono (by linarith [(abs_le.mp hx).2]))

private theorem cell_diameter {R x y : ℝ} (hx : |x| ≤ R) (hy : |y| ≤ R)
    (h : cell R x = cell R y) : |x - y| < 1 / 2 := by
  unfold cell at h
  have h₁ := Nat.floor_le (show 0 ≤ 2 * (x + R) by linarith [(abs_le.mp hx).1])
  have h₂ := Nat.floor_le (show 0 ≤ 2 * (y + R) by linarith [(abs_le.mp hy).1])
  have h₃ := Nat.lt_floor_add_one (2 * (x + R))
  have h₄ := Nat.lt_floor_add_one (2 * (y + R))
  rw [h] at h₁ h₃
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- Count samples mapping to the same Galois field. Each sample chooses
one intermediate field and one integral root. In real coordinates the
root vectors in any fixed intermediate field are separated by at least 1/2. -/
theorem packing_bound (s : Finset A) (fields : Finset E) (Eof : A → E)
    (subfields : E → Finset L) (Lof : A → L) (vec : A → Fin d → ℝ)
    {M : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (hE : ∀ x ∈ s, Eof x ∈ fields)
    (hL : ∀ x ∈ s, Lof x ∈ subfields (Eof x))
    (hM : ∀ e, (subfields e).card ≤ M)
    (hvec : ∀ x ∈ s, ∀ i, |vec x i| ≤ R)
    (sep : ∀ x ∈ s, ∀ y ∈ s, Lof x = Lof y → x ≠ y →
      ∃ i, 1 / 2 ≤ |vec x i - vec y i|) :
    (s.card : ℝ) ≤ M * (4 * R + 1) ^ d * (fields.card : ℝ) := by
  have hcard : s.card ≤ M * (⌊4 * R⌋₊ + 1) ^ d * fields.card := by
    refine card_le_mul_card_image_of_maps_to hE _ fun e _ ↦ ?_
    let grid := Fintype.piFinset fun _ : Fin d ↦ range (⌊4 * R⌋₊ + 1)
    let code := fun x ↦ (Lof x, fun i ↦ cell R (vec x i))
    have hle : (s.filter (fun x ↦ Eof x = e)).card ≤ ((subfields e) ×ˢ grid).card := by
      apply card_le_card_of_injOn code
      · intro x hx
        obtain ⟨hx, he⟩ := mem_filter.mp hx
        exact mem_product.mpr ⟨he ▸ hL x hx, Fintype.mem_piFinset.mpr
          fun i ↦ mem_range.mpr (cell_lt (hvec x hx i))⟩
      · intro x hx y hy hxy
        have hx' := (mem_filter.mp hx).1
        have hy' := (mem_filter.mp hy).1
        by_contra hne
        obtain ⟨i, hi⟩ := sep x hx' y hy' (congrArg Prod.fst hxy) hne
        exact (not_lt.mpr hi) (cell_diameter (hvec x hx' i) (hvec y hy' i)
          (congrFun (congrArg Prod.snd hxy) i))
    simp only [grid, card_product, Fintype.card_piFinset, card_range, prod_const,
      card_univ, Fintype.card_fin] at hle
    exact hle.trans (Nat.mul_le_mul_right _ (hM e))
  have hcast : (s.card : ℝ) ≤ M * (↑⌊4 * R⌋₊ + 1 : ℝ) ^ d * (fields.card : ℝ) :=
    by exact_mod_cast hcard
  have hb : (↑⌊4 * R⌋₊ + 1 : ℝ) ≤ 4 * R + 1 :=
    by linarith [Nat.floor_le (by positivity : 0 ≤ 4 * R)]
  exact hcast.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _))

end BeyondBox.FieldProducts
