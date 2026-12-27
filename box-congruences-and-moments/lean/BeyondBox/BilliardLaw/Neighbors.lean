module

public import BeyondBox.BilliardLaw.Windows
public import BeyondBox.BilliardLaw.Chart

/-!
# Integral coordinates for neighboring reduced fractions
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

/-- The two integer coefficients used to complete the earlier primitive column. -/
structure Completion (p : ℕ × ℕ) where
  u : ℤ
  v : ℤ
  hu : |(u : ℝ)| ≤ p.1
  det : u * p.2 - v * p.1 = 1

theorem Reduced.complete {i : ℕ} {p : ℕ × ℕ} (hp : Reduced i p) :
    Nonempty (Completion p) := by
  have hm : (0 : ℤ) < p.1 := by exact_mod_cast hp.num.pos
  obtain ⟨u,hu⟩ := Int.mod_coprime hp.cop.symm
  let w := u % p.1
  have hw : (p.2 : ℤ) * w ≡ 1 [ZMOD p.1] :=
    ((Int.mod_modEq _ _).mul_left _).trans hu
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp hw.symm
  have hw₀ := Int.emod_nonneg u hm.ne'
  have hw₁ := Int.emod_lt_of_pos u hm
  refine ⟨⟨w, v, ?_, by linarith⟩⟩
  have hl : |w| ≤ (p.1 : ℤ) := by rw [abs_of_nonneg hw₀]; exact hw₁.le
  exact_mod_cast hl

def halfWidth (H : ℝ) : ℤ := ⌊10 * H⌋

def side (H : ℝ) : ℤ := 2 * halfWidth H + 1

theorem side_bounds {H : ℝ} (hH : 1 ≤ 8 * H) :
    H ≤ (side H : ℝ) ∧ (side H : ℝ) ≤ 28 * H := by
  have hu := Int.floor_le (10 * H)
  have hl := Int.lt_floor_add_one (10 * H)
  unfold side halfWidth
  push_cast
  constructor <;> linarith

theorem side_mono {H B : ℝ} (hHB : H ≤ B) : side H ≤ side B := by
  unfold side halfWidth
  have h := Int.floor_mono (show 10 * H ≤ 10 * B by linarith)
  omega

theorem side_mem {H : ℝ} {x : ℤ} (hx : |(x : ℝ)| ≤ 10 * H) :
    x + halfWidth H ∈ Ico 0 (side H) := by
  have h : |x| ≤ halfWidth H := Int.le_floor.mpr (by simpa using hx)
  rw [mem_Ico, side]
  rw [abs_le] at h
  omega

namespace Completion

variable {p : ℕ × ℕ} (C : Completion p) (H B : ℝ)

def second (q : ℕ × ℕ) : ℤ := C.u * q.2 - C.v * q.1

def location (q : ℕ × ℕ) : ℤ × ℤ :=
  (determinant p q + halfWidth H, C.second q + halfWidth B)

def chart : Chart where
  u := C.u
  v := C.v
  m := p.1
  n := p.2
  c₁ := -(C.u * halfWidth H + p.1 * halfWidth B)
  c₂ := -(C.v * halfWidth H + p.2 * halfWidth B)
  det := C.det

theorem decode (q : ℕ × ℕ) :
    (C.chart H B).R (C.location H B q) = q.1 ∧ (C.chart H B).S (C.location H B q) = q.2 := by
  simp only [Chart.R, Chart.S, chart, location, determinant, second]
  constructor
  · linear_combination (q.1 : ℤ) * C.det
  · linear_combination (q.2 : ℤ) * C.det

theorem inj : Function.Injective (C.location H B) := by
  intro q r h
  have hq := C.decode H B q
  rw [h] at hq
  exact Prod.ext (by exact_mod_cast hq.1.symm.trans (C.decode H B r).1)
    (by exact_mod_cast hq.2.symm.trans (C.decode H B r).2)

theorem identity (q : ℕ × ℕ) : (p.1 : ℝ) * C.second q =
    q.1 - (C.u : ℝ) * determinant p q := by
  have h : (p.1 : ℤ) * C.second q = q.1 - C.u * determinant p q := by
    unfold second determinant
    linear_combination (q.1 : ℤ) * C.det
  exact_mod_cast h

end Completion

theorem Reduced.located {i j : ℕ} {p q : ℕ × ℕ} (hp : Reduced i p) (hq : Reduced j q)
    (C : Completion p) {t u : ℝ} (hij : i < j) (hu : 0 < u) (hut : u ≤ t) (ht : t ≤ 1)
    (h : (window i t p ∩ window j u q).Nonempty) :
    1 ≤ 8 * (X (j - i) * t) ∧ C.location (X (j - i) * t) (X (j - i)) q ∈
      box (side (X (j - i) * t)) (side (X (j - i))) := by
  have hi := X_pos i
  have hb := X_pos (j - i)
  have he : X j = X i * X (j - i) := by rw [← X_add, Nat.add_sub_of_le hij.le]
  have hc := hp.close hq hij.le hu hut h
  rw [he] at hc
  have hc' : |(determinant p q : ℝ)| ≤ 8 * (X (j - i) * t) := by
    exact le_of_mul_le_mul_right (hc.trans (le_of_eq (by ring))) hi
  have hd : determinant p q ≠ 0 := by
    intro hd
    have hq' := hq.den.bounds.1
    rw [← hp.eq_of_zero hq hd] at hq'
    have hmono := X_mono (show i + 1 ≤ j by omega)
    rw [X_add, show X 1 = 2 by norm_num [X]] at hmono
    linarith [hp.den.bounds.2]
  have hm : 1 ≤ |(determinant p q : ℝ)| := det_nonzero hd
  refine ⟨hm.trans hc', mem_product.mpr ⟨side_mem (by linarith), side_mem ?_⟩⟩
  have hp₁ : 0 < (p.1 : ℝ) := hi.trans_le hp.num.bounds.1
  refine le_of_mul_le_mul_left ?_ hp₁
  rw [← abs_of_pos hp₁, ← abs_mul, C.identity, abs_of_pos hp₁]
  have hc'' : |(determinant p q : ℝ)| ≤ 8 * X (j - i) := by
    nlinarith [mul_nonneg hb.le (sub_nonneg.mpr ht)]
  have hb' := mul_le_mul_of_nonneg_right hp.num.bounds.1 hb.le
  have hq₁ := hq.num.bounds.2
  rw [he] at hq₁
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (Nat.cast_nonneg _), abs_mul]
  linarith [mul_le_mul C.hu hc'' (abs_nonneg _) hp₁.le]

/-- Candidate later fractions for one fixed earlier fraction. -/
def neighbors (p : ℕ × ℕ) (B : Finset ℕ) (i j : ℕ) (t u : ℝ) :=
  (goodPairs B).filter fun q => (window i t p ∩ window j u q).Nonempty

def locations (A : Finset (ℕ × ℕ)) {p : ℕ × ℕ} (C : Completion p) (H B : ℝ) :=
  A.image (C.location H B)

theorem locations_card (A : Finset (ℕ × ℕ)) {p : ℕ × ℕ} (C : Completion p) (H B : ℝ) :
    (locations A C H B).card = A.card := card_image_of_injective _ (C.inj H B)

theorem neighbor_location {i j : ℕ} {p : ℕ × ℕ} (hp : Reduced i p) (C : Completion p)
    {D : Finset ℕ} (hD : ∀ n ∈ D, Balanced j n) {t u : ℝ} (hij : i < j)
    (hu : 0 < u) (hut : u ≤ t) (ht : t ≤ 1) :
    locations (neighbors p D i j t u) C (X (j-i) * t) (X (j-i)) ⊆
      box (side (X (j-i) * t)) (side (X (j-i))) := by
  intro x hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
  obtain ⟨hq,h⟩ := mem_filter.mp hq
  exact (hp.located (reduced_of_pair hD hq) C hij hu hut ht h).2

theorem neighbor_card {i j : ℕ} {p : ℕ × ℕ} (hp : Reduced i p)
    {D : Finset ℕ} (hD : ∀ n ∈ D, Balanced j n) {t u : ℝ} (hij : i < j)
    (hu : 0 < u) (hut : u ≤ t) (ht : t ≤ 1) :
    ((neighbors p D i j t u).card : ℝ) ≤ 784 * (X (j-i) * t) * X (j-i) := by
  obtain ⟨C⟩ := hp.complete
  have hb := X_one_le (j-i)
  have ht' := hu.trans_le hut
  rcases (neighbors p D i j t u).eq_empty_or_nonempty with he|⟨q,hq⟩
  · rw [he, card_empty, Nat.cast_zero]
    have := X_pos (j-i)
    positivity
  obtain ⟨hq,h⟩ := mem_filter.mp hq
  have hsize := (hp.located (reduced_of_pair hD hq) C hij hu hut ht h).1
  obtain ⟨h₁,h₂⟩ := side_bounds hsize
  obtain ⟨h₃,h₄⟩ := side_bounds (show 1 ≤ 8 * X (j-i) by linarith)
  have ha : (0 : ℤ) ≤ side (X (j-i) * t) := by exact_mod_cast (show (0 : ℝ) ≤
    (side (X (j-i) * t) : ℝ) by linarith)
  have ha' : (0 : ℤ) ≤ side (X (j-i)) := by exact_mod_cast
    (show (0 : ℝ) ≤ (side (X (j-i)) : ℝ) by linarith)
  have hc := card_le_card (neighbor_location hp C hD hij hu hut ht)
  rw [locations_card] at hc
  have hbox : ((box (side (X (j-i) * t)) (side (X (j-i)))).card : ℝ) =
      side (X (j-i) * t) * (side (X (j-i)) : ℝ) := by exact_mod_cast card_box ha ha'
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [hbox]
  exact (mul_le_mul h₂ h₄ (by exact_mod_cast ha') (by linarith)).trans (le_of_eq (by ring))

end BeyondBox.BilliardLaw
