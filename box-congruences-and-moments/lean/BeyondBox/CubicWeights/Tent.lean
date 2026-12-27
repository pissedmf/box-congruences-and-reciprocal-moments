module

public import BeyondBox.CubicFourier.Main
public import Mathlib.Data.Int.Interval

/-!
# Compact triangular weights for the three physical coordinates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicWeights

open Filter SquareSieve CubicFourier

def tent (r x : ℝ) := max 0 (1 - |x| / r)

def window (r : ℝ) (x y z : ℝ) := tent r (x - 1) * tent r y * tent r (z - 2)

def W (r : ℝ) : Weight := fun H x =>
  window r ((x.1 : ℝ) / H) ((x.2.1 : ℝ) / H) ((x.2.2 : ℝ) / H^3)

theorem tent_nonneg (r x : ℝ) : 0 ≤ tent r x := le_max_left _ _

theorem tent_le {r : ℝ} (hr : 0 < r) (x : ℝ) : tent r x ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

theorem tent_support {r x : ℝ} (hr : 0 < r) (h : tent r x ≠ 0) : |x| < r := by
  by_contra! h'
  exact h (max_eq_left (sub_nonpos.mpr ((one_le_div hr).mpr h')))

theorem W_range {r : ℝ} (hr : 0 < r) (H : ℝ) (x : Triple) : W r H x ∈ Set.Icc 0 1 := by
  unfold W window
  refine ⟨mul_nonneg (mul_nonneg (tent_nonneg _ _) (tent_nonneg _ _)) (tent_nonneg _ _),?_⟩
  have h (a b : ℝ) (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) : a * b ≤ 1 :=
    (mul_le_mul_of_nonneg_right ha hb).trans (by rwa [one_mul])
  exact h _ _ (h _ _ (tent_le hr _) (tent_nonneg _ _) (tent_le hr _))
    (tent_nonneg _ _) (tent_le hr _)

theorem W_support {r H : ℝ} {x : Triple} (hr : 0 < r) (_hH : 0 < H) (h : W r H x ≠ 0) :
    |(x.1 : ℝ)/H - 1| < r ∧ |(x.2.1 : ℝ)/H| < r ∧ |(x.2.2 : ℝ)/H^3 - 2| < r := by
  unfold W window at h
  obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp h
  obtain ⟨hd,hu⟩ := mul_ne_zero_iff.mp h₁
  exact ⟨tent_support hr hd,tent_support hr hu,tent_support hr h₂⟩

def Geometry (hard : Bool) : Prop :=
  ∃ M : ℝ, ∃ d : ℕ, ∀ᶠ p : ℕ in atTop, ∀ hp : p.Prime, p % 15 = 2 →
    @RowModels p ⟨hp⟩ M ∧ (hard = true → @SurfaceModels p ⟨hp⟩ d)

theorem rows_mono {p : ℕ} [Fact p.Prime] {M T : ℝ} (h : RowModels p M) (hM : M ≤ T) :
    RowModels p T := by
  intro b hb
  obtain ⟨E,hE,he⟩ := h b hb
  refine ⟨E,hE.trans hM,fun x hx t ht => ?_⟩
  obtain ⟨w⟩ := he x hx t ht
  exact ⟨⟨w.genus,w.points,w.removed,w.gBound.trans hM,w.rBound.trans hM,w.count,w.weil⟩⟩

def centre (H : ℝ) (m : ℕ) (a : ℤ) (c : ℝ) := (c * H - a) / m

def seq (A L r : ℝ) (n : ℤ) : ℂ := tent (r * L) (n - A)

theorem seq_le {r L : ℝ} (hr : 0 < r) (hl : 0 < L) (A : ℝ) (n : ℤ) :
    ‖seq A L r n‖ ≤ 1 := by
  rw [seq, Complex.norm_real, Real.norm_of_nonneg (tent_nonneg _ _)]
  exact tent_le (mul_pos hr hl) _

theorem seq_support {A r L : ℝ} (hr : 0 < r) (hl : 0 < L) {n : ℤ}
    (hn : seq A L r n ≠ 0) : |(n : ℝ) - A| < r * L := by
  apply tent_support (mul_pos hr hl)
  exact fun h => hn (by rw [seq,h,Complex.ofReal_zero])

theorem rescale {H : ℝ} (hH : 0 < H) {m : ℕ} (hm : 0 < m) (c r : ℝ) (a n : ℤ) :
    (tent r ((coset m a n : ℝ) / H - c) : ℂ) =
    seq (centre H m a c) (H / m) r n := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have he : (coset m a n : ℝ) / H - c = ((n : ℝ) - centre H m a c) / (H / m) := by
    unfold centre coset
    push_cast
    field_simp
    ring
  rw [he, seq, tent, tent, abs_div, abs_of_pos (div_pos hH hm')]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

end BeyondBox.CubicWeights
