module

public import BeyondBox.MultiplierMoment.Family
public import BeyondBox.MultiplierMoment.Collision

/-!
# Disjoint-interval variation from sampled Fourier bands
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment


variable {W : ℕ} {s : Finset ℕ} {A : ℕ → Finset ℤ}

theorem Family.support (h : Family W s A) (w : ℤ → ℝ) (hw : ∀ z, 0 ≤ w z) :
    ∑ i ∈ s, ∑ z ∈ A i, w z ≤ ∑ z ∈ initial W, w z := by
  have he : (s : Set ℕ).PairwiseDisjoint A := by
    intro i hi j hj hn
    exact disjoint_left.mpr fun a h1 h2 => hn (h.separate i hi j hj a h1 h2)
  rw [← sum_biUnion he]
  exact sum_le_sum_of_subset_of_nonneg (biUnion_subset.mpr h.inside) fun z _ _ => hw z

def radial (z : ℂ) : ℂ := ‖z‖ • z

theorem radial_size (z : ℂ) : ‖radial z‖ = ‖z‖ ^ 2 := by
  rw [radial, norm_smul, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), sq]

private theorem radial_expand (u v : ℂ) :
    ‖u‖ • (u - v) = (radial u - radial v) - (‖u‖ - ‖v‖) • v := by
  rw [radial, radial, smul_sub, sub_smul]
  abel

theorem radial_bound (u v : ℂ) :
    ‖radial u - radial v‖ ≤ (‖u‖ + ‖v‖) * ‖u - v‖ := by
  rw [← eq_sub_iff_add_eq.mp (radial_expand u v)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), add_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le u v)
    (norm_nonneg v)).trans_eq (mul_comm _ _))

private theorem radial_weak (u v : ℂ) : ‖u‖ * ‖u - v‖ ≤ 2 * ‖radial u - radial v‖ := by
  have he : |‖u‖ - ‖v‖| * ‖v‖ ≤ ‖radial u - radial v‖ := by
    refine le_trans ?_ (abs_norm_sub_norm_le (radial u) (radial v))
    rw [radial_size, radial_size, sq_sub_sq, abs_mul,
      abs_of_nonneg (add_nonneg (norm_nonneg u) (norm_nonneg v))]
    nlinarith [mul_nonneg (abs_nonneg (‖u‖ - ‖v‖)) (norm_nonneg u)]
  have hh := norm_sub_le (radial u - radial v) ((‖u‖ - ‖v‖) • v)
  rw [← radial_expand, norm_smul, norm_smul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hh
  linarith

theorem radial_chord (u v : ℂ) : ‖u - v‖ ^ 2 ≤ 4 * ‖radial u - radial v‖ := by
  have h1 := radial_weak u v
  have h2 := radial_weak v u
  rw [norm_sub_rev v u, norm_sub_rev (radial v) (radial u)] at h2
  nlinarith [mul_le_mul_of_nonneg_right (norm_sub_le u v) (norm_nonneg (u - v))]

def delta (g : ℕ → ℂ) (z : ℤ) := g z.toNat - g (z.toNat - 1)

def increment (g : ℕ → ℂ) (I : Finset ℤ) := ∑ z ∈ I, delta g z

theorem increment_eq (g : ℕ → ℂ) {u v : ℕ} (h : u ≤ v) :
    increment g (Ioc (u : ℤ) v) = g v - g u := by
  unfold increment
  have hh : (∑ k ∈ Ico u v, (g (k+1) - g k)) = g v - g u := by
    rw [sum_Ico_eq_sub _ h, sum_range_sub, sum_range_sub]
    abel
  refine Eq.trans ?_ hh
  symm
  refine sum_bij (fun i _ => (i : ℤ) + 1) ?_ ?_ ?_ ?_
  · intro i hi
    have := mem_Ico.mp hi
    exact mem_Ioc.mpr (by omega)
  · intro i _ j _ he
    omega
  · intro z hz
    have := mem_Ioc.mp hz
    exact ⟨z.toNat - 1, mem_Ico.mpr (by omega), by omega⟩
  intro i _
  rw [delta, show ((i : ℤ) + 1).toNat = i + 1 by omega, Nat.add_sub_cancel]

def amplitude (g : ℕ → ℂ) (z : ℤ) := ‖g z.toNat‖ + ‖g (z.toNat - 1)‖

theorem variation_path (h : Family W s A) (g : ℕ → ℂ) :
    ∑ i ∈ s, ‖increment g (A i)‖ ^ 2 ≤
      4 * ∑ z ∈ initial W, amplitude g z * ‖delta g z‖ := by
  have hh := h.support (fun z => amplitude g z * ‖delta g z‖)
    (by intro z; unfold amplitude; positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨u, v, huv, _, he⟩ := endpoints (h.valid i hi) (h.inside i hi)
  rw [he, increment_eq g huv]
  refine (radial_chord _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  change ‖(radial ∘ g) v - (radial ∘ g) u‖ ≤ _
  rw [← increment_eq _ huv, increment]
  exact (norm_sum_le _ _).trans (sum_le_sum fun z _ => radial_bound _ _)

/-- Frequency-localized square norms of the path and its first differences. -/
def BandEnergy (W : ℕ) (g : ℕ → ℂ) (w : ℤ → ℝ) :=
  (∑ z ∈ initial W, amplitude g z ^ 2 * w z) *
    ∑ z ∈ initial W, ‖delta g z‖ ^ 2 / w z

theorem variation_band (h : Family W s A) (g : ℕ → ℂ) {w : ℤ → ℝ} {b : ℝ}
    (hw : ∀ z ∈ initial W, 0 < w z) (hb : BandEnergy W g w ≤ b ^ 4) :
    ∑ i ∈ s, ‖increment g (A i)‖ ^ 2 ≤ 4 * b ^ 2 := by
  refine (variation_path h g).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [← pow_mul, show 2 * 2 = (4 : ℕ) by decide]
  refine le_trans ?_ hb
  unfold BandEnergy
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun z hz => mul_nonneg (sq_nonneg _) (hw z hz).le)
    (fun z hz => div_nonneg (sq_nonneg _) (hw z hz).le) ?_
  intro z hz
  rw [mul_pow, mul_assoc, mul_div_cancel₀ _ (hw z hz).ne']

/-- The disjoint variation estimate at a fixed height. -/
def Variation (X : ℕ) (R : ℝ) : Prop :=
  ∀ f : ℕ, 0 < f → f ≤ X → ∀ χ : DirichletCharacter ℂ f, χ ≠ 1 →
    ∀ W : ℕ, W ≤ X → ∀ s A, Family W s A → (∑ i ∈ s, ‖S χ (A i)‖ ^ 2) ≤ R * W


def UniformVariation : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℕ in Filter.atTop, Variation X ((X : ℝ) ^ ε)

end BeyondBox.MultiplierMoment
