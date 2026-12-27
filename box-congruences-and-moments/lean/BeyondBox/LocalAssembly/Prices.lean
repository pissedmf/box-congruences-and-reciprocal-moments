module

public import BeyondBox.LocalAssembly.Origin
public import BeyondBox.LocalTitchmarsh.Matching

/-!
# Converting the weighted column errors to the actual joint-law cost
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalAssembly


open BeyondBox.LocalTitchmarsh BeyondBox.SiftTuples BeyondBox.TupleBudgets Real Filter

variable {ι : Type*} [Fintype ι] {I J : ι → Segment} {s : ℤ} {q w C r : ℕ}
    {U V : Finset ℕ} {P : ι → Finset ℕ} {L R η : ℝ}

def precision (k : ℕ) : ℝ := 11 + 2 * (k:ℝ)

theorem precision_pos (k : ℕ) : 0 < precision k := by unfold precision; positivity

theorem series_positive (k s q : ℕ) : 0 ≤ series k s q := by
  refine le_trans ?_ (series_bounds k s q).1
  split
  · exact (shiftFactor_pos _ _).le
  · exact le_rfl

variable (d : ModelData P V (lower J) (upper J) w C q r s)

def columns (hu : U ⊆ V) : SieveInput q s J U where
  W := V
  P := P
  w := w
  r := r
  C := C
  positive := d.modulus
  shift := Int.natAbs_pos.mpr d.shift
  admissible := d.admissible
  initial_set := d.firstPrimes
  includes := hu
  covers := d.common
  primes := d.prime
  large := d.large
  q_bound := d.modulusSize
  value_bound := d.productSize
  exponent := d.cap
  coord := d.localData
  small_weight := d.wtSmall
  small_series := d.seriesSmall

variable [Nonempty ι] {A : ProductInput}

theorem series_pointwise (g : Estimates A d (heights I) L R η) :
    |series (Fintype.card ι) s.natAbs q| ≤ 2 * L := by
  have hs := series_error d.common_prime d.firstPrimes d.admissible d.cutoffPos d.shift d.large
    d.modulus d.modulusSize _ d.seriesSmall
  have hx := partialSeries_bound d.common_prime d.firstPrimes (localKinds V q s) (Fintype.card ι)
  rw [abs_of_nonneg (series_positive _ _ _), series_eq d.modulus (Int.natAbs_pos.mpr d.shift)]
  linarith [(abs_le.mp hs).1, mul_le_mul_of_nonneg_right d.seriesSmall (mertensProduct_pos w).le,
    g.comparison.mertens]

theorem columns_bound (hu : U ⊆ V) (g : Estimates A d (heights I) L R η) :
    (columns d hu).cost ≤ (∏ i, heights I i) * L ^ (-R) +
      |volume (lower J) (upper J) - realVolume J| * |series (Fintype.card ι) s.natAbs q| := by
  have ht : mertensProduct w * (8 * (Fintype.card ι : ℝ) / w) ≤ L ^ (-(R+1)) := by
    rw [mul_comm]
    exact g.comparison.gain (g.comparison.tail_le (by
      linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι), Nat.cast_nonneg (α := ℝ) r]))
  have hv := mul_le_mul_of_nonneg_left (add_le_add ht g.comparison.seriesCost)
    (volume_nonneg d.hab)
  have hl := g.comparison.positive
  have hs := mul_le_mul_of_nonneg_right g.comparison.volume_le (Real.rpow_nonneg hl.le (-(R+1)))
  have hh : 0 ≤ ∏ i, heights I i := prod_nonneg fun i _ =>
    (g.comparison.geometric.length i).le
  have he := mul_le_mul_of_nonneg_right (show 12*(Fintype.card ι:ℝ)+5 ≤ L by linarith [g.enough])
    (mul_nonneg hh (Real.rpow_nonneg hl.le (-(R+1))))
  have hx : L * ((∏ i, heights I i) * L ^ (-(R+1))) = (∏ i, heights I i) * L ^ (-R) := by
    rw [mul_left_comm, mul_comm L, ← Real.rpow_add_one hl.ne', show -(R+1)+1 = -R by ring]
  refine add_le_add ?_ le_rfl
  change d.absoluteError + volume (lower J) (upper J) *
    (mertensProduct w * (8 * (Fintype.card ι : ℝ) / w) +
      ModelData.seriesError (Fintype.card ι) w r) ≤ _
  linarith [g.comparison.absoluteCost]

def fee (k : ℕ) : ℝ := (1 + 2 * (k:ℝ)) * 2^k

theorem rounded_bound (hu : U ⊆ V) (g : Estimates A d (heights I) L R η)
    (h : |volume (lower J) (upper J) - realVolume J| ≤
      Fintype.card ι * L ^ (-(R+1)) * (2 ^ Fintype.card ι * realVolume I))
    (hv : 0 ≤ realVolume I) :
    (columns d hu).cost ≤ fee (Fintype.card ι) * realVolume I * L ^ (-R) := by
  have hl := g.comparison.positive
  refine (columns_bound d hu g).trans ((add_le_add le_rfl
    (mul_le_mul h (series_pointwise d g) (abs_nonneg _) (by positivity))).trans_eq ?_)
  rw [height_product, fee]
  have he : L ^ (-(R+1)) * L = L ^ (-R) := by
    rw [← Real.rpow_add_one hl.ne', show -(R+1)+1 = -R by ring]
  linear_combination 2 * (Fintype.card ι:ℝ) * 2^(Fintype.card ι) * realVolume I * he

end BeyondBox.LocalAssembly
