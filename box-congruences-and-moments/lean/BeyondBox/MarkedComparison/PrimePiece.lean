module

public import BeyondBox.MarkedComparison.Moment
public import BeyondBox.MarkedComparison.Split
public import BeyondBox.MarkedComparison.Budget

/-!
# The designated-prime comparison on one dyadic piece
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

variable {κ ζ γ : Type*} [Fintype κ]

theorem multiplicity_sum {H : Finset ℕ} {Z : Finset ζ} {g : ζ → ℕ}
    {f : ζ → κ → ℕ} {X m : ℕ} (hinj : Set.InjOn f Z) (hf : ∀ z ∈ Z, ∏ i, f z i = g z)
    (hg : ∀ z ∈ Z, g z ∈ H) (hH : ∀ h ∈ H, 0 < h) (hm : 0 < m) :
    ((Z.filter fun z => m * g z ≤ X).card : ℝ) ≤
      (X : ℝ) * (1 + Real.log X) ^ Fintype.card κ / m := by
  let G := H.filter fun h => m*h ≤ X
  let Y := Z.filter fun z => m*g z ≤ X
  have hY : Y ⊆ Z := filter_subset _ _
  have hy : ∀ z ∈ Y, g z ∈ G :=
    fun z hz => mem_filter.mpr ⟨hg z (hY hz), (mem_filter.mp hz).2⟩
  have hG : ∀ h ∈ G, 0 < h := fun h hh => hH h (mem_filter.mp hh).1
  calc
    _ = ∑ z ∈ Y, (1:ℝ) := by simp [Y]
    _ = ∑ h ∈ G, mult Y g h * 1 := group_sum hy (fun _ => 1)
    _ ≤ _ := by
      simp only [mul_one]
      refine (sum_le_sum fun h hh => mult_le_factorizations
        (hinj.mono (show (Y : Set ζ) ⊆ Z from fun _ h => hY h))
        (fun z hz => hf z (hY hz)) (hG h hh)).trans ?_
      exact count_hyperbola κ hG hm fun _ h => (mem_filter.mp h).2

theorem residual_scale {H : Finset ℕ} {Z : Finset ζ} {g : ζ → ℕ}
    {f : ζ → κ → ℕ} {X m r : ℕ} {E F : ℝ} {C : ζ → Finset γ}
    (hinj : Set.InjOn f Z) (hf : ∀ z ∈ Z, ∏ i, f z i = g z)
    (hg : ∀ z ∈ Z, g z ∈ H) (hH : ∀ h ∈ H, 0 < h)
    (hm : 0 < m) (hr : 0 < r) (hE : 0 ≤ E) (hF : 0 ≤ F)
    (hC : ∀ z ∈ Z, ((C z).card : ℝ) ≤ F)
    {a : ζ → γ → ℝ} (hzero : ∀ z ∈ Z, r*m*g z > X → ∀ c ∈ C z, a z c = 0)
    (hbound : ∀ z ∈ Z, r*m*g z ≤ X → ∀ c ∈ C z, a z c ≤ (r:ℝ)*E) :
    ∑ z ∈ Z, ∑ c ∈ C z, a z c ≤
      (X : ℝ) * (1 + Real.log X) ^ Fintype.card κ * F * E * (m : ℝ)⁻¹ := by
  let Y := Z.filter fun z => r*m*g z ≤ X
  have hs : Y ⊆ Z := filter_subset _ _
  rw [← sum_subset hs (by
    intro z hz h'
    exact sum_eq_zero (hzero z hz (lt_of_not_ge fun e => h' (mem_filter.mpr ⟨hz,e⟩))))]
  calc
    _ ≤ ∑ _ ∈ Y, F * (r * E) := by
      refine sum_le_sum fun z hz => ?_
      refine (sum_le_sum (hbound z (hs hz) (mem_filter.mp hz).2)).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hC z (hs hz)) (by positivity)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      have ht := multiplicity_sum (X := X) hinj hf hg hH (Nat.mul_pos hr hm)
      refine (mul_le_mul_of_nonneg_right ht (by positivity)).trans_eq ?_
      rw [Nat.cast_mul]
      field_simp

end BeyondBox.MarkedComparison

namespace BeyondBox.MarkedComparison

variable {κ ζ γ : Type*} [Fintype κ]

/-- Uniform prime progression estimates, including arbitrarily short cuts.
In the application B is a negative power of the logarithm. -/
def MaximalBV (S : Finset ℕ) (s : ℤ) (r X w j : ℕ) (B : ℝ) : Prop :=
  ∀ m h a b : ℕ, 0 < m → 0 < h → r * m * h ≤ X →
    progressionError (subcell S m a b) (m*h) s (w ^ j) ≤ (r : ℝ)*B

def sieveGap (w : ℕ) (s : ℤ) (n : ℕ) : ℝ :=
  sift (small w) s n - integerWeight s n

theorem prime_piece {H S : Finset ℕ} {Z : Finset ζ} {g : ζ → ℕ}
    {f : ζ → κ → ℕ} {X m r w j : ℕ} {B F : ℝ} {s : ℤ} {C : ζ → Finset γ}
    {a b : ζ → γ → ℕ}
    (hinj : Set.InjOn f Z) (hf : ∀ z ∈ Z, ∏ i, f z i = g z)
    (hg : ∀ z ∈ Z, g z ∈ H) (hH : ∀ h ∈ H, 0 < h)
    (hm : 0 < m) (hr : 0 < r) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (hC : ∀ z ∈ Z, ((C z).card : ℝ) ≤ F)
    (hX : 0 < X) (hσ : 0 < s.natAbs) (hσw : s.natAbs ≤ w)
    (hδ : displacement w (X*s.natAbs) ≤ 1/2)
    (hS : ∀ q ∈ S, q.Prime ∧ w < q ∧ r < q ∧ q ≤ 2*r)
    (hc : ∀ z ∈ Z, ∀ c ∈ C z, b z c * g z ≤ X)
    (hBV : MaximalBV S s r X w j B) :
    ∑ z ∈ Z, ∑ c ∈ C z,
      |∑ q ∈ subcell S m (a z c) (b z c), sieveGap w s (m * g z * q)| ≤
      (X : ℝ) * (1 + Real.log X) ^ Fintype.card κ * F * unitError w j X s B * (m : ℝ)⁻¹ := by
  have hu (z : ζ) (hz : z ∈ Z) (c : γ) (hc' : c ∈ C z) (q : ℕ)
      (hq : q ∈ subcell S m (a z c) (b z c)) : q * m * g z ≤ X :=
    (Nat.mul_le_mul_right _ (mem_filter.mp hq).2.2).trans (hc z hz c hc')
  refine residual_scale hinj hf hg hH hm hr (unitError_nonneg hB (Nat.mul_pos hX hσ))
    hF hC ?_ ?_
  · intro z hz hh c hc'
    have he : subcell S m (a z c) (b z c) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun q hq => ?_
      have ht := (hS q (mem_filter.mp hq).1).2.2.1
      exact hh.not_ge ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right m ht.le)).trans (hu z hz c hc' q hq))
    rw [he, sum_empty, abs_zero]
  · intro z hz hh c hc'
    have hh' := hH _ (hg z hz)
    refine interval_bound (Nat.mul_pos hm hh') hσ hσw hX ?_ hδ ?_
      (hBV m (g z) (a z c) (b z c) hm hh' hh)
    · intro q hq
      have hs := hS q (mem_filter.mp hq).1
      exact ⟨hs.1, hs.2.1, by rw [mul_comm _ q, ← mul_assoc]; exact hu z hz c hc' q hq⟩
    · have hp : subcell S m (a z c) (b z c) ⊆ Ioc r (2*r) := fun q hq =>
        mem_Ioc.mpr (hS q (mem_filter.mp hq).1).2.2
      exact (card_le_card hp).trans (by rw [Nat.card_Ioc]; omega)

end BeyondBox.MarkedComparison
