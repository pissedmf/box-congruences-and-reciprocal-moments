module

public import BeyondBox.MovingDimension.Base

/-!
# One failed count forces a discrepancy throughout a neighborhood
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Real BeyondBox.Pairs.Spectrum BeyondBox.SelbergArc
open scoped Classical

namespace BeyondBox.MovingDimension

open scoped Topology ENNReal

variable {ι : Type*} {s : ℕ → Finset ι} {ξ : ι → ℝ}
variable {N M i j m : ℕ} {μ t θ ε D d K c C A γ δ p q u v x y a b r : ℝ}

theorem count_mono {f g : Finset ι} (hf : f ⊆ g) (h : ∀ i ∈ f,
    (∃ z : ℤ, ξ i - x - z ∈ Set.Ico u (u+p)) → ∃ z : ℤ, ξ i - y - z ∈ Set.Ico v (v+q)) :
    count f ξ x u p ≤ count g ξ y v q := by
  simp only [count,sum_boole]
  exact Nat.cast_le.mpr (card_le_card (fun i hi => by
    obtain ⟨hi,hh⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hf hi,h i hi hh⟩))

theorem count_transport (f : Finset ι) (ξ : ι → ℝ) (h : |x-y| ≤ r) (u p : ℝ) :
    count f ξ x u p ≤ count f ξ y (u-r) (p+2*r) := by
  refine count_mono (Subset.refl _) ?_
  rintro i _ ⟨z,hz⟩
  rw [abs_le] at h
  exact ⟨z,by constructor <;> linarith [hz.1,hz.2]⟩

def deviation (s : ℕ → Finset ι) (ξ : ι → ℝ) (N : ℕ) (u p A : ℝ) : Set ℝ :=
  {x | A*N^2*p ≤ |count (s N) ξ x u p - (s N).card*p|}

def neighborhood (s : ℕ → Finset ι) (ξ : ι → ℝ) (N : ℕ) (u p δ c : ℝ) : Set ℝ :=
  let r := δ*p/8
  deviation s ξ N (u-r) (p+2*r) (δ*c/4) ∪ deviation s ξ N (u+r) (p-2*r) (δ*c/4)

theorem neighborhood_mem (hd : 0 < δ) (hd' : δ ≤ 1) (hp : 0 < p) (hc : 0 < c)
    (hcard : ((s N).card:ℝ) ≤ 2*c*N^2)
    (hx : x ∈ deviation s ξ N u p (δ*c)) (hy : |x-y| ≤ δ*p/8) :
    y ∈ neighborhood s ξ N u p δ c := by
  have hcost := mul_le_mul_of_nonneg_right hcard (mul_pos hd hp).le
  have hbase : 0 ≤ δ*c*N^2*p := by positivity
  have hweight := mul_le_mul_of_nonneg_right hd' hbase
  change δ*c*N^2*p ≤ |count (s N) ξ x u p - (s N).card*p| at hx
  rcases le_abs.mp hx with h | h
  · left
    simp only [deviation,Set.mem_ofPred_eq,le_abs]
    left
    linarith [count_transport (s N) ξ hy u p]
  right
  simp only [deviation,Set.mem_ofPred_eq,le_abs]
  right
  rw [abs_sub_comm] at hy
  have hh := count_transport (s N) ξ hy (u+δ*p/8) (p-2*(δ*p/8))
  rw [add_sub_cancel_right,sub_add_cancel] at hh
  linarith [mul_nonneg hd.le hbase]

end BeyondBox.MovingDimension
