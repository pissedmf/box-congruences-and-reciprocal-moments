module

public import BeyondBox.CommonFrequency.Boxes
public import BeyondBox.CommonFrequency.Prefix

/-!
# Geometric estimates for inverse products on translated intervals
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {q T A M : ℕ} {D : ℝ} [NeZero T]

theorem unit_positive {t : ZMod T} (ht : IsUnit t) (hT : 1 < T) :
    t.val ∈ Ico 1 T := by
  have : Fact (1 < T) := ⟨hT⟩
  exact mem_Ico.mpr ⟨Nat.one_le_iff_ne_zero.mpr (fun h =>
    ht.ne_zero (by rw [← ZMod.natCast_zmod_val t,h,Nat.cast_zero])),t.val_lt⟩

theorem box_damped (hd : Loss q D) (hT : T ∣ q) (hT' : 1 < T) (hq : T ≤ q)
    (hA : A ≤ q) (z : ℕ) (hz : z=0 ∨ BoxBound q D)
    (t : ZMod T) (ht : IsUnit t) (S : Finset ℕ) (hs : S ⊆ segmentN A)
    (v : ℕ → ZMod T) (hv : ∀ u ∈ S, ((z+u : ℕ) : ZMod T) * v u = t) (M : ℕ) :
    ∑ u ∈ S, damp M T (v u).val ≤ 2*D*(M + A*harmonic T) := by
  have hn := hd.nn
  let f (j : ℕ) := ∑ u ∈ S, if (v u).val = j then (1:ℝ) else 0
  have h₁ (X : ℕ) (hX : X ∈ segmentN T) :
      ∑ j ∈ segmentN X, f j ≤ 2*D + (2*D*A/T)*X := by
    refine (rectangle_prefix z t S (fun j u => (v u).val = j) X
      (A := A) ?_).trans ((rectangle_bound hd hT hT' hq hA (mem_Icc.mp hX).2 z hz t ht).trans_eq
        (by ring))
    intro j hj u hu he
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hj,hs hu⟩,?_⟩
    rw [← he,ZMod.natCast_zmod_val]
    exact hv _ hu
  have hm (u) (hu : u ∈ S) : (v u).val ∈ segmentN T := by
    have h : IsUnit (v u) := isUnit_of_mul_isUnit_right ((hv u hu).symm ▸ ht)
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp (unit_positive h hT')
    exact mem_Icc.mpr ⟨h₁,h₂.le⟩
  have he : ∑ j ∈ segmentN T, damp M T j * f j = ∑ u ∈ S, damp M T (v u).val := by
    unfold f
    simp only [mul_sum,mul_ite,mul_one,mul_zero]
    rw [sum_comm]
    exact sum_congr rfl fun u hu => by rw [sum_ite_eq,ite_eq_left (hm u hu)]
  rw [← he]
  have hp : (0:ℝ) < T := by exact_mod_cast NeZero.pos T
  refine (linear_prefix M T (by positivity) (by positivity) h₁).trans_eq ?_
  field_simp

theorem two_ends (k : ZMod T) (hk : k.val ∈ Ico 1 T) (h : M ≤ A) :
    ‖progression k M‖ ≤ damp A T k.val + damp A T (-k).val := by
  have h₁ := (progression_bound k M).trans (Nat.cast_le.mpr h)
  have h₂ := geometric hk M
  rw [ZMod.natCast_zmod_val] at h₂
  have hn : k ≠ 0 := fun he => by simp [he] at hk
  rw [damp,damp,ZMod.neg_val k,ite_eq_right hn]
  unfold weight at h₂
  have ha : (0:ℝ) ≤ T/k.val := by positivity
  have hb : (0:ℝ) ≤ T/(T-k.val : ℕ) := by positivity
  rcases min_choice (A:ℝ) ((T:ℝ)/k.val) with h'|h' <;>
    rcases min_choice (A:ℝ) ((T:ℝ)/(T-k.val : ℕ)) with h''|h'' <;>
      rw [h',h''] <;> linarith

end BeyondBox.CommonFrequency
