module

public import BeyondBox.SphereCaps.Faces
public import BeyondBox.SphereCaps.Contract
public import BoxMoments.Counting.Tiles

/-!
# Covering by small cubes without a surface-area measure
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.SphereCaps

def bin (z r s x : ℝ) := ⌊2 * (x - z + r) / s⌋₊

variable {r s x y z : ℝ}

theorem bin_le (hs : 0 < s) (hx : |x-z| ≤ r) : bin z r s x ≤ ⌊4*r/s⌋₊ := by
  apply Nat.floor_mono
  exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp hx).2]) hs.le

theorem same_bin (hs : 0 < s) (hx : |x-z| ≤ r) (hy : |y-z| ≤ r)
    (h : bin z r s x = bin z r s y) : |y-x| ≤ s/2 := by
  have hu (a : ℝ) (ha : |a-z| ≤ r) :
      (bin z r s a : ℝ) * s ≤ 2 * (a-z+r) ∧
        2 * (a-z+r) < ((bin z r s a : ℝ)+1)*s := by
    exact ⟨(le_div_iff₀ hs).mp (Nat.floor_le (by
        exact div_nonneg (by linarith [(abs_le.mp ha).1]) hs.le)),
      (div_lt_iff₀ hs).mp (Nat.lt_floor_add_one _)⟩
  have h₁ := hu x hx
  have h₂ := hu y hy
  rw [h] at h₁
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem count_fibres {α β : Type} [DecidableEq β] (f : α → β) (S : Finset α) (T : Finset β)
    {B : ℝ} (hf : ∀ x ∈ S, f x ∈ T)
    (hc : ∀ t ∈ T, ((S.filter fun x => f x = t).card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ T.card * B := by
  rw [card_eq_sum_card_fiberwise hf, Nat.cast_sum]
  exact (sum_le_sum hc).trans (by simp)

theorem Form.cover (Q : Form) {c z : Vec ℝ} {R r s B : ℝ} {S : Finset (Vec ℤ)}
    (hR : 0 < R) (hs : 0 < s) (hr : s ≤ r) (hb : 0 ≤ B)
    (he : Sites Q c R z r S)
    (hc : ∀ (T : Finset (Vec ℤ)), T ⊆ S → ∀ a : Vec ℝ,
      (∀ x ∈ T, InCube a s x) → (T.card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ 150 * (r/s)^2 * B := by
  let v := offset c
  have hf (x : Vec ℤ) : ∃ j, Facet Q (v x) j := by
    obtain ⟨j,_,h⟩ := exists_max_image univ (fun i => |Q.grad (v x) i|) univ_nonempty
    exact ⟨j,fun i => h i (mem_univ i)⟩
  choose j hj using hf
  let key : Vec ℤ → Fin 3 × Bool × (Fin 2 → ℕ) := fun x =>
    (j x,decide (0 ≤ Q.grad (v x) (j x)),fun k =>
      bin (z ((j x).succAbove k)) r s (x ((j x).succAbove k)))
  let N := ⌊4*r/s⌋₊ + 1
  let T : Finset (Fin 3 × Bool × (Fin 2 → ℕ)) :=
    univ ×ˢ univ ×ˢ box (fun _ : Fin 2 => range N)
  have hkey (x) (hx : x ∈ S) : key x ∈ T := by
    refine mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_univ _,mem_box.mpr ?_⟩⟩
    exact fun k => mem_range.mpr (Nat.lt_succ_of_le (bin_le hs ((he _ hx).2 _)))
  have hn (x) (hx : x ∈ S) : v x ≠ 0 := by
    intro h
    have hh : Q.q (v x) = R^2 := (he _ hx).1
    rw [h,Q.q_zero] at hh
    exact (sq_pos_of_pos hR).ne hh
  have hdiam (x y) (hx : x ∈ S) (hy : y ∈ S) (hk : key x = key y) :
      InCube (fun i => (x i : ℝ)) s y := by
    have hji : j x = j y := congrArg Prod.fst hk
    have hy' : Facet Q (v y) (j x) := hji.symm ▸ hj y
    have hsgn : 0 ≤ Q.grad (v x) (j x) ↔ 0 ≤ Q.grad (v y) (j x) := by
      have hi := congrArg (fun t => t.2.1) hk
      simpa [key,← hji] using hi
    have hd (i : Fin 2) : |v y ((j x).succAbove i) - v x ((j x).succAbove i)| ≤ s/2 := by
      simp only [v,offset,sub_sub_sub_cancel_right]
      apply same_bin hs ((he _ hx).2 _) ((he _ hy).2 _)
      simpa [key,← hji] using congrArg (fun t => t.2.2 i) hk
    have heq : Q.q (v x) = Q.q (v y) := (he _ hx).1.trans (he _ hy).1.symm
    intro i
    simpa only [v,offset,sub_sub_sub_cancel_right] using
      face_diameter heq (hn _ hx) (hn _ hy) (hj x) hy' hsgn hs.le hd i
  have hn' : (T.card : ℝ) ≤ 150 * (r/s)^2 := by
    have ht : T.card = 3 * (2 * N^2) := by simp [T,card_box]
    have hl := (one_le_div hs).mpr hr
    have hu : (N : ℝ) ≤ 5 * (r/s) := by
      have hf := Nat.floor_le (show 0 ≤ 4*r/s from div_nonneg
        (mul_nonneg (by norm_num) (hs.le.trans hr)) hs.le)
      unfold N
      push_cast
      conv_rhs at hf => rw [mul_div_assoc]
      linarith
    rw [ht]
    push_cast
    nlinarith [pow_le_pow_left₀ (Nat.cast_nonneg _) hu 2]
  refine (count_fibres key S T hkey ?_).trans (mul_le_mul_of_nonneg_right hn' hb)
  intro t _
  let U := S.filter fun x => key x = t
  rcases U.eq_empty_or_nonempty with h₀ | ⟨x,hx⟩
  · change (U.card : ℝ) ≤ B
    simpa [h₀] using hb
  obtain ⟨hx,hxt⟩ := mem_filter.mp hx
  apply hc U (filter_subset _ _) (fun i => (x i : ℝ))
  intro y hy
  obtain ⟨hy,hyt⟩ := mem_filter.mp hy
  exact hdiam x y hx hy (hxt.trans hyt.symm)

end BeyondBox.SphereCaps
