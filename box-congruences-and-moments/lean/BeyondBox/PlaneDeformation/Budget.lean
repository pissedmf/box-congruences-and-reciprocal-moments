module

public import BeyondBox.PlaneDeformation.Series

/-!
# Counting marked and frozen equations
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.PlaneDeformation

open Contact
open BoxMoments.Dimension (Family)

variable {k : Type} [Field k] {D : Index → Type} [∀ i, Fintype (D i)]
  {r N d E L : ℕ} {θ μ : Index → ℝ} {n : Index → ℕ} {δ ζ : ℝ}
  {A : Family k}

structure Margin (δ ζ : ℝ) (d L N : ℕ) : Prop where
  positive : 0 < ζ
  small : 4 * ζ ≤ δ
  one : ζ < 1
  degree : (d+1:ℝ) ≤ ζ * N
  ratio : L ≤ N

theorem margin (hδ : 0 < δ) : ∃ ζ : ℝ, 0 < ζ ∧ ζ < 1 ∧
    ∀ d L : ℕ, ∃ N, Margin δ ζ d L N := by
  let ζ := min (δ/8) (1/2)
  have hζ : 0 < ζ := by unfold ζ; positivity
  have hu : ζ ≤ 1/2 := min_le_right _ _
  refine ⟨ζ,hζ,by linarith,fun d L => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_gt ((d+1:ℝ)/ζ)
  refine ⟨max m L,hζ,?_,by linarith,?_,le_max_right _ _⟩
  · linarith only [show ζ ≤ δ/8 from min_le_left _ _,hδ]
  rw [mul_comm,← div_le_iff₀ hζ]
  exact hm.le.trans (Nat.cast_le.mpr (le_max_left _ _))

theorem Margin.terms (H : Margin δ ζ d L N) {m b : ℕ} (hm : N*b < m) :
    L*b < m ∧ d*b < ⌈ζ*m⌉₊ ∧ ⌈ζ*m⌉₊ ≤ m ∧
      2*((b:ℝ) + ⌈ζ*m⌉₊) ≤ δ*m + 2 := by
  have h₁ := mul_le_mul_of_nonneg_right H.degree (Nat.cast_nonneg (α := ℝ) b)
  rw [mul_assoc,← Nat.cast_mul] at h₁
  have h₂ := h₁.trans_lt (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hm) H.positive)
  have h₃ : (b:ℝ) < ζ*m := by
    linarith only [h₂,mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (Nat.cast_nonneg b)]
  refine ⟨(Nat.mul_le_mul_right _ H.ratio).trans_lt hm,?_,
    Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg _) H.one.le),?_⟩
  · apply (Nat.cast_lt (α := ℝ)).mp
    rw [Nat.cast_mul]
    linarith only [h₂,Nat.cast_nonneg (α := ℝ) b,Nat.le_ceil (ζ*m)]
  have h₄ := Nat.ceil_lt_add_one (mul_nonneg H.positive.le (Nat.cast_nonneg (α := ℝ) m))
  linarith only [h₃,h₄,mul_le_mul_of_nonneg_right H.small (Nat.cast_nonneg (α := ℝ) m)]

namespace Jets

variable (J : Jets k D r N n θ μ) (Y : Variables A D) (l : J.C → ℕ)

theorem count :
    ((Y.cut (J.conditions l)).count:ℝ) = A.count +
      (r:ℝ) * (∑ i, (n i:ℝ) * marks (μ i)) +
      2 * ∑ c, ((J.b c : ℝ) + l c) := by
  change (Fintype.card (Fin A.count ⊕ Σ i, J.Cost l i):ℝ) = _
  simp only [Cost,Marks,Fintype.card_sum,Fintype.card_sigma,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_add,Nat.cast_sum,Nat.cast_mul,sum_add_distrib,
    sum_const,card_univ,Index,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  rw [mul_sum _ _ (r:ℝ)]
  ring

variable {F : ℝ} {s : ℕ}

theorem spent (h : Margin δ ζ d L N) (hc : Fintype.card J.C ≤ r*s)
    (hm : ∑ c, (J.m c:ℝ) ≤ r*F) (hδ : 0 < δ) :
    ((Y.cut (J.conditions fun c => ⌈ζ*J.m c⌉₊)).count:ℝ) +
      δ * ∑ c, (J.m c:ℝ) ≤ A.count + cost r n μ + r * (∑ i, (n i:ℝ)) +
        2*(r:ℝ)*s + 2*r*δ*F := by
  rw [count]
  have ht := sum_le_sum (s := univ) fun c _ => (h.terms (J.live c)).2.2.2
  rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum,← mul_sum] at ht
  have hc' : (Fintype.card J.C:ℝ) ≤ (r:ℝ)*s := by exact_mod_cast hc
  have hcost := mark_cost r n μ
  linarith only [hcost,hc',ht,mul_le_mul_of_nonneg_left hm hδ.le]

end Jets

end BeyondBox.PlaneDeformation
