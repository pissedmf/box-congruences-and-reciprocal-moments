module

public import BeyondBox.TwistLong.Content
public import BeyondBox.TwistExtended.Basic
public import BeyondBox.TwistFrames.Growth

/-!
# Uniform multiplicity of a fixed primitive direction and content
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Classical

namespace BeyondBox.TwistLong

open BeyondBox.TwistFrames BeyondBox.TwistDirections BeyondBox.TwistExtended

variable {A B : ℤ} {X η M : ℝ} {hd : 4*A^3+27*B^2 ≠ 0}

private theorem quartic_size (A B : ℤ) (w : Vec) :
    ((Q A B w).natAbs : ℝ) ≤ coeff A B * H w ^ 4 := by
  have hb : (w.2.natAbs : ℝ) ≤ H w := by simp [H]
  rw [Q, Int.natAbs_mul, Nat.cast_mul]
  refine (mul_le_mul hb (G_bound A B w) (Nat.cast_nonneg _) (H_nonneg w)).trans_eq ?_
  ring

private theorem size_index (hx : 1 ≤ X) (hc : coeff A B ≤ X)
    {v : Vec} {i : ℕ} (hi : 0 < i) (hv : H (scale i v) ≤ Real.sqrt X) :
    ((i * (Q A B v).natAbs : ℕ) : ℝ) ≤ (X ^ 2) ^ 2 := by
  have hx' := zero_le_one.trans hx
  have hq : i * (Q A B v).natAbs ≤ (Q A B (scale i v)).natAbs := by
    rw [q_scale, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.mul_le_mul_right _ (le_self_pow₀ hi (by decide : 4 ≠ 0))
  have h4 : H (scale i v)^4 ≤ X^2 := by
    refine (pow_le_pow_left₀ (H_nonneg _) hv 4).trans_eq ?_
    rw [show 4 = 2 * 2 by decide, pow_mul, Real.sq_sqrt hx']
  refine (Nat.cast_le.mpr hq).trans ((quartic_size A B _).trans ?_)
  rw [pow_two (X^2)]
  exact mul_le_mul (hc.trans (le_self_pow₀ hx (by decide : 2 ≠ 0))) h4
    (by have := H_nonneg (scale i v); positivity) (sq_nonneg _)

/-- For fixed index divisibility there are at most three subpower costs.
They count the full modulus, its marked divisor and the projective root. -/
private theorem bounded_labels (Z : Allowance A B η (X^2) M)
    {S T : Finset (Item hd)} (R : Regular hd X S) (ts : T ⊆ S)
    {N : ℕ} (hn : 0 < N) (hs : (N : ℝ) ≤ (X^2)^2)
    (hu : ∀ x ∈ T, u hd x ∣ N) : (T.card : ℝ) ≤ M^3 := by
  let Y := N.divisors.sigma fun d => N.divisors ×ˢ rootSet A B d
  let f := fun x : Item hd => (⟨u hd x, x.2.1, x.2.2⟩ : Σ _ : ℕ, ℕ × Root)
  have inj : Set.InjOn f T := by
    intro x hx y hy he
    exact R.injective (ts hx) (ts hy)
      (congrArg (fun z : Σ _ : ℕ, ℕ × Root => (z.1, z.2)) he)
  have hm : Set.MapsTo f T Y := by
    intro x hx
    have hdv : x.2.1 ∣ N := (dvd_mul_left x.2.1 _).trans (hu x hx)
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hu x hx, hn.ne'⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hdv, hn.ne'⟩,
        root_mem.mpr (R.root x (ts hx))⟩⟩
  have hm0 := Z.pos
  have hdN := Z.divisors N hn hs
  refine (Nat.cast_le.mpr (card_le_card_of_injOn f hm inj)).trans ?_
  unfold Y
  rw [card_sigma, Nat.cast_sum]
  calc
    _ ≤ ∑ _ ∈ N.divisors, M * M := by
      apply sum_le_sum
      intro d hd'
      have hdv := (Nat.mem_divisors.mp hd').1
      have hr := Z.roots d (Nat.pos_of_dvd_of_pos hdv hn)
        ((Nat.cast_le.mpr (Nat.le_of_dvd hn hdv)).trans hs)
      rw [card_product, Nat.cast_mul]
      exact mul_le_mul hdN hr (Nat.cast_nonneg _) hm0.le
    _ ≤ M ^ 3 := by
      rw [sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hdN (by positivity : 0 ≤ M * M)).trans_eq (by ring)

structure Shortest (hd : 4*A^3+27*B^2 ≠ 0) (x : Item hd) (v : Vec) (i : ℕ) : Prop where
  pos : 0 < i
  prim : VPrim v
  nz : Q A B v ≠ 0
  span : Span (u hd x) x.2.2 (scale i v)
  height : H (scale i v) = TwistExtended.lam hd x

theorem multiplicity (hx : 1 ≤ X) (hc : coeff A B ≤ X)
    (Z : Allowance A B η (X^2) M) {S : Finset (Item hd)} (R : Regular hd X S)
    {t : Item hd → Vec} {e : Item hd → ℕ}
    (ht : ∀ x ∈ S, Shortest hd x (t x) (e x)) (v : Vec) (i : ℕ) :
    ((S.filter fun x => t x = v ∧ e x = i).card : ℝ) ≤ M^3 := by
  let T := S.filter fun x => t x = v ∧ e x = i
  have hs : T ⊆ S := filter_subset _ _
  have hh (x) (h : x ∈ T) : Shortest hd x v i := by
    obtain ⟨hx, hv, he⟩ := mem_filter.mp h
    rw [← hv, ← he]
    exact ht x hx
  by_cases h : T.Nonempty
  · obtain ⟨x, h⟩ := h
    have D := hh x h
    have hv : H (scale i v) ≤ Real.sqrt X :=
      D.height.trans_le ((lam_upper (R.root x (hs h))).trans (R.small x (hs h)))
    have hn := Nat.mul_pos D.pos (Int.natAbs_pos.mpr D.nz)
    exact bounded_labels Z R hs hn (size_index hx hc D.pos hv)
      (fun y hy => index_dvd (R.root y (hs hy)) (hh y hy).span)
  · change (T.card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
    exact pow_nonneg Z.pos.le _

end BeyondBox.TwistLong
