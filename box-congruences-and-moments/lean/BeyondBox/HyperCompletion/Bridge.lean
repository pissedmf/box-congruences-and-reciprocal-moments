module

public import BeyondBox.HyperCompletion.Base
public import BoxMoments.Counting.Products
public import BoxMoments.Counting.Endpoint

/-!
# From the library product estimate to the exact C02 box hypothesis
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Pairs.Size BeyondBox.Pairs.Targets
open scoped Classical

namespace BeyondBox.HyperCompletion

/-- The two linear factors of the established product estimate. -/
def TwoFactorInput : Prop := ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 1 ≤ A ∧
  BoxMoments.ProductBound (fun _ : Fin 2 => 1) ε A

def boxCount {m : ℕ} (c x y : ZMod m) (U V : ℕ) : ℝ :=
  ((segmentN U ×ˢ segmentN V).filter fun p =>
    (x + (p.1 : ZMod m)) * (y + (p.2 : ZMod m)) = c).card

private theorem product_count {m : ℕ} [NeZero m] (hm : 1 < m)
    {ε A : ℝ} (h : BoxMoments.ProductBound (fun _ : Fin 2 => 1) ε A)
    {c : ZMod m} (hc : IsUnit c) (x y : ZMod m)
    {U V : ℕ} (hU : 0 < U) (hV : 0 < V) :
    boxCount c x y U V ≤ A * ((U : ℝ)*V)^ε * max 1 ((U : ℝ)*V/m) := by
  let a (i : Fin 2) : ℤ := if i = 0 then x.val else y.val
  let H (i : Fin 2) : ℕ := if i = 0 then U else V
  let f (p : ℕ × ℕ) (i : Fin 2) : ℤ := a i + if i = 0 then (p.1 : ℤ) else (p.2 : ℤ)
  have hvol : BoxMoments.volume H = (U : ℝ)*V := by
    rw [BoxMoments.volume, BoxMoments.vol, Fin.prod_univ_two]
    rfl
  have hp (i : Fin 2) : 0 < H i := by unfold H; split <;> assumption
  rw [← hvol]
  refine le_trans ?_ (BoxMoments.modular_hyperbola h hm hc a hp)
  unfold boxCount
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn f
  · intro p hP
    obtain ⟨hp, he⟩ := mem_filter.mp hP
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    have hu' := mem_Icc.mp hu
    have hv' := mem_Icc.mp hv
    refine mem_filter.mpr ⟨BoxMoments.mem_sites.mpr ?_, ?_⟩
    · intro i
      rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl <;>
        simp [BoxMoments.interval, a, f, H] <;> omega
    · rw [BoxMoments.residueProduct, Fin.prod_univ_two]
      simpa [a, f] using he
  · intro p _ s _ he
    have h₁ := congrFun he 0
    have h₂ := congrFun he 1
    simp [f] at h₁ h₂
    exact Prod.ext h₁ h₂

/-- Every fixed positive power version follows directly from the library bound. -/
theorem TwoFactorInput.bound (h : TwoFactorInput) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ BoxBound (fun m => A * (m : ℝ)^ε) := by
  obtain ⟨A, hA, hp⟩ := h _ (half_pos hε)
  refine ⟨A, hA, ?_⟩
  intro m _ hm c x y hc U V hu hv
  have hA' := zero_le_one.trans hA
  change boxCount c x y U V ≤ _
  rcases Nat.eq_zero_or_pos U with rfl | hU
  · simp [boxCount, segmentN]
    positivity
  rcases Nat.eq_zero_or_pos V with rfl | hV
  · simp [boxCount, segmentN]
    positivity
  refine (product_count hm hp hc x y hU hV).trans ?_
  have he : ((U : ℝ)*V)^(ε/2) ≤ (m : ℝ)^ε := by
    have hle : (U : ℝ)*V ≤ (m : ℝ)^2 := by rw [sq]; gcongr
    have hx := Real.rpow_le_rpow (by positivity) hle (half_pos hε).le
    rw [← Real.rpow_natCast_mul (Nat.cast_nonneg m), Nat.cast_ofNat,
      show 2 * (ε/2) = ε by ring] at hx
    exact hx
  exact mul_le_mul (mul_le_mul_of_nonneg_left he hA')
    (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left zero_le_one))
    (by positivity) (by positivity)

/-- Normalize every translated count before taking a common loss in m. -/
private def ratios (m : ℕ) : Set ℝ :=
  {r | r = 1 ∨ (1 < m ∧ ∃ c x y : ZMod m, IsUnit c ∧ ∃ U V : ℕ, U ≤ m ∧ V ≤ m ∧
    r = boxCount c x y U V / (1 + (U : ℝ)*V/m))}

private theorem ratios_bound {m : ℕ} (hm : 1 ≤ m) {ε A : ℝ}
    (hε : 0 < ε) (hA : 1 ≤ A) (h : BoxBound (fun m => A * (m : ℝ)^ε)) :
    ∀ r ∈ ratios m, r ≤ A * (m : ℝ)^ε := by
  rintro r (rfl | ⟨hm', c, x, y, hc, U, V, hu, hv, rfl⟩)
  · exact one_le_mul_of_one_le_of_one_le hA
      (Real.one_le_rpow (Nat.one_le_cast.mpr hm) hε.le)
  have : NeZero m := ⟨Nat.ne_of_gt hm⟩
  exact (div_le_iff₀ (by positivity)).mpr (h m hm' c x y hc U V hu hv)

/-- Link the C02 hypothesis to Corollary 1.2 of Box Congruences. -/
theorem TwoFactorInput.BH (h : TwoFactorInput) : HyperCompletion.BH := by
  have hb (m : ℕ) (hm : 1 ≤ m) : BddAbove (ratios m) := by
    obtain ⟨A, hA, hp⟩ := h.bound zero_lt_one
    exact ⟨A * (m : ℝ)^(1 : ℝ), fun r hr => ratios_bound hm zero_lt_one hA hp r hr⟩
  have h1 (m : ℕ) : (1 : ℝ) ∈ ratios m := Or.inl rfl
  refine ⟨fun m => sSup (ratios m), ⟨fun m hm => le_csSup (hb m hm) (h1 m), ?_⟩, ?_⟩
  · intro ε hε
    obtain ⟨A, hA, hp⟩ := h.bound hε
    refine ⟨A, zero_lt_one.trans_le hA, fun m hm =>
      csSup_le ⟨1, h1 m⟩ (ratios_bound hm hε hA hp)⟩
  · intro m _ hm c x y hc U V hu hv
    change boxCount c x y U V ≤ _
    exact (div_le_iff₀ (by positivity)).mp (le_csSup (hb m hm.le)
      (Or.inr ⟨hm, c, x, y, hc, U, V, hu, hv, rfl⟩))

/-- The strict leading-coefficient input used by the existing two-list theorems
also suffices for these translated boxes. -/
theorem twoFactor_of_strict
    (h : BoxMoments.Leading.StrictRanges (fun _ : Fin 2 => 1)) : TwoFactorInput := by
  intro ε hε
  have hd : ∀ _ : Fin 2, 0 < (1 : ℕ) := fun _ => zero_lt_one
  obtain ⟨K, hk⟩ := BoxMoments.Leading.tiled_endpoint hd h (le_refl (1 : ℝ)) hε
  refine ⟨max 1 K, le_max_left _ _, ?_⟩
  intro q hq P c hp he hc a H hH E hs hx
  refine (BoxMoments.products_of_leading hd hk q hq P c hp he hc a H hH E hs hx).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (BoxMoments.volume_nonneg _) _))
    ((zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_left _ _))

theorem BH_of_strict (h : BoxMoments.Leading.StrictRanges (fun _ : Fin 2 => 1)) : BH :=
  (twoFactor_of_strict h).BH

end BeyondBox.HyperCompletion
