module

public import BeyondBox.UniformLittlewood.Bilinear

/-!
# C10. A deterministic bound uniform over all allowed prime sets
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.UniformLittlewood

section Hits

open Real
open Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler

variable {A : Finset ℕ} {X x γ M Y : ℝ}

theorem product_hit (hA : A.Nonempty) (hM : 0 < M) (hX : (A.card:ℝ) ≤ X)
    (hM' : 1 ≤ M)
    (h : ∀ H : ℕ, (H:ℝ) ≤ X → 1 ≤ H → costSum A x γ H ≤ M * H * A.card) :
    ∃ v ∈ A ×ˢ A, ‖(productPhase x γ v : UnitAddCircle)‖ < 12*M/A.card := by
  have hk : 0 < (A.card:ℝ) := by exact_mod_cast card_pos.mpr hA
  let Y := (A.card:ℝ)/(12*M)
  have hY : 0 < Y := by unfold Y; positivity
  have he : 12*M/(A.card:ℝ) = Y⁻¹ := by unfold Y; rw [inv_div]
  rw [he]
  by_cases hY' : 2 ≤ Y
  · by_contra! hn
    have hmiss := card_le_six_mul_sum_fourierChar_of_dist_ge hY' (A ×ˢ A) (productPhase x γ)
      (by intro v hv; rw [dist_zero_right]; exact hn v hv)
    rw [card_product,Nat.cast_mul] at hmiss
    change (A.card:ℝ)*A.card ≤ 6*costSum A x γ ⌊Y⌋₊ at hmiss
    have hYk : Y ≤ A.card := by
      unfold Y
      exact div_le_self hk.le (by linarith)
    have hH := Nat.floor_le hY.le
    have h₁ : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by push_cast; linarith)
    have hh := h ⌊Y⌋₊ (hH.trans (hYk.trans hX)) h₁
    have hb : (⌊Y⌋₊:ℝ) * (12*M) ≤ A.card := (le_div_iff₀ (by positivity)).mp hH
    linarith [mul_le_mul_of_nonneg_right hb hk.le, mul_pos hk hk]
  · obtain ⟨a,ha⟩ := hA
    refine ⟨(a,a),mem_product.mpr ⟨ha,ha⟩,?_⟩
    have hb := AddCircle.norm_le_half_period 1 (x := (productPhase x γ (a,a):UnitAddCircle))
      one_ne_zero
    rw [abs_one] at hb
    exact hb.trans_lt (by rw [← one_div]; exact one_div_lt_one_div_of_lt hY (lt_of_not_ge hY'))

def available (S : Set ℕ) (X : ℝ) : Finset ℕ :=
  (Icc 1 ⌊X⌋₊).filter fun a => X/2 ≤ (a:ℝ) ∧ Supported S a

theorem available_spec {S : Set ℕ} {a : ℕ} (ha : a ∈ available S X) :
    0 < a ∧ (a:ℝ) ≤ X ∧ X/2 ≤ (a:ℝ) ∧ Supported S a := by
  obtain ⟨hm,hl,hs⟩ := mem_filter.mp ha
  obtain ⟨ha₀,ha₁⟩ := mem_Icc.mp hm
  exact ⟨ha₀,(Nat.le_floor_iff' (by omega)).mp ha₁,hl,hs⟩

theorem available_card {S : Set ℕ} (hX : 0 ≤ X) :
    ((available S X).card:ℝ) ≤ X := by
  have h := card_le_card (show available S X ⊆ Icc 1 ⌊X⌋₊ from filter_subset _ _)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at h
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le hX)

theorem U_of_hit {S : Set ℕ} {r : ℝ} (hX : 1 ≤ X) {v : ℕ × ℕ}
    (hv : v ∈ available S X ×ˢ available S X)
    (hh : ‖(productPhase x γ v : UnitAddCircle)‖ < r) :
    U S (X^2) x γ ≤ 4*r := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp hv
  obtain ⟨ha,haX,hXa,hsa⟩ := available_spec h₁
  obtain ⟨hb,hbX,hXb,hsb⟩ := available_spec h₂
  have hn := Nat.mul_pos ha hb
  have hX' := zero_lt_one.trans_le hX
  have hu : (↑(v.1*v.2):ℝ) ≤ X^2 := by
    rw [Nat.cast_mul,sq]
    exact mul_le_mul haX hbX (by positivity) hX'.le
  have hl : X^2 * weight S (v.1*v.2) ≤ 4 := by
    rw [weight_eq_inv hn (supported_mul hsa hsb),Nat.cast_mul,← div_eq_mul_inv,
      div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul hXa hXb (by positivity) (by positivity)]
  refine (U_le hn hu).trans (mul_le_mul hl ?_ (norm_nonneg _) (by norm_num))
  rw [Nat.cast_mul]
  exact hh.le

end Hits

section Effective

open Real Filter

/-- The coefficient has a uniform lower bound of type `τ`. -/
def FiniteType (x τ : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, 0 < k → c/(k:ℝ)^τ ≤ ‖((k*x:ℝ):UnitAddCircle)‖

variable {τ x ε : ℝ}

theorem exponent_nonneg (hτ : 1 ≤ τ) (he : 0 < ε) : 0 ≤ exponent τ ε := by
  have h : 1/(2*τ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  unfold exponent
  linarith

/-- The implicit constant depends only on the type parameters and epsilon.
The product set is used with multiplicity, so it can be much smaller than `K²`. -/
theorem deterministic (hτ : 1 ≤ τ) (hx : FiniteType x τ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Set ℕ) (X : ℝ), (available S X).Nonempty →
      Worst S (X^2) x ≤ C / (available S X).card * X^exponent τ ε := by
  obtain ⟨c,hc,hx⟩ := hx
  let δ := min 1 (ε/2)
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hδ' : δ ≤ 1 := min_le_left _ _
  have he' : 3*δ ≤ 2*ε := by have : δ ≤ ε/2 := min_le_right _ _; linarith
  have h₀ : 0 < min c 1 := lt_min hc one_pos
  have hx' (k : ℕ) (hk : 0 < k) :
      min c 1 / (k:ℝ)^τ ≤ ‖((k*x:ℝ):UnitAddCircle)‖ :=
    (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans (hx k hk)
  let D := averageConstant (min c 1) δ
  have hd : 1 ≤ D := le_add_of_nonneg_left (rowConstant_pos h₀ hδ).le
  have hd' := zero_lt_one.trans_le hd
  refine ⟨48*D,by positivity,?_⟩
  intro S X hA
  have hX : 1 ≤ X := by
    obtain ⟨a,ha⟩ := hA
    obtain ⟨ha₀,haX,_⟩ := available_spec ha
    exact (show (1:ℝ) ≤ a by exact_mod_cast ha₀).trans haX
  let M := D * X^exponent τ ε
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le hd
    (one_le_rpow hX (exponent_nonneg hτ he))
  apply Worst_le
  intro γ
  have havg (H : ℕ) (hH : (H:ℝ) ≤ X) (hH' : 1 ≤ H) :
      costSum (available S X) x γ H ≤ M * H * (available S X).card := by
    refine (average_bound hX hH hH' hτ h₀ (min_le_right _ _) hδ hδ' he'
      (fun a ha => ⟨(available_spec ha).1,(available_spec ha).2.1⟩) hx').trans_eq ?_
    unfold M D
    ring
  obtain ⟨v,hv,hv'⟩ := product_hit hA (zero_lt_one.trans_le hM)
    (available_card (zero_le_one.trans hX)) hM havg
  refine (U_of_hit hX hv hv').trans_eq ?_
  unfold M
  ring

end Effective

end BeyondBox.UniformLittlewood
