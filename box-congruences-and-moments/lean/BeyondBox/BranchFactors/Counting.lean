module

public import BeyondBox.BranchFactors.Cutoff
public import Mathlib.Data.Set.Finite.Basic

/-!
# Counting all discriminant-bounded parameters and the discarded range
-/

@[expose] public section

noncomputable section

open Finset Real Filter BoxMoments.Geometry
open scoped Classical

namespace BeyondBox.BranchFactors

variable {τ ι : Type*} [Fintype ι] {A : Reduced τ} {pairs : Datum → Prop} {m B : ℕ}

theorem Reduced.finite_ball (A : Reduced τ) (H : ℝ) : {t | A.h t ≤ H}.Finite := by
  obtain ⟨N,hN⟩ := A.finite H
  by_contra h
  obtain ⟨S,hs,hc⟩ := Set.Infinite.exists_subset_card_eq h (N+1)
  have := hN S fun _ ht => hs ht
  omega

namespace Cover

variable (G : Cover A ι m B) (hv : Truncated pairs) (M : Models pairs A)

include hv M in
/-- In particular this holds at every finite discriminant bound. -/
theorem finite_disc (X : ℝ) : {t | (G.disc t:ℝ) ≤ X}.Finite := by
  obtain ⟨D,_,hd⟩ := height_envelope (M.line.pointwise hv) G.hyperbolic G.cost_pos
  obtain ⟨T,h,hT,hX⟩ := (hd.and ((eventually_ge_atTop 1).and
    (eventually_ge_atTop X))).exists
  have hb : B ≠ 0 := ((Nat.zero_le _).trans_lt G.branch.hyperbolic).ne'
  apply (A.finite_ball (T^D)).subset
  intro t ht
  change (G.disc t:ℝ) ≤ X at ht
  have hp : 0 < T := zero_lt_one.trans_le hT
  exact h t (A.h_one t) (G.lower hp (ht.trans (hX.trans (le_self_pow₀ hT hb))))

def discBall (X : ℝ) := (G.finite_disc hv M X).toFinset

@[simp] theorem mem_discBall (X : ℝ) (t : τ) :
    t ∈ G.discBall hv M X ↔ (G.disc t : ℝ) ≤ X :=
  (G.finite_disc hv M X).mem_toFinset

def discarded (X : ℝ) : Finset τ :=
  let T := X ^ (B⁻¹:ℝ)
  (G.discBall hv M X).filter fun t =>
    T ^ ((1:ℝ)+1/500) < A.h t ∨ T ^ ((1:ℝ)/100) < A.K t

theorem mem_discarded (X : ℝ) (t : τ) :
    t ∈ G.discarded hv M X ↔ (G.disc t:ℝ) ≤ X ∧
      ((X ^ (B⁻¹:ℝ)) ^ ((1:ℝ)+1/500) < A.h t ∨
       (X ^ (B⁻¹:ℝ)) ^ ((1:ℝ)/100) < A.K t) := by
  simp [discarded]

/-- A simultaneous error bound in the original discriminant parameter.
All elements of the actual finite set satisfy the discriminant constraint. -/
theorem discarded_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      ((G.discarded hv M X).card:ℝ) ≤ C * X^((2-(1-2*(m:ℝ)/B)/2000)/B) := by
  let a := fun T : ℝ => T ^ ((1:ℝ)+1/500)
  let b := fun T : ℝ => T ^ ((1:ℝ)/100)
  let U := fun T : ℝ => (G.discBall hv M (T^B)).filter fun t => a T < A.h t
  let V := fun T : ℝ => (G.discBall hv M (T^B)).filter fun t =>
    A.h t ≤ a T ∧ b T < A.K t
  obtain ⟨C,hC,hu⟩ := G.height_discard (S := U) hv M (by
    apply Eventually.of_forall
    intro T t ht
    obtain ⟨hx,hy⟩ := mem_filter.mp ht
    exact ⟨hy,(G.mem_discBall hv M _ t).mp hx⟩)
  obtain ⟨D,hD,hv'⟩ := k_discard (S := V) hv M
    (Eventually.of_forall fun _ _ ht => (mem_filter.mp ht).2) (1/2000) (by norm_num)
  have hb : 0 < B := (Nat.zero_le _).trans_lt G.branch.hyperbolic
  have ht := tendsto_rpow_atTop (by positivity : 0 < (B⁻¹:ℝ))
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  filter_upwards [eventually_ge_atTop 0,ht.eventually hu,ht.eventually hv',
    ht.eventually (eventually_ge_atTop 1)] with X hx h₁ h₂ h₃
  let T := X ^ (B⁻¹:ℝ)
  have he : T ^ B = X := rpow_inv_natCast_pow hx hb.ne'
  have hsub : G.discarded hv M X ⊆ U T ∪ V T := by
    intro t h
    obtain ⟨hd,hor⟩ := (G.mem_discarded hv M X t).mp h
    have hx : t ∈ G.discBall hv M (T^B) := (G.mem_discBall hv M _ t).mpr (hd.trans he.ge)
    rcases lt_or_ge (a T) (A.h t) with ha|ha
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,ha⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,ha,hor.resolve_left ha.not_gt⟩)
  have hcard : ((G.discarded hv M X).card:ℝ) ≤ ((U T).card:ℝ) + (V T).card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hg : (2:ℝ)+2*(1/500)-1/100+1/2000 ≤ 2-(1-2*(m:ℝ)/B)/2000 := by
    linarith [show 0 ≤ 2*(m:ℝ)/B by positivity]
  rw [div_eq_inv_mul,rpow_mul hx,add_mul]
  exact hcard.trans (add_le_add h₁
    (h₂.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h₃ hg) hD)))

end Cover

end BeyondBox.BranchFactors
