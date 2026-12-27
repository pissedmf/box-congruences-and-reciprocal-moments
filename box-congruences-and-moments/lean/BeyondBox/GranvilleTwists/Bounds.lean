module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Data.Set.Finite.Lattice

/-!
# Finite unions of exceptional loci
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.GranvilleTwists

/-- The two uses are the linear height bound on a fixed double cover
and a polynomial in the logarithm of the discriminant. -/
structure Rate where
  f : ℕ → ℝ → ℝ
  one : ∀ a X, 1 ≤ X → 1 ≤ f a X
  mono : ∀ X, 1 ≤ X → Monotone (fun a ↦ f a X)

def linearRate : Rate where
  f _ X := X
  one _ _ h := h
  mono _ _ _ _ _ := le_rfl

def logRate : Rate where
  f a X := (1 + Real.log X)^a
  one _ _ h := one_le_pow₀ (le_add_of_nonneg_right (Real.log_nonneg h))
  mono _ h _ _ hab := pow_le_pow_right₀ (le_add_of_nonneg_right (Real.log_nonneg h)) hab

/-- A bound on all finite subfamilies, to avoid presupposing finiteness
at the start of a counting argument. -/
def CountBound {A : Type*} (R : Rate) (P : ℝ → A → Prop) (U : Set A) : Prop :=
  ∃ a : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ S : Finset A,
    (∀ x ∈ S, x ∈ U ∧ P X x) → (S.card : ℝ) ≤ C * R.f a X

variable {A I : Type*} {R : Rate} {P : ℝ → A → Prop} {U V : Set A}

theorem CountBound.finite (h : U.Finite) : CountBound R P U := by
  refine ⟨0, h.toFinset.card + 1, by positivity, ?_⟩
  intro X hX S hS
  have hsub : S ⊆ h.toFinset := fun x hx ↦ h.mem_toFinset.mpr (hS x hx).1
  have hn : (S.card:ℝ) ≤ h.toFinset.card := by exact_mod_cast card_le_card hsub
  exact (show (S.card:ℝ) ≤ h.toFinset.card + 1 by linarith).trans
    (le_mul_of_one_le_right (by positivity) (R.one _ _ hX))

theorem CountBound.mono (h : CountBound R P V) (hsub : U ⊆ V) : CountBound R P U := by
  obtain ⟨a,C,hC,h⟩ := h
  exact ⟨a,C,hC, fun X hX S hS ↦ h X hX S fun x hx ↦ ⟨hsub (hS x hx).1, (hS x hx).2⟩⟩

theorem CountBound.union (hu : CountBound R P U) (hv : CountBound R P V) :
    CountBound R P (U ∪ V) := by
  obtain ⟨a,C,hC,hu⟩ := hu
  obtain ⟨b,D,hD,hv⟩ := hv
  refine ⟨max a b, C + D, add_pos hC hD, ?_⟩
  intro X hX S hS
  have h₁ := hu X hX (S.filter (· ∈ U)) fun x hx ↦
    ⟨(mem_filter.mp hx).2, (hS x (mem_filter.mp hx).1).2⟩
  have h₂ := hv X hX (S.filter (· ∉ U)) fun x hx ↦
    ⟨(hS x (mem_filter.mp hx).1).1.resolve_left (mem_filter.mp hx).2,
      (hS x (mem_filter.mp hx).1).2⟩
  rw [← card_filter_add_card_filter_not (s := S) (· ∈ U), Nat.cast_add, add_mul]
  exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_left
    (R.mono X hX (le_max_left a b)) hC.le)) (h₂.trans (mul_le_mul_of_nonneg_left
    (R.mono X hX (le_max_right a b)) hD.le))

theorem CountBound.family (t : Finset I) (V : I → Set A)
    (h : ∀ i ∈ t, CountBound R P (V i)) : CountBound R P (⋃ i ∈ t, V i) := by
  induction t using Finset.induction_on with
  | empty =>
    apply CountBound.finite
    simp
  | @insert i t _ ih =>
    refine ((h i (mem_insert_self _ _)).union
      (ih fun j hj ↦ h j (mem_insert_of_mem hj))).mono ?_
    intro x hx
    obtain ⟨j,hj,hmem⟩ := Set.mem_iUnion₂.mp hx
    rcases mem_insert.mp hj with rfl | hj
    · exact Or.inl hmem
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j,hj,hmem⟩)

/-- An explicit elementary logarithm bound, also valid for exponent zero. -/
theorem log_power (r : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 1 ≤ T → (1 + Real.log T)^r ≤ C * T^δ := by
  by_cases hr : r = 0
  · exact ⟨1, one_pos, fun T hT ↦ by simpa [hr] using Real.one_le_rpow hT hδ.le⟩
  have hr' : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr
  let q := δ / r
  have hq : 0 < q := div_pos hδ hr'
  refine ⟨(1 + 1/q)^r, by positivity, ?_⟩
  intro T hT
  have ht : 0 < T := zero_lt_one.trans_le hT
  have hs : 1 ≤ T^q := Real.one_le_rpow hT hq.le
  have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht q)
  rw [Real.log_rpow ht] at hl
  have hlog : Real.log T ≤ 1/q*T^q := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hq]
    linarith
  have hsum : 1 + Real.log T ≤ (1 + 1/q)*T^q := by
    rw [add_mul,one_mul]
    exact add_le_add hs hlog
  have hp := pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg hT)) hsum r
  rw [mul_pow, ← Real.rpow_mul_natCast ht.le, show q*(r:ℝ) = δ from div_mul_cancel₀ _ hr'.ne'] at hp
  exact hp

theorem CountBound.linear (h : CountBound logRate P U) : CountBound linearRate P U := by
  obtain ⟨r,C,hC,h⟩ := h
  obtain ⟨D,hD,hd⟩ := log_power r (show (0:ℝ) < 1 by norm_num)
  refine ⟨0,C*D,mul_pos hC hD, ?_⟩
  intro X hX S hS
  have hl := hd X hX
  rw [Real.rpow_one] at hl
  rw [mul_assoc]
  exact (h X hX S hS).trans (mul_le_mul_of_nonneg_left hl hC.le)

end BeyondBox.GranvilleTwists
