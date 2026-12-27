module

public import BeyondBox.FieldProducts.Twists
public import Mathlib.Tactic.NormNum

/-!
# Discriminant estimates for independent factor covers
-/

@[expose] public section

noncomputable section

open Finset Function Filter Real
open scoped Classical

namespace BeyondBox.FieldProducts

variable {J : Type*} [Fintype J] {A K : J → Type*} {E Γ G : Type*}
  [Group Γ] [Group G] [Finite G]

/-- Coordinate discriminant bounds with normalized genera δ, and the
tensor-order upper bound when the joint image is full. -/
structure TensorBounds (d : ProductData J A K E Γ G) where
  m : ℝ
  mi : J → ℝ
  mpos : 0 < m
  mipos : ∀ j, 0 < mi j
  δ : J → ℝ
  δpos : ∀ j, 0 < 1 + δ j
  C : J → ℝ
  Cpos : ∀ j, 0 < C j
  disc : ∀ j, A j → ℝ
  nonneg : ∀ j x, 0 ≤ disc j x
  coordinate : ∀ j a, d.a₀ ≤ a → ∀ x ∈ d.s j a,
    disc j x ≤ C j * ((2 : ℝ) ^ a) ^ (2 * mi j * (1 + δ j))
  tensor : ∀ x, d.admissible x → Surjective (d.ρ x) →
    d.disc (d.composite x) ≤ ∏ j, (disc j (x j)) ^ (m / mi j)

namespace TensorBounds

variable {d : ProductData J A K E Γ G} (t : TensorBounds d)

/-- Cost of increasing one dyadic parameter. -/
def q (j : J) : ℝ := 2 * t.m * (1 + t.δ j)

def D : ℝ := ∏ j, t.C j ^ (t.m / t.mi j)

omit [Finite G] in
theorem q_pos (j : J) : 0 < t.q j :=
  mul_pos (mul_pos zero_lt_two t.mpos) (t.δpos j)

omit [Finite G] in
theorem D_pos : 0 < t.D := prod_pos fun j _ ↦ rpow_pos_of_pos (t.Cpos j) _

/-- The factor degrees cancel in the compositum height. -/
theorem cost (x : ∀ j, A j) (a : J → ℕ)
    (h : ∀ j, d.a₀ ≤ a j ∧ x j ∈ d.s j (a j)) :
    d.disc (d.composite x) ≤ t.D * ∏ j, ((2 : ℝ) ^ a j) ^ t.q j := by
  have admiss : d.admissible x := fun j ↦ ⟨a j, h j⟩
  apply (t.tensor x admiss (surj_of_tests _ (d.tests x admiss))).trans
  unfold D
  rw [← prod_mul_distrib]
  refine prod_le_prod₀ (fun j _ ↦ rpow_nonneg (t.nonneg _ _) _) fun j _ ↦ ?_
  have hm := t.mipos j
  have hle := t.coordinate j _ (h j).1 (x j) (h j).2
  apply (rpow_le_rpow (t.nonneg _ _) hle (div_pos t.mpos hm).le).trans
  rw [Real.mul_rpow (t.Cpos j).le (by positivity), ← rpow_mul (by positivity)]
  have he : 2 * t.mi j * (1 + t.δ j) * (t.m / t.mi j) = t.q j := by
    unfold q
    field_simp
  exact le_of_eq (by rw [he])

/-- Riemann--Hurwitz gives the coordinate-wise upper bound `hq`. -/
theorem common_cost {Q : ℝ} (hq : ∀ j, t.q j ≤ Q)
    (x : ∀ j, A j) (a : J → ℕ) (h : ∀ j, d.a₀ ≤ a j ∧ x j ∈ d.s j (a j)) :
    d.disc (d.composite x) ≤ t.D * ((2 : ℝ) ^ (∑ j, a j)) ^ Q := by
  apply (t.cost x a h).trans
  apply mul_le_mul_of_nonneg_left _ t.D_pos.le
  calc
    _ ≤ ∏ j, ((2 : ℝ) ^ a j) ^ Q := by
      exact prod_le_prod₀ (fun _ _ ↦ by positivity)
        (fun j _ ↦ rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (hq j))
    _ = _ := by
      have e (n : ℕ) : ((2 : ℝ) ^ n) ^ Q = ((2 : ℝ) ^ Q) ^ n := by
        rw [← rpow_natCast_mul (by norm_num : 0 ≤ (2 : ℝ)), mul_comm, rpow_mul
          (by norm_num : 0 ≤ (2 : ℝ)), rpow_natCast]
      simp_rw [e]
      rw [prod_pow_eq_pow_sum]

/-- The logarithmic lower estimate for the full field count. -/
theorem lower [Nonempty J] {Q : ℝ} (hQ : 0 < Q) (hq : ∀ j, t.q j ≤ Q) :
    ∃ c > (0 : ℝ), ∀ᶠ X : ℝ in atTop,
      c * X ^ (2 / Q) * (log X) ^ (Fintype.card J - 1) ≤ ((d.fields X).card : ℝ) := by
  refine dyadic_lower d.s (fun X ↦ ((d.fields X).card : ℝ))
    (M := d.multiplicity) (by norm_num : 1 < (2 : ℝ)) d.Cpos t.D_pos
    (by exact_mod_cast d.mult_pos) zero_lt_two hQ d.many d.sep ?_
  intro X s hs
  apply d.count
  intro x hx
  obtain ⟨a, ha, ha'⟩ := hs x hx
  exact ⟨fun j ↦ ⟨a j, ha j⟩, (t.common_cost hq x a ha).trans ha'⟩

end TensorBounds

end BeyondBox.FieldProducts

namespace BeyondBox.FieldProducts.TensorBounds

variable {J : Type*} [Fintype J] {A K : J → Type*} {E Γ G : Type*}
  [Group Γ] [Group G] [Finite G] {d : ProductData J A K E Γ G} (t : TensorBounds d)

def fixedCost (i : J) : ℝ :=
  t.D * ∏ j ∈ univ.erase i, ((2 : ℝ) ^ d.a₀) ^ t.q j

omit [Finite G] in
theorem fixedCost_pos (i : J) : 0 < t.fixedCost i :=
  mul_pos t.D_pos (prod_pos fun _ _ ↦ by positivity)

/-- Hold every other coordinate at the first available scale. -/
theorem vary_one (i : J) {a : ℕ} (ha : d.a₀ ≤ a) {X : ℝ}
    (hX : t.fixedCost i * ((2 : ℝ) ^ a) ^ t.q i ≤ X) :
    d.C * ((2 : ℝ) ^ a) ^ (2 : ℝ) ≤ d.multiplicity * ((d.fields X).card : ℝ) := by
  let b : J → ℕ := fun j ↦ if j = i then a else d.a₀
  have hb (j) : d.a₀ ≤ b j := by unfold b; split <;> first | exact ha | exact le_rfl
  let s := Fintype.piFinset fun j ↦ d.s j (b j)
  have hpos (j) : 1 ≤ (d.s j (b j)).card := by
    have h : (0 : ℝ) < (d.s j (b j)).card :=
      lt_of_lt_of_le (mul_pos d.Cpos (by positivity)) (d.many j _ (hb j))
    exact Nat.succ_le_of_lt (by exact_mod_cast h)
  have hcard : (d.s i a).card ≤ s.card := by
    unfold s
    rw [Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ i)]
    have hrest : 1 ≤ ∏ j ∈ univ.erase i, (d.s j (b j)).card :=
      one_le_prod₀ fun j _ ↦ hpos j
    rw [show b i = a by simp [b]]
    exact Nat.le_mul_of_pos_right _ hrest
  apply (d.many i a ha).trans
  apply le_trans (by exact_mod_cast hcard : ((d.s i a).card : ℝ) ≤ s.card)
  apply d.count
  intro x hx
  have hu (j) : d.a₀ ≤ b j ∧ x j ∈ d.s j (b j) := ⟨hb j, Fintype.mem_piFinset.mp hx j⟩
  refine ⟨fun j ↦ ⟨b j, hu j⟩, (t.cost _ _ hu).trans ?_⟩
  rw [← prod_erase_mul _ _ (mem_univ i), ← mul_assoc, show b i = a by simp [b]]
  have he : (∏ j ∈ univ.erase i, ((2 : ℝ) ^ b j) ^ t.q j) =
      ∏ j ∈ univ.erase i, ((2 : ℝ) ^ d.a₀) ^ t.q j :=
    prod_congr rfl fun j hj ↦ by simp [b, (mem_erase.mp hj).1]
  rwa [he]

/-- The lower exponent improves from 2/Q to 2/qᵢ when qᵢ < Q. -/
theorem lower_one (i : J) :
    ∃ c > (0 : ℝ), ∀ᶠ X : ℝ in atTop,
      c * X ^ (2 / t.q i) ≤ ((d.fields X).card : ℝ) := by
  obtain ⟨U, _, hU, _, hs⟩ := scale_cutoff (k := 1) Nat.one_pos d.a₀
    (by norm_num : 1 < (2 : ℝ)) (t.fixedCost_pos i) zero_lt_two (t.q_pos i)
  have hM : (0 : ℝ) < d.multiplicity := by exact_mod_cast d.mult_pos
  have hC := d.Cpos
  refine ⟨d.C / (U * d.multiplicity), by positivity, ?_⟩
  filter_upwards [hs] with X hX
  obtain ⟨L, hsize, hU', _⟩ := hX
  rw [one_mul] at hsize hU'
  have hr := t.vary_one i (Nat.le_add_right _ L) hsize
  apply le_of_mul_le_mul_left _ hM
  calc
    _ ≤ (d.multiplicity : ℝ) * (d.C / (U * d.multiplicity) *
        (U * ((2 : ℝ) ^ (d.a₀ + L)) ^ (2 : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hU' (by positivity)) hM.le
    _ = d.C * ((2 : ℝ) ^ (d.a₀ + L)) ^ (2 : ℝ) := by field_simp
    _ ≤ _ := hr

end BeyondBox.FieldProducts.TensorBounds
