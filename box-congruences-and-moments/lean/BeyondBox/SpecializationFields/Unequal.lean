module

public import BeyondBox.SpecializationFields.Rates
public import Mathlib.Data.Int.Interval

/-!
# Separation when the two reduced branch degrees differ
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.BranchFactors
open scoped Classical

namespace BeyondBox.SpecializationFields

variable {τ υ κ : Type*} {f : τ → κ} {g : υ → κ} {A : Reduced τ} {B : Reduced υ}
    {bad ram : Finset ℕ}

/-- A common ramified support forces all but the repeated and bad prime
factors of the first radical into the second branch value. -/
theorem cross_height (hb : 0 < supportProduct bad) {x : τ} {y : υ}
    (hl : BranchSupport bad ram (A.F x)) (hr : BranchSupport bad ram (B.F y)) :
    A.h x ^ A.r ≤ B.C * supportProduct bad * A.C * (A.W x ^ 2 * B.h y ^ B.r) := by
  have hd : radical (A.F x) ∣ B.F y * supportProduct bad * repeated (A.F x) :=
    hl.radical_dvd.trans (mul_dvd_mul (mul_dvd_mul hr.prod_dvd (dvd_refl _)) (dvd_refl _))
  have hrep : 0 < repeated (A.F x) := Nat.pos_of_ne_zero fun he =>
    hl.nonzero (by rw [← radical_mul_repeated hl.nonzero, he, mul_zero])
  have hj := B.nonzero y
  have hle := (Nat.cast_le (α := ℝ)).mpr (Nat.le_of_dvd (by positivity) hd)
  rw [Nat.cast_mul, Nat.cast_mul, repeated_cast] at hle
  have hw := A.W_pos x
  have hk : 0 ≤ A.K x := Nat.cast_nonneg _
  have hm : 0 ≤ B.C := B.C_pos.le
  have hy := B.h_pos y
  calc
    _ = A.W x * (radical (A.F x) : ℝ) := by
      unfold Reduced.W
      exact (div_mul_cancel₀ _ (Nat.cast_pos.mpr (radical_pos _)).ne').symm
    _ ≤ A.W x * (((B.F y : ℝ) * supportProduct bad) * A.K x) :=
      mul_le_mul_of_nonneg_left hle hw.le
    _ ≤ A.W x * ((B.C * B.h y ^ B.r * supportProduct bad) * (A.C * A.W x)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (mul_le_mul_of_nonneg_right (B.growth y) (Nat.cast_nonneg _))
        (A.K_le x) hk (by positivity)) hw.le
    _ = _ := by ring

def rho (r : ℕ) : ℝ := 1 / (1000 * (r : ℝ))

theorem rho_pos {r : ℕ} (hr : 0 < r) : 0 < rho r := by unfold rho; positivity

theorem degree_gap {r s : ℕ} (h : s < r) :
    1 / 100 * 2 + (1 + rho r) * (s : ℝ) < (1 - rho r) * (r : ℝ) := by
  have h₀ : (0 : ℝ) < r := Nat.cast_pos.mpr (by omega)
  have h₁ : (s : ℝ) + 1 ≤ r := by exact_mod_cast (Nat.succ_le_of_lt h)
  have h₂ : rho r * (r : ℝ) = 1 / 1000 := by unfold rho; field_simp
  have h₃ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.le : (s : ℝ) ≤ r)
    (rho_pos (by omega : 0 < r)).le
  linarith

theorem eventual_power_gap {u v : ℝ} (h : u < v) (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, C * t ^ u < t ^ v := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_gt_atTop C),
    eventually_gt_atTop (0 : ℝ)] with t ht hp
  change C < t ^ (v - u) at ht
  rw [rpow_sub hp] at ht
  exact (lt_div_iff₀ (rpow_pos_of_pos hp u)).mp ht

theorem separate_windows (h : B.r < A.r) (hb : 0 < supportProduct bad)
    {ram : κ → Finset ℕ}
    (hl : ∀ x, BranchSupport bad (ram (f x)) (A.F x))
    (hr : ∀ y, BranchSupport bad (ram (g y)) (B.F y)) :
    ∀ᶠ t : ℝ in atTop, ∀ x y, t ^ (1 - rho A.r) ≤ A.h x →
      A.W x ≤ t ^ ((1 : ℝ)/100) → B.h y ≤ t ^ (1 + rho A.r) → f x ≠ g y := by
  let C := B.C * supportProduct bad * A.C
  have hc : 0 ≤ C :=
    mul_nonneg (mul_nonneg B.C_pos.le (Nat.cast_nonneg _)) A.C_pos.le
  filter_upwards [eventual_power_gap (degree_gap h) C,
    eventually_gt_atTop (0 : ℝ)] with t ht hp
  intro x y hx hw hy he
  have hh := hl x
  rw [he] at hh
  apply not_le_of_gt ht
  have hpow : t ^ ((1 : ℝ)/100 * 2) = (t ^ ((1 : ℝ)/100)) ^ 2 := by
    rw [← rpow_mul_natCast hp.le, Nat.cast_ofNat]
  rw [rpow_add hp, hpow, rpow_mul_natCast hp.le, rpow_mul_natCast hp.le]
  refine (pow_le_pow_left₀ (by positivity) hx A.r).trans ?_
  apply (cross_height hb hh (hr y)).trans
  apply mul_le_mul_of_nonneg_left _ hc
  exact mul_le_mul (pow_le_pow_left₀ (A.W_pos x).le hw _)
    (pow_le_pow_left₀ (B.h_pos y).le hy _) (pow_nonneg (B.h_pos y).le _) (by positivity)

theorem window_intersection {S : ℝ → Finset τ} {T : ℝ → Finset υ}
    {S' : ℝ → Finset τ} {T' : ℝ → Finset υ}
    (h : B.r < A.r) (hb : 0 < supportProduct bad) {ram : κ → Finset ℕ}
    (hl : ∀ x, BranchSupport bad (ram (f x)) (A.F x))
    (hr : ∀ y, BranchSupport bad (ram (g y)) (B.F y))
    (hs : ∀ᶠ t in atTop, ∀ x ∈ S' t, t ^ (1 - rho A.r) ≤ A.h x ∧ A.W x ≤ t ^ ((1 : ℝ)/100))
    (ht : ∀ᶠ t in atTop, ∀ y ∈ T' t, B.h y ≤ t ^ (1 + rho A.r))
    {e : ℝ} (ds : Upper (fun t => (S t \ S' t).card) e)
    (dt : Upper (fun t => (T t \ T' t).card) e) :
    Upper (fun t => ((S t).image f ∩ (T t).image g).card) e := by
  apply common_fields ds dt
  refine ⟨0,le_rfl,?_⟩
  filter_upwards [separate_windows h hb hl hr,hs,ht] with t he h₁ h₂
  have hz : offPairs (S' t) (T' t) f g (fun _ _ => False) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,y⟩ hx
    obtain ⟨hx',hy',he',_⟩ := mem_offPairs.mp hx
    exact he x y (h₁ x hx').1 (h₁ x hx').2 (h₂ y hy') he'
  simp [hz]

/-- Counting the two integer coordinates alone suffices for the low-height tail. -/
theorem small_height {K : Type*} [Field K] {r : ℕ} {F : SplitForm K r}
    (A₀ : PrimitiveChart F A.h A.F) {P : ℝ} (hp : 1 ≤ P) (S : Finset τ)
    (hS : ∀ x ∈ S, A.h x ≤ P) : (S.card : ℝ) ≤ 9 * P ^ 2 := by
  let L := ⌊P⌋₊
  let I := Icc (-(L : ℤ)) (L : ℤ)
  have mem (v : ℤ) (hv : (v.natAbs : ℝ) ≤ P) : v ∈ I := by
    have ht : v.natAbs ≤ L := Nat.le_floor hv
    apply mem_Icc.mpr
    omega
  have sub : S.image A₀.vec ⊆ I ×ˢ I := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    exact mem_product.mpr ⟨mem _ ((A₀.height x).1.trans (hS x hx)),
      mem _ ((A₀.height x).2.trans (hS x hx))⟩
  have hI : I.card = 2 * L + 1 := by
    unfold I
    rw [Int.card_Icc]
    omega
  have hl : (L : ℝ) ≤ P := Nat.floor_le (zero_le_one.trans hp)
  have hu : (I.card : ℝ) ≤ 3 * P := by
    rw [hI]
    push_cast
    linarith
  rw [← card_image_of_injective S A₀.injective]
  refine (Nat.cast_le.mpr (card_le_card sub)).trans ?_
  rw [card_product, Nat.cast_mul, ← pow_two, show 9 * P^2 = (3*P)^2 by ring]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hu _

end BeyondBox.SpecializationFields
