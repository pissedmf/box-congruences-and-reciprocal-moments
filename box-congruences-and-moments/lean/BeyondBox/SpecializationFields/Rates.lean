module

public import BeyondBox.SpecializationFields.Comparison
public import BeyondBox.SpecializationFields.Asymptotic
public import BeyondBox.SpecializationFields.Charge

/-!
# Scaling the coincidence estimate to the discriminant window
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.BranchFactors
open scoped Classical

namespace BeyondBox.SpecializationFields

def saving (m B : ℕ) : ℝ := (1 - 2 * (m : ℝ) / B) / 2000

theorem saving_pos {m B : ℕ} (hm : 2 * m < B) : 0 < saving m B := by
  have hb : 0 < (B : ℝ) := Nat.cast_pos.mpr (by omega)
  have he : 2 * (m : ℝ) / B < 1 := (div_lt_one hb).mpr (by exact_mod_cast hm)
  unfold saving
  linarith

theorem saving_le (m B : ℕ) : saving m B ≤ 1 / 2000 := by
  unfold saving
  linarith [show 0 ≤ 2 * (m : ℝ) / B by positivity]

theorem surface_rate {r : ℕ} (hr : 3 ≤ r) {σ : ℝ} (hs : σ ≤ 1/2000) :
    4 / 100 + (1 + 1 / 500) * surfaceExponent r ≤ 2 - σ := by
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have hu : 16 / (9 * (r : ℝ)) ≤ 16 / 27 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
  unfold surfaceExponent
  linarith

theorem scaled_rate {r : ℕ} (hr : 3 ≤ r) {σ T : ℝ}
    (hs : σ ≤ 1/2000) (ht : 1 ≤ T) :
    (T ^ ((1 : ℝ)/100)) ^ 4 * (T ^ ((1 : ℝ) + 1/500)) ^ surfaceExponent r +
      T ^ ((1 : ℝ) + 1/500) ≤ 2 * T ^ (2 - σ) := by
  have hp := zero_lt_one.trans_le ht
  rw [← rpow_mul_natCast hp.le, ← rpow_mul hp.le, ← rpow_add hp, two_mul]
  apply add_le_add
  · apply rpow_le_rpow_of_exponent_le ht
    convert surface_rate hr hs using 1
    norm_num
  · exact rpow_le_rpow_of_exponent_le ht (by linarith)

variable {K : Type*} [Field K] [CharZero K] {r : ℕ} {τ υ κ : Type*}
    {F G : SplitForm K r} {A : Reduced τ} {B : Reduced υ}
    {S : ℝ → Finset τ} {T : ℝ → Finset υ}
    {f : τ → κ} {g : υ → κ} {R : τ → υ → Prop}
    {A₀ : PrimitiveChart F A.h A.F} {B₀ : PrimitiveChart G B.h B.F}

def Retained (A : Reduced τ) (S : ℝ → Finset τ) : Prop :=
  ∀ᶠ t : ℝ in atTop, ∀ x ∈ S t,
    A.h x ≤ t ^ ((1 : ℝ) + 1/500) ∧ A.K x ≤ t ^ ((1 : ℝ) / 100)

theorem scaled_pairs (hr : 3 ≤ r) (hb : HeathBrown F G)
    (E : IsomSchemes A₀ B₀ f g R) {bad : Finset ℕ} (hb₀ : 0 < supportProduct bad)
    {ram : κ → Finset ℕ}
    (hl : ∀ x, BranchSupport bad (ram (f x)) (A.F x))
    (hr' : ∀ y, BranchSupport bad (ram (g y)) (B.F y))
    (hs : Retained A S) (ht : Retained B T) {σ : ℝ} (hσ : σ ≤ 1/2000) :
    Upper (fun t => (offPairs (S t) (T t) f g R).card) (2 - σ) := by
  obtain ⟨C,hC,h⟩ := retained_pairs hr hb E bad hb₀ ram
  refine ⟨C*2, by positivity, ?_⟩
  filter_upwards [hs,ht,eventually_ge_atTop (1 : ℝ)] with t hs' ht' hu
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (scaled_rate hr hσ hu) hC)
  refine h _ _ (one_le_rpow hu (by norm_num)) _ _ ?_ ?_
  · intro x hx
    rw [repeated_cast]
    exact ⟨(hs' x hx).1,(hs' x hx).2,hl x⟩
  · intro y hy
    rw [repeated_cast]
    exact ⟨(ht' y hy).1,(ht' y hy).2,hr' y⟩

theorem common_fields {S' : ℝ → Finset τ} {T' : ℝ → Finset υ} {e : ℝ}
    (hs : Upper (fun t => (S t \ S' t).card) e)
    (ht : Upper (fun t => (T t \ T' t).card) e)
    (hp : Upper (fun t => (offPairs (S' t) (T' t) f g (fun _ _ => False)).card) e) :
    Upper (fun t => ((S t).image f ∩ (T t).image g).card) e := by
  apply ((hp.add hs).add ht).mono
  apply Eventually.of_forall
  intro t
  exact_mod_cast intersection_le (S t) (S' t) (T t) (T' t) f g

end BeyondBox.SpecializationFields
