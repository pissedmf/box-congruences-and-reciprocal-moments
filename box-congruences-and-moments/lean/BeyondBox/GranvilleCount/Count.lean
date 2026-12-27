module

public import BeyondBox.GranvilleCount.Progress
public import BeyondBox.GranvilleCount.Trials
public import BeyondBox.RadicalBound.Truncate

/-!
# Asymptotic for the number of arguments
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.GranvilleCount

open BeyondBox.GranvilleTwists

variable {A : Type*} {F : A → ℤ} {height : A → ℝ} {n j : ℕ}
    {B S : ℝ → Finset A} {e V : ℝ} {ρ : ℕ → ℕ → ℝ} {vol : ℝ → ℕ → ℝ} {a : Part}

def exponent (j n : ℕ) : ℝ := 2 * (j:ℝ) / n

def fullHeight (B : ℝ → Finset A) (H : A → ℝ) : Prop :=
  ∀ T : ℝ, 1 ≤ T → ∀ x, x ∈ B T ↔ H x ≤ heightCap T

def fullKernel (S : ℝ → Finset A) (a : Part) (F : A → ℤ) (n : ℕ) : Prop :=
  ∀ T : ℝ, 1 ≤ T → ∀ x, x ∈ S T ↔
    ((kernel (F x)).natAbs:ℝ) ≤ T^(n:ℝ) ∧ a.accept (kernel (F x))

def counted (S : ℝ → Finset A) (T : ℝ) : ℝ := (S T).card

theorem polynomial_range (g : RadicalBound.Growth height (fun x ↦ (F x).natAbs) n)
    (hb : fullHeight B height) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ T : ℝ in atTop, ∀ x ∈ B T, (squarePart (F x):ℝ) ≤ T^D := by
  refine ⟨(n:ℝ)*(1+1/400)+1, by positivity, ?_⟩
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop g.cost),
    eventually_ge_atTop (1:ℝ)] with T hc ht
  intro x hx
  have hF : F x ≠ 0 := Int.natAbs_pos.mp (g.pos x)
  have hq : 0 < (squarePart (F x):ℝ) := by exact_mod_cast part_pos hF
  have hT : 0 < T := zero_lt_one.trans_le ht
  have hH := Real.log_le_log (g.height_pos x) ((hb T ht x).mp hx)
  rw [heightCap, Real.log_rpow hT] at hH
  have hd : squarePart (F x) ∣ (F x).natAbs := by
    rw [natAbs_decomp]
    exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  have hL := Real.log_le_log hq (Nat.cast_le.mpr (Nat.le_of_dvd (g.pos x) hd))
  rw [← Real.log_le_log_iff hq (by positivity), Real.log_rpow hT]
  linarith only [hL, g.upper x, hc, mul_le_mul_of_nonneg_left hH (Nat.cast_nonneg (α := ℝ) n)]

/-- The argument count, including either discriminant test. The geometric
truncation, congruence estimates, real estimates and local convergence are separate inputs. -/
theorem argument_count (hj : 0 < j) (hj' : j ≤ 2) (hn : 2*j < n)
    (g : RadicalBound.Growth height (fun x ↦ (F x).natAbs) n)
    (hd : RadicalBound.Density height (fun x ↦ (F x).natAbs) n j)
    (hp : RadicalBound.Pointwise height (fun x ↦ (F x).natAbs) n j)
    (hb : fullHeight B height) (hs : fullKernel S a F n) (he : 0 < e)
    (hc : Progress j (congruenceCount a F n B e) vol ρ)
    (hv : VolumeEstimate j (exponent j n) V vol) (hρ : Density ρ) :
    PowerSaving j (counted S) (V/e * series (exponent j n) ρ) := by
  have hF : ∀ x, F x ≠ 0 := fun x ↦ Int.natAbs_pos.mp (g.pos x)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hw : exponent j n < 1 := (div_lt_one hn').mpr (by exact_mod_cast hn)
  have hw' : 0 ≤ exponent j n := by unfold exponent; positivity
  have hmain := (hc.transfer hv hρ hw' hw).scale (inv_pos.mpr he)
  obtain ⟨hu, hv'⟩ := hd.truncate hp g (fun x ↦ natAbs_decomp (F x)) hj hj' hn
  have htr : Close j (counted S)
      (fun T ↦ box (squareCap T)
        (cell (B T) (fun x ↦ squarePart (F x)) (trial a F n T))) := by
    apply finite_inversion (fun _ _ x _ ↦ part_pos (hF x)) (polynomial_range g hb)
    · exact fun T ht x _ ↦ (hs T ht x).trans (trial_correct a F n T (hF x)).symm
    · obtain ⟨κ,C,hk,hC,h⟩ := hu
      refine ⟨κ,C,hk,hC,fun T ht s hmem ↦ h T ht s (fun x hx ↦ ?_)⟩
      exact ⟨lt_of_not_ge (mt (hb T ht x).mpr (hmem x hx).2), ((hs T ht x).mp (hmem x hx).1).1⟩
    · obtain ⟨κ,C,hk,hC,h⟩ := hv'
      refine ⟨κ,C,hk,hC,fun T ht s hmem ↦ h T ht s (fun x hx ↦ ?_)⟩
      exact ⟨(hb T ht x).mp (hmem x hx).1, (hmem x hx).2⟩
  apply htr.transfer
  have eq : (fun T ↦ e⁻¹ * box (squareCap T) (congruenceCount a F n B e T)) =
      (fun T ↦ box (squareCap T) (cell (B T) (fun x ↦ squarePart (F x)) (trial a F n T))) := by
    funext T
    rw [congruenceCount_eq a F n B hF e T, ← box_scale, inv_mul_cancel_left₀ he.ne']
  rw [eq, show e⁻¹ * (V * series (exponent j n) ρ) =
    V/e * series (exponent j n) ρ by ring] at hmain
  exact hmain

end BeyondBox.GranvilleCount
