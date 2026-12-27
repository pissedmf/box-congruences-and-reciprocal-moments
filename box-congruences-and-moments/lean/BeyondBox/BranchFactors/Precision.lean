module

public import Mathlib.NumberTheory.Padics.Hensel
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Precision at a fixed prime by extracting roots close to one
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.BranchFactors

variable {p : ℕ} [hp : Fact p.Prime]

/-- Hensel at 1 works also when the residue characteristic divides e. -/
theorem power_unit {u : ℚ_[p]} {e : ℕ}
    (hu : ‖u - 1‖ < ‖(e : ℤ_[p])‖ ^ 2) :
    ∃ w : ℚ_[p], w ^ e = u ∧ ‖w‖ = 1 := by
  have he := PadicInt.norm_le_one (e : ℤ_[p])
  have he' := norm_nonneg (e : ℤ_[p])
  have hut : ‖u - 1‖ < ‖(1 : ℚ_[p])‖ := by rw [norm_one]; nlinarith
  have hu' : ‖u‖ = 1 := (Padic.norm_eq_of_norm_sub_lt_right hut).trans norm_one
  let v : ℤ_[p] := ⟨u,hu'.le⟩
  let P : Polynomial ℤ_[p] := X^e - C v
  have hd : P.derivative.aeval (1:ℤ_[p]) = e := by
    simp [P,derivative_X_pow]
  have hv : ‖P.aeval (1:ℤ_[p])‖ < ‖P.derivative.aeval (1:ℤ_[p])‖ ^ 2 := by
    rw [hd,show P.aeval (1:ℤ_[p]) = 1-v by simp [P],norm_sub_rev]
    exact hu
  obtain ⟨z,hz,hz',_⟩ := hensels_lemma hv
  have hz₁ : z ^ e = v := sub_eq_zero.mp (by simpa [P] using hz)
  rw [hd] at hz'
  have hw : ‖(z:ℚ_[p]) - 1‖ < ‖(1:ℚ_[p])‖ := by
    rw [norm_one]
    exact hz'.trans_le he
  exact ⟨z,congrArg (fun a : ℤ_[p] => (a:ℚ_[p])) hz₁,
    (Padic.norm_eq_of_norm_sub_lt_right hw).trans norm_one⟩

/-- Precision units, in the norm convention |p|=1/p. -/
def radius (p k : ℕ) : ℝ := (p:ℝ) ^ (-(k:ℤ))

theorem radius_pos (k : ℕ) : 0 < radius p k :=
  zpow_pos (Nat.cast_pos.mpr hp.out.pos) _

theorem radius_add (k l : ℕ) : radius p (k+l) = radius p k * radius p l := by
  unfold radius
  rw [Nat.cast_add,neg_add,zpow_add₀ (by exact_mod_cast hp.out.ne_zero : (p:ℝ) ≠ 0)]

theorem radius_mono {k l : ℕ} (h : k ≤ l) : radius p l ≤ radius p k :=
  zpow_le_zpow_right₀ (Nat.one_le_cast.mpr hp.out.pos) (neg_le_neg (by exact_mod_cast h))

theorem relative_power {z z' : ℚ_[p]} {k c e : ℕ}
    (hz : radius p k ≤ ‖z‖) (he : radius p c < ‖(e:ℤ_[p])‖^2)
    (h : ‖z' - z‖ ≤ radius p (k+c)) :
    ∃ w : ℚ_[p], z' = w ^ e * z ∧ ‖w‖ = 1 := by
  have hz' := (radius_pos k).trans_le hz
  have hn : z ≠ 0 := norm_pos_iff.mp hz'
  have hu : ‖z'/z - 1‖ < ‖(e:ℤ_[p])‖^2 := by
    rw [div_sub_one hn,norm_div,div_lt_iff₀ hz',mul_comm]
    rw [radius_add] at h
    exact h.trans_lt (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hz he
      (radius_pos _).le hz')
  obtain ⟨w,hw,hw'⟩ := power_unit hu
  exact ⟨w,by rw [hw,div_mul_cancel₀ _ hn],hw'⟩

variable {τ V : Type*}

/-- Local analytic charts. On the compact remainder a fixed radius suffices.
Near a branch point z is the base coordinate measured from the branch point.
The label may be the isomorphism class of the entire etale fibre.
The last inequality in the chart is a bound on the offset between
the branch form valuation and the coordinate valuation. -/
structure Charts (p : ℕ) [Fact p.Prime] (τ V : Type*) where
  label : τ → V
  depth : τ → ℕ
  distance : τ → τ → ℝ
  bound : ℕ
  exponent : ℕ
  pos : 0 < exponent
  chart : ∀ x y, distance x y ≤ radius p bound → label x = label y ∨
    ∃ z z' : ℚ_[p], ‖z'-z‖ ≤ distance x y ∧ radius p (depth x + bound) ≤ ‖z‖ ∧
      (∀ w : ℚ_[p], z' = w^exponent * z → ‖w‖ = 1 → label x = label y)

theorem Charts.precision (A : Charts p τ V) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ x y,
      A.distance x y ≤ radius p (A.depth x + c) → A.label x = A.label y := by
  have he : 0 < ‖(A.exponent:ℤ_[p])‖^2 := pow_pos
    (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr A.pos.ne')) _
  obtain ⟨d,hd⟩ := PadicInt.exists_pow_neg_lt p he
  refine ⟨A.bound+d+1,by omega,?_⟩
  intro x y h
  rcases A.chart x y (h.trans (radius_mono (by omega))) with hxy|⟨z,z',hz,hn,hb⟩
  · exact hxy
  · have hl : ‖z'-z‖ ≤ radius p (A.depth x + A.bound + d) :=
      (hz.trans h).trans (radius_mono (by omega))
    obtain ⟨w,hw,hu⟩ := relative_power hn (c := d) hd hl
    exact hb w hw hu

end BeyondBox.BranchFactors
