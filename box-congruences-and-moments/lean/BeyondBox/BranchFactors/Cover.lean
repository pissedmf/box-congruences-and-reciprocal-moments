module

public import BeyondBox.BranchFactors.Cusp
public import BeyondBox.BranchFactors.Height

/-!
# From branch data to the global discriminant comparison
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BranchFactors

variable {ι τ : Type*} [Fintype ι] {m B : ℕ} {A : Reduced τ}

/-- Arithmetic data attached to the chosen cover after deleting its branch locus. -/
structure Cover (A : Reduced τ) (ι : Type*) [Fintype ι] (m B : ℕ) where
  branch : BranchData ι m B
  positive : 0 < m
  degree : A.r = branch.r
  f : τ → ι → ℕ
  pos : ∀ t i, 0 < f t i
  factors : ∀ t, A.F t = ∏ i, f t i
  c : ι → ℝ
  cpos : ∀ i, 0 < c i
  bounded : ∀ t i, (f t i : ℝ) ≤ c i * A.h t ^ branch.degree i
  disc : τ → ℕ
  dpos : ∀ t, 0 < disc t
  bad : ℕ
  bpos : 0 < bad
  tame : ∀ t p, Nat.Prime p → ¬p ∣ bad →
    branch.Good (f t) ((disc t).factorization p) p

namespace Cover

variable (G : Cover A ι m B)

def Q (t : τ) := (G.branch.delta (G.f t) : ℝ) / G.disc t

theorem Q_le (t : τ) : G.Q t ≤ ((G.bad:ℝ) * A.K t)^m := by
  unfold Q Reduced.K
  rw [G.factors t]
  exact G.branch.Q_le (G.pos t) (G.dpos t) G.bpos (G.tame t)

theorem main_le (t : τ) : A.h t ^ B ≤ G.branch.areaCost G.c * (G.bad:ℝ)^m *
    (G.disc t : ℝ) * A.W t ^ m := by
  unfold Reduced.W
  rw [G.factors t,G.degree]
  exact G.branch.discr_lower (G.pos t) (G.dpos t) G.bpos (G.tame t)
    (A.h_pos t) (G.cpos) (G.bounded t)

theorem disc_le {E : ℕ} (he : 0 < E)
    (hb : ∀ t p, Nat.Prime p → p ∣ G.bad → (G.disc t).factorization p ≤ E.factorization p)
    (t : τ) : (G.disc t : ℝ) ≤ E * G.branch.upperCost G.c * A.h t ^ B := by
  have hd := G.branch.disc_dvd (G.pos t) (G.dpos t) he (G.tame t) (hb t)
  have hx := Nat.le_of_dvd (mul_pos he (G.branch.delta_pos (G.pos t))) hd
  rw [mul_assoc]
  exact le_trans (by exact_mod_cast hx :
      (G.disc t : ℝ) ≤ (E:ℝ) * G.branch.delta (G.f t))
    (mul_le_mul_of_nonneg_left (G.branch.upper_le (G.bounded t)) (by positivity))

include G in
theorem hyperbolic : 2 < (B:ℝ) / m := by
  rw [lt_div_iff₀ (Nat.cast_pos.mpr G.positive)]
  exact_mod_cast G.branch.hyperbolic

def cost := (G.branch.areaCost G.c * (G.bad:ℝ)^m) ^ (1/(m:ℝ))

theorem cost_pos : 0 < G.cost := by
  have hb := G.bpos
  have hc : 0 < G.branch.areaCost G.c :=
    prod_pos fun i _ => pow_pos (G.cpos i) _
  unfold cost
  positivity

theorem lower {T : ℝ} (ht : 0 < T) {t : τ} (hd : (G.disc t:ℝ) ≤ T ^ B) :
    Lower A.h A.W ((B:ℝ)/m) G.cost T t := by
  have hh := A.h_pos t
  have hw := A.W_pos t
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr G.positive
  have hb := G.bpos
  have hc : 0 < G.branch.areaCost G.c := prod_pos fun i _ => pow_pos (G.cpos i) _
  have hbase : (A.h t/T)^B ≤ G.branch.areaCost G.c * (G.bad:ℝ)^m * A.W t ^ m := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    exact (G.main_le t).trans (by
      rw [mul_right_comm _ (A.W t ^ m)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (by positivity)) (by positivity))
  have hl := rpow_le_rpow (by positivity) hbase (by positivity : 0 ≤ 1 / (m:ℝ))
  rw [← rpow_natCast_mul (by positivity : 0 ≤ A.h t / T),← div_eq_mul_one_div,
    mul_rpow (by positivity) (by positivity),← rpow_natCast_mul hw.le,
    mul_one_div_cancel hm.ne',rpow_one] at hl
  exact hl

end Cover

end BeyondBox.BranchFactors
