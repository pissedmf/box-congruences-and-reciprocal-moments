module

public import BeyondBox.ApproxPath.Budget
public import BeyondBox.ApproxPath.Four
public import BeyondBox.DigitPath.Four
public import BeyondBox.DigitPath.Length
public import Mathlib.Data.Nat.Pairing

/-!
# Lengths at variable alphabets and the four-digit law
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.DigitPath
open scoped Classical

namespace BeyondBox.ApproxPath

/-- A positive digit ceiling that can be searched for each prescribed height. -/
structure Ceiling where
  B : ℕ → ℕ
  pos : ∀ n, 0 < B n
  mono : Monotone B
  unbounded : ∀ k : ℕ, ∃ n, k ≤ B n

namespace Ceiling

variable (b : Ceiling)

def limit (n : ℕ) := min (b.B n) (n+4)

theorem limit_pos (n : ℕ) : 0 < b.limit n := lt_min (b.pos n) (by omega)

theorem limit_mono : Monotone b.limit := fun _ _ h =>
  min_le_min (b.mono h) (Nat.add_le_add_right h 4)

theorem limit_top (k : ℕ) : ∃ n, k ≤ b.limit n := by
  obtain ⟨n,h⟩ := b.unbounded k
  exact ⟨n+k,le_min (h.trans (b.mono (by omega))) (by omega)⟩

def law := lengthLaw b.limit b.limit_pos

def startAt (k : ℕ) := Nat.find (b.limit_top (16*(k+4)))

/-- Any witness of unboundedness supplies a bound for the ceiling search. -/
theorem startAt_le {k N : ℕ} (h : 16*(k+4) ≤ b.B N) :
    b.startAt k ≤ max N (16*(k+4)-4) := by
  apply Nat.find_min'
  exact le_min (h.trans (b.mono (le_max_left _ _))) (by omega)

def cost (k : ℕ) := 2*3^(b.startAt k+1)

theorem cost_pos (k : ℕ) : 1 ≤ b.cost k := by unfold cost; exact Nat.succ_le_of_lt (by positivity)

def dim (k : ℕ) := 1-1/(4*((k:ℝ)+4))

theorem dim_range (k : ℕ) : 0 < dim k ∧ dim k ≤ 1 := by
  unfold dim
  constructor
  · rw [sub_pos,div_lt_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) k]
  · exact sub_le_self _ (by positivity)

theorem density (k : ℕ) : b.law.Density (dim k) (b.cost k) := by
  have hcost : (b.cost k:ℝ) = 2*3^(b.startAt k+1) := by simp [cost]
  rw [hcost]
  have hd := (dim_range k).1
  unfold dim at hd
  apply length_density (ξ:=1/(4*((k:ℝ)+4))) (by positivity) (by linarith)
  intro n hn
  have ht : 16*(k+4) ≤ b.limit n :=
    (Nat.find_spec (b.limit_top (16*(k+4)))).trans (b.limit_mono hn)
  have hl : 16*((k:ℝ)+4) ≤ b.limit n := by exact_mod_cast ht
  have hB : 0 < (b.limit n:ℝ) := by exact_mod_cast b.limit_pos n
  have h₂ : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  refine le_trans ?_ (Real.add_one_le_exp _)
  rw [add_div,div_self hB.ne',add_comm]
  apply add_le_add_left
  calc
    _ ≤ 2/(16*((k:ℝ)+4)) := by gcongr
    _ = 1/2 * (1/(4*((k:ℝ)+4))) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (by positivity)

end Ceiling

def fullScheme (n : ℕ) : Scheme where
  recipe := fullRecipe n.unpair.1
  T := n.unpair.2+4
  num := 2*n.unpair.1+7
  den := n.unpair.1+4
  hd := by omega
  hl := by omega
  hu := by omega

def fixedScheme : Scheme where
  recipe := fourRecipe
  T := 4
  num := 399
  den := 200
  hd := by decide
  hl := by decide
  hu := by decide

def fullData (b : Ceiling) : SeriesData where
  tests := fullScheme
  c := fun n => 12*b.cost n.unpair.1*(fullScheme n).pop
  d := fun n => 4*(n.unpair.1+4)
  hd := fun _ => by positivity

def fixedData : SeriesData where
  tests := fun _ => fixedScheme
  c := fun _ => 12*50*fixedScheme.pop
  d := fun _ => 500
  hd := fun _ => by decide

theorem full_exponent (n : ℕ) :
    (fullScheme n).exponent = 2-1/((n.unpair.1:ℝ)+4) := by
  unfold Scheme.exponent
  dsimp only [fullScheme]
  push_cast
  field_simp
  ring

theorem full_priced (b : Ceiling) : (fullData b).Priced b.law := by
  intro n q hq
  let k := n.unpair.1
  have hd := Ceiling.dim_range k
  have hh := (fullScheme n).risk (b.density k) hd.1 hd.2 (b.cost_pos k) hq
  refine hh.trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq)
  rw [full_exponent]
  change 1-2/((k:ℝ)+4)-(2-1/((k:ℝ)+4))*Ceiling.dim k ≤ -1-1/((4*(k+4):ℕ):ℝ)
  rw [Ceiling.dim]
  push_cast
  field_simp
  linarith [Nat.cast_nonneg (α:=ℝ) k]

theorem fixed_density : Four.law.Density 0.78 50 :=
  Law.FourBound.density (A:=Four.law) Four.weight_bound (fun _ => rfl)

theorem fixed_priced : fixedData.Priced Four.law := by
  intro n q hq
  have hd : Four.law.Density 0.78 ((50:ℕ):ℝ) := by simpa using fixed_density
  refine (fixedScheme.risk hd (by norm_num) (by norm_num) (by decide) hq).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq)
  norm_num [fixedData,fixedScheme,Scheme.exponent,fourRecipe,fourProfile]

end BeyondBox.ApproxPath
