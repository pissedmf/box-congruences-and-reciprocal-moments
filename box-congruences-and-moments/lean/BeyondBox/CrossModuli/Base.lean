module

public import BeyondBox.TwistFrames.Main
public import Mathlib.NumberTheory.Primorial

/-!
# One-variable Frobenian weights for transition moduli
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.CrossModuli

open scoped Topology

def Rough (L n : ℕ) : Prop := Squarefree n ∧ ∀ p ∈ n.primeFactors, L < p

def below (L : ℕ) (T : ℝ) : Finset ℕ :=
  (range (⌊T⌋₊+1)).filter fun n => Rough L n ∧ (n:ℝ) < T

def dyad (L : ℕ) (T : ℝ) : Finset ℕ := below L (2*T) \ below L T

def value (r : ℕ → ℕ) (n : ℕ) : ℝ := ((∏ p ∈ n.primeFactors, r p : ℕ):ℝ)

def total (r : ℕ → ℕ) (L : ℕ) (T : ℝ) := ∑ n ∈ dyad L T, value r n

/-- Loughran and Matthiesen, Lemma 2.8, for the nonnegative squarefree
multiplicative function with degree-one root counts and finitely
many primes deleted. The function on primes has Frobenian mean one. -/
def FrobenianMean (r : ℕ → ℕ) : Prop :=
  ∀ L : ℕ, ∃ c : ℝ, 0 < c ∧ Tendsto
    (fun T : ℝ => (∑ n ∈ below L T, value r n)/T) atTop (𝓝 c)

variable {L n p : ℕ} {T : ℝ} {r : ℕ → ℕ}

theorem mem_below : n ∈ below L T ↔ Rough L n ∧ (n:ℝ) < T := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h.2.le))

theorem mem_dyad : n ∈ dyad L T ↔ Rough L n ∧ T ≤ (n:ℝ) ∧ (n:ℝ) < 2*T := by
  simp only [dyad,Finset.mem_sdiff,mem_below]
  simp only [not_and,not_lt]
  tauto

theorem value_nonneg (r : ℕ → ℕ) (n : ℕ) : 0 ≤ value r n := Nat.cast_nonneg _

theorem total_nonneg (r : ℕ → ℕ) (L : ℕ) (T : ℝ) : 0 ≤ total r L T :=
  sum_nonneg fun n _ => value_nonneg _ n

theorem Rough.pos (h : Rough L n) : 0 < n := Nat.pos_of_ne_zero h.1.ne_zero

theorem Rough.of_dvd {d} (h : Rough L n) (hd : d ∣ n) : Rough L d :=
  ⟨h.1.squarefree_of_dvd hd, fun p hp => h.2 p (Nat.primeFactors_mono hd h.pos.ne' hp)⟩

theorem FrobenianMean.dyadic (h : FrobenianMean r) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun T : ℝ => total r L T/T) atTop (𝓝 c) := by
  obtain ⟨c,hc,h⟩ := h L
  refine ⟨c,hc,?_⟩
  have h₂ := (h.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))).const_mul 2
  have hh := h₂.sub h
  rw [show 2*c-c = c by ring] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with T hT
  have hs : below L T ⊆ below L (2*T) := by
    intro n hn
    obtain ⟨h₁,h₂⟩ := mem_below.mp hn
    exact mem_below.mpr ⟨h₁,by linarith⟩
  simp only [Function.comp_apply,id_eq,total,dyad,sum_sdiff_eq_sub hs]
  ring

end BeyondBox.CrossModuli
