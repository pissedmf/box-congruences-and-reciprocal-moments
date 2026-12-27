module

public import BeyondBox.Tail.Divisor

/-!
# Hooley's divisor maximum and its growth under multiplication
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.Hooley

open Size

/-- The interval has lower endpoint excluded and upper endpoint included. -/
def window (n : ℕ) (s : ℝ) :=
  n.divisors.filter (fun d : ℕ => log d ∈ Set.Ioc s (s+1))

/-- The Erdős–Hooley maximum, counting positive divisors. -/
def delta (n : ℕ) : ℝ := sSup (Set.range fun s => ((window n s).card:ℝ))

theorem window_le (n : ℕ) (s : ℝ) : ((window n s).card:ℝ) ≤ delta n := by
  apply le_csSup _ (Set.mem_range_self s)
  refine ⟨(n.divisors.card:ℝ),?_⟩
  rintro _ ⟨t,rfl⟩
  exact Nat.cast_le.mpr (card_filter_le _ _)

theorem delta_nonneg (n : ℕ) : 0 ≤ delta n :=
  (Nat.cast_nonneg _).trans (window_le n 0)

theorem delta_le_tau (n : ℕ) : delta n ≤ n.divisors.card := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨t,rfl⟩
  exact Nat.cast_le.mpr (card_filter_le _ _)

theorem delta_mul {m r : ℕ} (hm : 0 < m) (hr : 0 < r) :
    delta (m*r) ≤ delta m * r.divisors.card := by
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨s,rfl⟩
  let D (b : ℕ) := (window m (s-log b)).image fun a => a*b
  have hs : window (m*r) s ⊆ r.divisors.biUnion D := by
    intro d hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hd).1
    have hu : a ∈ m.divisors := Nat.mem_divisors.mpr ⟨ha,hm.ne'⟩
    have hv : b ∈ r.divisors := Nat.mem_divisors.mpr ⟨hb,hr.ne'⟩
    refine mem_biUnion.mpr ⟨b,hv,mem_image.mpr ⟨a,mem_filter.mpr ⟨hu,?_⟩,rfl⟩⟩
    rw [Set.mem_Ioc,Nat.cast_mul,log_mul
      (by exact_mod_cast (Nat.pos_of_mem_divisors hu).ne')
      (by exact_mod_cast (Nat.pos_of_mem_divisors hv).ne')] at h
    exact ⟨by linarith [h.1],by linarith [h.2]⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum,mul_comm]
  calc
    _ ≤ ∑ _b ∈ r.divisors, delta m := sum_le_sum fun b _ =>
      (Nat.cast_le.mpr card_image_le).trans (window_le m (s-log b))
    _ = _ := by rw [sum_const,nsmul_eq_mul]

/-- The fixed class with base two in Chan–Koymans–Pagano–Sofos, Definition 1.2. -/
def Admissible (f : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ f n) ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ m r : ℕ, 0 < m → 0 < r → m.Coprime r →
      f (m*r) ≤ f m * min (2^ArithmeticFunction.cardFactors r) (C*(r:ℝ)^ε)

theorem delta_admissible : Admissible delta := by
  refine ⟨delta_nonneg,?_⟩
  intro ε he
  let e := min ε 1
  have hp : 0 < e := lt_min he zero_lt_one
  have hc : 0 < Tail.cost e := exp_pos _
  refine ⟨Tail.cost e,hc,?_⟩
  intro m r hm hr _
  refine (delta_mul hm hr).trans (mul_le_mul_of_nonneg_left (le_min ?_ ?_) (delta_nonneg _))
  · exact_mod_cast Divisor.tau r
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  refine (Tail.pointwise hr hp (min_le_right _ _)).trans (mul_le_mul_of_nonneg_left ?_ hc.le)
  rw [rpow_def_of_pos (zero_lt_one.trans_le hr'),mul_comm e]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left (min_le_left _ _) (log_nonneg hr'))

end BeyondBox.Hooley
