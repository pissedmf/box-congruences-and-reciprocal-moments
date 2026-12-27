module

public import BeyondBox.TwistAsymptotic.Seed
public import BeyondBox.TwistAsymptotic.Transition

/-!
# Charging all exceptional common-prime tests to primitive vectors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- A group of exceptional common-prime tests at fixed j and dyadic M.
The fibres charge p, q and the root together to a vector z = g v.
The bound on fibre size includes both the divisor loss and W/M. -/
structure ExceptionalGroup (Ω : Type*) (U R W M : ℝ) where
  G : Finset ℕ
  vectors : ℕ → Finset (ℤ × ℤ)
  fibre : ℕ → (ℤ × ℤ) → Finset Ω
  A : ℝ
  nonneg : 0 ≤ A
  range : (G.card : ℝ) ≤ A * U
  harmonic : (∑ g ∈ G, (g : ℝ)⁻¹) ≤ A
  radical : ∀ g ∈ G, ((vectors g).card : ℝ) ≤ A * (1 + U ^ 2 / ((g : ℝ) * R))
  simultaneous : ∀ g ∈ G, ∀ v ∈ vectors g, ((fibre g v).card : ℝ) ≤ A * (W / M)

variable {Ω : Type*} {U R W M t : ℝ}

namespace ExceptionalGroup

variable (s : ExceptionalGroup Ω U R W M)

def tests : Finset Ω :=
  s.G.biUnion fun g => (s.vectors g).biUnion (s.fibre g)

theorem combined (hr : 0 < R) (hw : 0 < W) (hm : 0 < M) :
    (s.tests.card : ℝ) ≤ s.A ^ 3 * (W / M * (U + U ^ 2 / R)) := by
  have ha := s.nonneg
  have hrows : (∑ g ∈ s.G, ((s.vectors g).card : ℝ)) ≤ s.A ^ 2 * (U + U ^ 2 / R) := by
    calc
      _ ≤ ∑ g ∈ s.G, s.A * (1 + U ^ 2 / ((g : ℝ) * R)) := sum_le_sum s.radical
      _ = s.A * ((s.G.card : ℝ) + U ^ 2 / R * (∑ g ∈ s.G, (g : ℝ)⁻¹)) := by
        rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
        congr 2
        apply sum_congr rfl
        intro g _
        rw [mul_comm (g : ℝ), ← div_div, div_eq_mul_inv]
      _ ≤ s.A * (s.A * U + U ^ 2 / R * s.A) :=
        mul_le_mul_of_nonneg_left (add_le_add s.range
          (mul_le_mul_of_nonneg_left s.harmonic (by positivity))) ha
      _ = _ := by ring
  calc
    _ ≤ ∑ g ∈ s.G, ((s.vectors g).card : ℝ) * (s.A * (W / M)) := by
      refine union_cost s.G _ _ ?_
      intro g hg
      simpa only [sum_const, nsmul_eq_mul] using
        union_cost (s.vectors g) (s.fibre g) (fun _ => s.A * (W / M)) (s.simultaneous g hg)
    _ ≤ s.A ^ 2 * (U + U ^ 2 / R) * (s.A * (W / M)) := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right hrows (by positivity)
    _ = _ := by ring

end ExceptionalGroup

/-- Common main scale of a dyadic height block. -/
def target (t W R : ℝ) : ℝ := (t ^ 1000) ^ 2 / (W * R)

/-- J is H/W². Multiplying by J here allows summation over all j
without paying a separate factor for the exceptional prime. -/
theorem group_saving (ht : 1 ≤ t) (hw : 0 < W)
    (hm : 0 < M) (hm' : M ≤ t ^ 270) (hr : t ^ 500 ≤ R) (hr' : R ≤ t ^ 504) :
    let U := t ^ 62 * M ^ 2
    W / M * (U + U ^ 2 / R) ≤
      2 * target t W R / (t ^ 5 * (t ^ 1000 / W ^ 2)) := by
  have ht' := one_pos.trans_le ht
  have hp := (pow_pos ht' 500).trans_le hr
  have hsmall : t ^ 5 * R ^ 2 ≤ t ^ 66 * t ^ 1000 := by
    calc
      _ ≤ t ^ 5 * (t ^ 504) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hr' 2) (by positivity)
      _ = t ^ 1013 := by rw [← pow_mul, ← pow_add]
      _ ≤ t ^ 1066 := pow_le_pow_right₀ ht (by decide)
      _ = _ := pow_add t 66 1000
  let V := t ^ 62 * M ^ 2
  have he : V + V ^ 2 / R ≤ 2 * (R * M) / t ^ 66 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact exceptional_saving ht hm hm' hr
  have hrati : t ^ 5 * R ^ 2 / (t ^ 66 * t ^ 1000) ≤ 1 :=
    (div_le_one (by positivity)).mpr hsmall
  let K := 2 * target t W R / (t ^ 5 * (t ^ 1000 / W ^ 2))
  have hk : 0 ≤ K := by unfold K target; positivity
  calc
    W / M * (V + V ^ 2 / R) ≤ W / M * (2 * (R * M) / t ^ 66) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = K * (t ^ 5 * R ^ 2 / (t ^ 66 * t ^ 1000)) := by
      unfold K target
      field_simp
    _ ≤ K := mul_le_of_le_one_right hk hrati

end BeyondBox.TwistAsymptotic
