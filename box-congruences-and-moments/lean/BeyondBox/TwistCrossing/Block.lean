module

public import BeyondBox.TwistCrossing.Regular
public import BeyondBox.TwistCrossing.Late

/-!
# Construction of the crossing block and its ordinary survivors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistCrossing

open BeyondBox.CrossBase BeyondBox.TwistAsymptotic

variable {A B : ℤ} {P : ℕ} {s : Scale} {K X μ : ℝ} {n : ℕ}

variable {c d : ℝ}

abbrev ConcreteBlock (X μ : ℝ) (n : ℕ) := Block Triple Row Unit GroupIndex X μ n

/-- Numerical range for the constants of one block. -/
structure Bounds (s : Scale) (P : ℕ) (X μ c d : ℝ) (n : ℕ) : Prop where
  x : 1 < X
  log : 1 ≤ Real.log X
  logR : Real.log X / 5 ≤ Real.log s.R
  pos : 0 < μ
  cost : μ * (64 * (P : ℝ)^2) ≤ 1
  small : μ ^ 2 ≤ c
  share : 2 * μ * 5 ^ n ≤ d
  start : 4 * (64 * (P : ℝ)^2) ≤ s.t
  large : 24 ≤ μ ^ 2 * s.t ^ 4
  modulus : s.R ^ 2 * (c * X) = s.H ^ 3 * s.J

private theorem mass_compare (h : Bounds s P X μ c d n) :
    2 * (μ * s.J * s.R * Real.log X ^ n) ≤ d * s.J * s.R * Real.log s.R ^ n := by
  have ht := zero_lt_one.trans_le s.start
  have hj := (pow_pos ht 2).trans_le s.j
  have hr := (pow_pos ht 500).trans_le s.r
  have hx := Real.log_pos h.x
  have hr' : 0 < Real.log s.R := (by positivity : 0 < Real.log X / 5).trans_le h.logR
  have hμ := h.pos
  have he : Real.log X ≤ 5 * Real.log s.R := by linarith [h.logR]
  calc
    _ ≤ 2 * (μ * s.J * s.R * (5 * Real.log s.R) ^ n) := by gcongr
    _ = (2 * μ * 5 ^ n) * (s.J * s.R * Real.log s.R ^ n) := by rw [mul_pow]; ring
    _ ≤ d * (s.J * s.R * Real.log s.R ^ n) :=
      mul_le_mul_of_nonneg_right h.share (by positivity)
    _ = _ := by ring

def Supply (A B : ℤ) (P : ℕ) (s : Scale) (d : ℝ) (n : ℕ) : Prop :=
  ∃ S : Finset Triple, d * s.J * s.R * Real.log s.R ^ n ≤ (S.card : ℝ) ∧
    ∀ z ∈ S, Good A B P s z

/-- Each of the four inputs is proved separately, uniformly in the scale.
Only the regular count uses the congruence tests one triple at a time. -/
structure Tests (A B : ℤ) (K : ℝ) (P : ℕ) (s : Scale) (d : ℝ) (n : ℕ) : Prop where
  triples : Supply A B P s d n
  census : ∀ z : Triple, Good A B P s z → Census A B K P s z
  losses : ∀ S : Finset Entry, (∀ y ∈ S, Valid A B K P s y) → LargeBounds A B s S
  exceptional : ∀ S : Finset Entry, (∀ y ∈ S, Valid A B K P s y) → Nonempty (Groups s S)

theorem block (hk : 1 ≤ K) (hp : 0 < P) (h : Bounds s P X μ c d n)
    (D : Tests A B K P s d n) :
    ∃ B₀ : ConcreteBlock X μ n, ∀ y ∈ B₀.productive, Survives A B K P s y := by
  obtain ⟨S, hs, hg⟩ := D.triples
  have ht := zero_lt_one.trans_le s.start
  have hj := (pow_pos ht 2).trans_le s.j
  have hr := (pow_pos ht 500).trans_le s.r
  have hx := Real.log_pos h.x
  have hμ := h.pos
  have hm : 0 < μ * s.J * s.R * Real.log X ^ n := by positivity
  let C := screened S ((mass_compare h).trans hs) hm
  have hg' (z) (hz : z ∈ C.selected) : Good A B P s z :=
    hg z (screened_sub S ((mass_compare h).trans hs) hm hz)
  obtain ⟨f, hf, hv⟩ := regular_rows hk hp hμ h.cost hm C hg' D.census
  let T := C.selected.sigma fun z => (f z).survives
  obtain ⟨L, hl⟩ := late T hv (D.losses T hv) (D.exceptional T hv)
  let B₀ : ConcreteBlock X μ n :=
    { t := s.t
      J := s.J
      W := s.W
      R := s.R
      R₂ := s.t ^ 300
      D := c * X
      C := 64 * (P : ℝ)^2
      scales := scale_bounds s
      cost := by positivity
      start := h.start
      large := h.large
      proportional := mul_le_mul_of_nonneg_right h.small (zero_lt_one.trans h.x).le
      denominator := s.denominator
      modulus := h.modulus
      choices := C
      count := f
      expectation := hf
      late := L }
  refine ⟨B₀, ?_⟩
  intro y hy
  simp only [Block.productive, mem_sdiff] at hy
  exact hl y hy.1 hy.2

theorem productive_nonempty (h : Bounds s P X μ c d n) (B₀ : ConcreteBlock X μ n) :
    B₀.productive.Nonempty := by
  have hμ := h.pos
  have hm := mainScale_pos n h.x
  apply card_pos.mp
  exact_mod_cast (show (0 : ℝ) < (B₀.productive.card : ℝ) from
    (by positivity : 0 < μ ^ 3 / 4 * mainScale n X).trans_le
      (B₀.mass (zero_lt_one.trans h.x) hμ h.log))

end BeyondBox.TwistCrossing
