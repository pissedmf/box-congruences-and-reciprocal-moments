module

public import BeyondBox.TwistAsymptotic.Rows
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Rank-one labels, the finite cutoff and inversion of multiples
-/

@[expose] public section

noncomputable section

open Finset ArithmeticFunction
open scoped Classical

namespace BeyondBox.TwistAsymptotic

open scoped ArithmeticFunction.Moebius

/-- The largest positive multiplier allowed by the asymptotic height floor. -/
def cap (c : ℝ) : ℕ := ⌊Real.sqrt (8 * c)⌋₊

/-- Largest positive multiplier for height h at the actual cutoff T. -/
def lastIndex (T h : ℝ) : ℕ := ⌊Real.sqrt (T / h)⌋₊

theorem le_lastIndex {T h : ℝ} (hT : 0 ≤ T) (hh : 0 < h) (k : ℕ) :
    k ≤ lastIndex T h ↔ (k : ℝ) ^ 2 * h ≤ T := by
  rw [lastIndex, Nat.le_floor_iff (Real.sqrt_nonneg _),
      Real.le_sqrt (Nat.cast_nonneg _) (div_nonneg hT hh.le), le_div_iff₀ hh]

theorem cap_gap (c : ℝ) : 8 * c < ((cap c : ℝ) + 1) ^ 2 := by
  have h : Real.sqrt (8 * c) < (cap c : ℝ) + 1 := Nat.lt_floor_add_one _
  by_contra! he
  exact (not_le_of_gt h) (Real.le_sqrt_of_sq_le he)

theorem cap_one {c : ℝ} (hc : 1 / 8 ≤ c) (hc' : c < 1 / 2) : cap c = 1 := by
  have h₁ : 1 ≤ cap c := by
    rw [cap, Nat.one_le_floor_iff]
    apply Real.le_sqrt_of_sq_le
    linarith
  have h₂ : cap c < 2 := by
    rw [cap, Nat.floor_lt (Real.sqrt_nonneg _)]
    rw [Nat.cast_ofNat, Real.sqrt_lt (by linarith) (by norm_num)]
    linarith
  omega

/-- An explicit lower threshold for log d depending only on c and the
additive constant in the canonical height floor. -/
def floorThreshold (c C : ℝ) : ℝ :=
  ((cap c : ℝ) + 1) ^ 2 * C / (((cap c : ℝ) + 1) ^ 2 / 8 - c)

theorem lastIndex_le_cap {c C L h : ℝ} (hc : 0 < c) (hL : 0 ≤ L)
    (hh : 0 < h) (hfloor : L / 8 - C ≤ h) (hlarge : floorThreshold c C < L) :
    lastIndex (c * L) h ≤ cap c := by
  have hgap : 0 < ((cap c : ℝ) + 1) ^ 2 / 8 - c := by linarith [cap_gap c]
  have hb := (div_lt_iff₀ hgap).mp hlarge
  by_contra! ht
  have he := (le_lastIndex (mul_nonneg hc.le hL) hh (cap c + 1)).mp ht
  push_cast at he
  have hf := mul_le_mul_of_nonneg_left hfloor (sq_nonneg ((cap c : ℝ) + 1))
  linarith

/-- Positive multiples of a primitive generator, modulo sign, with a
torsion label. This is an input about the free Mordell-Weil line,
its directions and canonical height. -/
structure FreeLine (w : ℕ) (T h : ℝ) (S : ℕ → Finset ℚ) where
  label : ℕ × Fin w → ℚ
  inj : Set.InjOn label {p | 0 < p.1}
  mem : ∀ k : ℕ, 0 < k → ∀ x : ℚ, x ∈ S k ↔
    ∃ p : ℕ × Fin w, 0 < p.1 ∧ label p = x ∧ (p.1 : ℝ) ^ 2 * h ≤ T / (k : ℝ) ^ 2

namespace FreeLine

variable {w : ℕ} {T h : ℝ} {S : ℕ → Finset ℚ}

theorem directions_eq (g : FreeLine w T h S) (hT : 0 ≤ T) (hh : 0 < h)
    {k : ℕ} (hk : 0 < k) :
    S k = (Ioc 0 (lastIndex T h / k) ×ˢ (univ : Finset (Fin w))).image g.label := by
  ext x
  rw [g.mem k hk x, mem_image]
  apply exists_congr
  intro p
  have hpow : 0 < (k : ℝ) ^ 2 := by positivity
  have he : p.1 ≤ lastIndex T h / k ↔ (p.1 : ℝ) ^ 2 * h ≤ T / (k : ℝ) ^ 2 := by
    rw [Nat.le_div_iff_mul_le hk, le_lastIndex hT hh, le_div_iff₀ hpow, Nat.cast_mul, mul_pow]
    ring_nf
  simp only [mem_product, mem_Ioc, mem_univ, and_true, he]
  constructor
  · exact fun ⟨hp, he', hb⟩ => ⟨⟨hp, hb⟩, he'⟩
  · exact fun ⟨⟨hp, hb⟩, he'⟩ => ⟨hp, he', hb⟩

theorem card (g : FreeLine w T h S) (hT : 0 ≤ T) (hh : 0 < h)
    {k : ℕ} (hk : 0 < k) : (S k).card = (lastIndex T h / k) * w := by
  rw [g.directions_eq hT hh hk, card_image_of_injOn (g.inj.mono ?_), card_product]
  · simp
  · exact fun p hp => (mem_Ioc.mp (mem_product.mp hp).1).1

end FreeLine

def moebiusTotal (b : ℕ) (A : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Ioc 0 b, (μ k : ℝ) * A k

theorem moebius_extension {a b : ℕ} (ha : a ≠ 0) (hab : a ≤ b) :
    (∑ k ∈ Ioc 0 b, (μ k : ℝ) * ((a / k : ℕ) : ℝ)) = 1 := by
  refine Eq.trans ?_ (sum_Ioc_moebius_mul_div_eq_one ha)
  symm
  apply sum_subset
  · exact fun k hk => mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1, (mem_Ioc.mp hk).2.trans hab⟩
  · intro k hk hka
    have hlt : a < k := lt_of_not_ge fun h => hka (mem_Ioc.mpr ⟨(mem_Ioc.mp hk).1, h⟩)
    simp [Nat.div_eq_of_lt hlt]

theorem FreeLine.inversion {T h : ℝ} {b w : ℕ} {S : ℕ → Finset ℚ}
    (g : FreeLine w T h S) (hT : 0 ≤ T) (hh : 0 < h) (hs : (S 1).Nonempty)
    (hb : lastIndex T h ≤ b) :
    moebiusTotal b (fun k => (S k).card) = (w : ℝ) := by
  have ha : lastIndex T h ≠ 0 := by
    intro he
    have hpos := card_pos.mpr hs
    rw [g.card hT hh one_pos, he] at hpos
    simp at hpos
  calc
    _ = (∑ k ∈ Ioc 0 b, (μ k : ℝ) * ((lastIndex T h / k : ℕ) : ℝ)) * w := by
      rw [moebiusTotal, sum_mul]
      apply sum_congr rfl
      intro k hk
      rw [g.card hT hh (mem_Ioc.mp hk).1, Nat.cast_mul, mul_assoc]
    _ = _ := by rw [moebius_extension ha hb, one_mul]

end BeyondBox.TwistAsymptotic
