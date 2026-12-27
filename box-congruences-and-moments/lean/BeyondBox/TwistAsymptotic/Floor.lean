module

public import BeyondBox.TwistAsymptotic.Signed
public import BeyondBox.TwistAsymptotic.Conditional
public import BeyondBox.TwistAsymptotic.Short

/-!
# The height floor and the pair versus primitive-line dichotomy
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.TwistAsymptotic

def floorCost (A B : ℤ) (C : ℝ) : ℝ :=
  C + Real.log (1 + |(A : ℝ)| + |(B : ℝ)|) / 8

variable {A B : ℤ} {H : ℕ → ℚ → ℝ} {C c X α : ℝ} {d w : ℕ}

/-- The lower height floor for the actual moving rows, with its additive
constant obtained directly from the binary quartic. -/
theorem canonical_floor (g : HeightData A B H C) (hd : d ∈ positiveTwists X)
    {x : ℚ} (hx : x ∈ pointRows A B H C α X d) :
    Real.log d / 8 - floorCost A B C ≤ H d x := by
  obtain ⟨hp, _, hs⟩ := positiveTwists_mem.mp hd
  obtain ⟨hm, he⟩ := point_squarePart g hd hx
  obtain ⟨y, hy⟩ := ((pointRows_mem g hd).mp hx).1
  have hn : 0 < naive x := lt_of_lt_of_le (by exact_mod_cast x.den_pos) (le_max_right _ _)
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hp
  have h1 : 1 ≤ (squarePart (rawQ A B x) : ℝ) := by
    exact_mod_cast (show 1 ≤ squarePart (rawQ A B x) from hm)
  have he' : (rawQ A B x : ℝ) = (d : ℝ) * (squarePart (rawQ A B x) : ℝ) ^ 2 := by
    exact_mod_cast he
  have hb : (d : ℝ) ≤ |(rawQ A B x : ℝ)| := by
    refine (le_mul_of_one_le_right hd'.le (one_le_pow₀ h1 (n := 2))).trans ?_
    rw [← he']
    exact le_abs_self _
  have hlog := Real.log_le_log hd' (hb.trans (rawQ_abs (x := x) (H := naive x) le_rfl))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at hlog
  unfold floorCost
  linarith [g.lower d hp hs x y hy]

theorem rescale_sub (g : HeightData A B H C) (hc : 0 < c) (hd : d ∈ positiveTwists X)
    {k : ℕ} (hk : 0 < k) :
    rescale (pointRows A B H C) c X k d ⊆ rescale (pointRows A B H C) c X 1 d := by
  rw [rescale_one, rescale]
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k from hk)
  exact pointRows_mono g hd (sub_le_sub (div_le_self hc.le (one_le_pow₀ hk')) le_rfl)

/-- A signed model also identifies its least-height generator with an
actual eligible direction when the first row is occupied. -/
def PrimitiveRow (w : ℕ) (T : ℝ) (S : ℕ → Finset ℚ) (h : ℚ → ℝ) : Prop :=
  ∃ x ∈ S 1, 0 < h x ∧ Nonempty (FreeLine w T (h x) S)

theorem SignedLine.primitiveRow {G : Type*} [AddCommGroup G] {T : ℝ}
    {S : ℕ → Finset ℚ} {h : ℚ → ℝ} (s : SignedLine G w T S)
    (he : h (s.x s.generator) = s.height s.generator) (hs : (S 1).Nonempty) :
    PrimitiveRow w T S h := by
  obtain ⟨x, hx⟩ := hs
  obtain ⟨p, hp, _, hh⟩ := (s.free.mem 1 one_pos x).mp hx
  have hi : 1 ≤ (p.1 : ℝ) := by exact_mod_cast (show 1 ≤ p.1 from hp)
  have h₀ : s.height s.generator ≤ T / ((1 : ℕ) : ℝ) ^ 2 := by
    refine le_trans ?_ hh
    exact le_mul_of_one_le_left s.generator_pos.le (one_le_pow₀ hi)
  refine ⟨s.x s.generator, (s.mem 1 one_pos _).mpr ?_, ?_⟩
  · exact ⟨s.generator, by rw [s.primitive]; norm_num, rfl, h₀⟩
  · rw [he]
    exact ⟨s.generator_pos, ⟨s.free⟩⟩

/-- The geometric dichotomy: a row comes from one saturated line,
or every direction occurs in the independent-pair list. -/
def PairCases (A B : ℤ) (H : ℕ → ℚ → ℝ) (C c : ℝ) (w : ℕ)
    (U : ℝ → Finset ((ℕ × ℚ) × ℚ)) : Prop :=
  ∃ D₀ : ℝ, ∀ᶠ X in atTop, ∀ d ∈ positiveTwists X, D₀ < d →
    (rescale (pointRows A B H C) c X 1 d).Nonempty →
      PrimitiveRow w (c * Real.log d) (fun k => rescale (pointRows A B H C) c X k d) (H d) ∨
      ∀ x ∈ rescale (pointRows A B H C) c X 1 d, ∃ y, ((d, x), y) ∈ U X

end BeyondBox.TwistAsymptotic
