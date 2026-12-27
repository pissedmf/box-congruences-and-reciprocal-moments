module

public import BeyondBox.TwistAsymptotic.Coefficient
public import BeyondBox.TwistAsymptotic.Area
public import BeyondBox.TwistDirections.Main

/-!
# The one-point assertions of the combined paper
-/

@[expose] public section

noncomputable section

open Finset Filter Topology MeasureTheory
open scoped Classical

namespace BeyondBox.TwistAsymptotic

open scoped Topology
open BeyondBox.TwistDirections BeyondBox.TwistKummer

/-- Euler profiles, archimedean truncations and local counting estimates
for the actual quartic, with the direction count fixed to the x-line
duplication height. The area and its positivity are proved separately. -/
structure SieveData (A B : ℤ) (J : Finset (Fin (factorCount A B + 1)))
    (K α : ℝ) (long : Bool) where
  P : Type
  V : Type
  W : Type
  countable : Countable P
  T : Profiles (factorCount A B + 1) P
  normal : volume.real (quarticDomain A B) * T.ca = 2 * branchCount A B * K
  short : long = false → α ≤ 1 / 88
  C : ℝ
  E : ℝ
  z : ℝ
  pos : 0 < C
  primitive : z ∈ Set.Icc (0 : ℝ) 1
  height : V → ℝ
  square : V → ℝ
  box : long = true → BoxBound height square
  frames : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ X in atTop,
    Nonempty (Frame T J W height square (realQ A B) long α η X C E z
      (countA A B α X) (X ^ (lossExp η)))

variable {A B : ℤ} {J : Finset (Fin (factorCount A B + 1))} {K α : ℝ} {long : Bool}

def SieveData.complete (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (s : SieveData A B J K α long) :
    DirectionalData J (branchCount A B) K α (countA A B α) where
  P := s.P
  V := s.V
  W := s.W
  countable := s.countable
  T := s.T
  Q := realQ A B
  continuous := realQ_continuous A B
  finite := realQ_finite h
  area_pos := realQ_positive h
  normal := s.normal
  long := long
  short := s.short
  C := s.C
  E := s.E
  z := s.z
  pos := s.pos
  primitive := s.primitive
  height := s.height
  square := s.square
  box := s.box
  frames := s.frames

def ShortInputs (A B : ℤ) (K : ℝ) (J : Finset (Fin (factorCount A B + 1))) : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 / 88 → Nonempty (SieveData A B J K t false)

theorem short_directional (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (hj : J.card = branchCount A B)
    (s : ShortInputs A B K J) (ht : 0 < α) (ha : α ≤ 1 / 88) :
    Tendsto (fun X => countA A B α X / mainScale (factorCount A B + 1) X) atTop
      (𝓝 ((branchCount A B : ℝ) * K * poly (factorCount A B + 1) (branchCount A B) (4 * α))) := by
  obtain ⟨d⟩ := s α ht ha
  have hm := directional_limit ht (by linarith) (SieveData.complete h d)
  rw [hj] at hm
  exact hm

theorem positive_constant (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (s : ShortInputs A B K J) : 0 < K := by
  obtain ⟨d⟩ := s (1 / 88) (by norm_num) le_rfl
  exact (SieveData.complete h d).positive

/-- The short branch uses no radical-density or independent-pair bounds.
At 1/88 the proof takes the limit from strictly smaller thresholds. -/
theorem short_one_point (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (hj : J.card = branchCount A B)
    (hs : UniformSurfaceBound) (s : ShortInputs A B K J) (ha : 0 < α) (hb : α ≤ 1 / 88) :
    Tendsto (fun X => countN A B α X / predicted A B K α X) atTop (𝓝 1) :=
  ratio_one (n := factorCount A B) (F := countN A B α) (factors_pos A B)
    (branchCount_le A B) (positive_constant h s) ha (by linarith)
    (one_point (height_data h) (simpleRoots_of_disc (by exact_mod_cast h))
      (branches_exact A B) (canonical_salberger h hs)
      (fun _ ht hu => short_directional h hj s ht hu) ha hb)

/-- Every positive shift rules out the cubic logarithmic exponent. -/
theorem cubic_scale_divergence (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0)
    (hj : J.card = branchCount A B) (hs : UniformSurfaceBound)
    (s : ShortInputs A B K J) (ha : 0 < α) :
    Tendsto (fun X => countN A B α X / mainScale (factorCount A B) X) atTop atTop :=
  comparison_diverges (n := factorCount A B) (j := branchCount A B)
    (height_data h) (simpleRoots_of_disc (by exact_mod_cast h)) (branches_exact A B)
    (canonical_salberger h hs) (fun _ ht hu => short_directional h hj s ht hu)
    (positive_constant h s) ha

/-- The larger range uses the pair theorem and the uniform square-part
estimate through the long branch of the directional sieve. -/
theorem extended_one_point (h : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (hj : J.card = branchCount A B)
    (s : SieveData A B J K α true) (p : PairInput A B α) (ha : 0 < α) (hb : α ≤ 1 / 8) :
    Tendsto (fun X => countN A B α X / predicted A B K α X) atTop (𝓝 1) := by
  have d := SieveData.complete h s
  have hm := directional_limit ha hb d
  rw [hj] at hm
  exact ratio_one (n := factorCount A B) (F := countN A B α) (factors_pos A B)
    (branchCount_le A B) d.positive ha hb
    (conditional_asymptotic (ℓ := factorCount A B + 1) (j := branchCount A B) (K := K)
      ha hb (branches_exact A B) (Eventually.of_forall fun _ _ hd =>
        pointRows_eligible (height_data h) (branches_exact A B) hd) (PairInput.rows h ha p) hm)

end BeyondBox.TwistAsymptotic
