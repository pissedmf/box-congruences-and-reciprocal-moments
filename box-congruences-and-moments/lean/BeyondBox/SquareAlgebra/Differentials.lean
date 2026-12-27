module

public import BeyondBox.SquareAlgebra.Charts
public import BeyondBox.SquareAlgebra.Selection
public import BeyondBox.SquareAlgebra.Projection
public import BeyondBox.Jacobian.Partial
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp

/-!
# Independent logarithmic forms on a component with dominant projection
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra

open Icosahedron MvPolynomial Submodule

abbrev Form (K : Type*) [Field K] := Derivation ℤ K K → K

def along {s : ℕ} (b : Bool) (i : Fin s) : Slot s := (i,b)

variable {s : ℕ} {K : Type*} [Field K] [CharZero K]

def raw (z : Slot s → K) (i : Slot s) : Form K := fun D => D (z i)

def firstCol (u v : K) : Vec K := onD (2*u + 15) (v + 90) (L₁ 1 (2*u + 15) (v + 90))
def secondCol (u v : K) : Vec K := onD (2*u + 15) (v + 90) (L₂ 1 (2*u + 15) (v + 90))

def delta (u v : K) : K := ((firstCol u v).cross (secondCol u v)).z

omit [CharZero K] in
theorem delta_eq (u v : K) : delta u v = -1944 * F u v := by
  unfold delta firstCol secondCol
  rw [cross_D]
  have h := centered_branch 1 u v
  rw [mul_one, one_pow, mul_one, R_one] at h
  simp only [Vec.scale, rowD, h]
  ring

def dual₁ (u v : K) : Form K := fun D =>
  ((secondCol u v).y * (2 * D u) - (secondCol u v).x * D v) / delta u v

def dual₂ (u v : K) : Form K := fun D =>
  (-(firstCol u v).y * (2 * D u) + (firstCol u v).x * D v) / delta u v

def forms (z : Slot s → K) (i : Slot s) : Form K :=
  if i.2 then dual₂ (z (i.1,false)) (z (i.1,true))
  else dual₁ (z (i.1,false)) (z (i.1,true))

private theorem span_at (u v : K) (hF : F u v ≠ 0) (W : Submodule K (Form K))
    (h₁ : dual₁ u v ∈ W) (h₂ : dual₂ u v ∈ W) :
    (fun D : Derivation ℤ K K => D u) ∈ W ∧ (fun D : Derivation ℤ K K => D v) ∈ W := by
  have hd : delta u v ≠ 0 := by rw [delta_eq]; exact mul_ne_zero (by norm_num) hF
  constructor
  · have he : (fun D : Derivation ℤ K K => D u) =
        ((firstCol u v).x / 2) • dual₁ u v + ((secondCol u v).x / 2) • dual₂ u v := by
      funext D
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dual₁, dual₂]
      field_simp
      simp only [delta, Vec.cross]
      ring
    rw [he]
    exact W.add_mem (W.smul_mem _ h₁) (W.smul_mem _ h₂)
  · have he : (fun D : Derivation ℤ K K => D v) =
        (firstCol u v).y • dual₁ u v + (secondCol u v).y • dual₂ u v := by
      funext D
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, dual₁, dual₂]
      field_simp
      simp only [delta, Vec.cross]
      ring
    rw [he]
    exact W.add_mem (W.smul_mem _ h₁) (W.smul_mem _ h₂)

theorem raw_mem_span (z : Slot s → K) (h : ∀ i, F (z (i,false)) (z (i,true)) ≠ 0)
    (i : Slot s) : raw z i ∈ span K (Set.range (forms z)) := by
  obtain ⟨i, b⟩ := i
  have hm := span_at _ _ (h i) (span K (Set.range (forms z)))
    (subset_span ⟨(i,false), rfl⟩) (subset_span ⟨(i,true), rfl⟩)
  cases b
  · exact hm.1
  · exact hm.2

theorem projected_independent (z : Slot s → K) (b : Fin s → Slot s)
    (I : Ideal (MvPolynomial (Slot s) ℚ)) (hd : DenseProjection b I)
    (hg : ∀ P : MvPolynomial (Slot s) ℚ, aeval z P = 0 ↔ P ∈ I) :
    LinearIndependent K (raw z ∘ b) := by
  have hi : AlgebraicIndependent ℚ (z ∘ b) := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hp
    exact hd P hp ((hg _).mp (by rwa [aeval_rename]))
  rw [Fintype.linearIndependent_iff]
  intro a ha j
  obtain ⟨D, _, hD⟩ := Jacobian.partials hi (fun i => if i = j then 1 else 0)
  have e := congrFun ha D
  change (∑ i, a i • raw z (b i)) D = (0 : Form K) D at e
  simp only [Function.comp_apply] at hD
  simpa [raw, hD] using e

theorem selected_log_forms (z : Slot s → K) (b : Fin s → Slot s)
    (I : Ideal (MvPolynomial (Slot s) ℚ)) (hd : DenseProjection b I)
    (hg : ∀ P : MvPolynomial (Slot s) ℚ, aeval z P = 0 ↔ P ∈ I)
    (h : ∀ i, F (z (i,false)) (z (i,true)) ≠ 0) :
    ∃ e : ℕ, s ≤ e ∧ ∃ a : Fin e → Slot s, Function.Injective a ∧
      LinearIndependent K (forms z ∘ a) ∧
      span K (Set.range (forms z ∘ a)) = span K (Set.range (forms z)) :=
  select_generators (projected_independent z b I hd hg) _ (fun i => raw_mem_span z h (b i))

end BeyondBox.SquareAlgebra
