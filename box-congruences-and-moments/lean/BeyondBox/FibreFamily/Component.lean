module

public import BeyondBox.FibreFamily.Presentation
public import BeyondBox.FibreFamily.Fibre

/-!
# An independent family directly from the generic table and a special component
-/

@[expose] public section

noncomputable section

open Finset Module BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K : Type} [Field K] {D : Scale K} {A : Subfield K}
  {r z : K} {m b d n N ℓ : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m}

theorem Root.step_pos (R : Root D A r m) : 0 < R.step := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr R.positive
  have h : 0 < (R.den:ℝ)*R.step := by rw [R.slope]; positivity
  exact pos_of_mul_pos_right h (Nat.cast_nonneg R.den)

abbrev Slot (m : ℕ) := Fin 2 × Fin (2*m+1)

namespace Contact

variable (C : Contact R γ d b)

def table (i : Slot m) : D.ring := D.inside ((C.motion i.1).integral.high i.2.val)

theorem table_in (i : Slot m) : (C.table i : K) ∈ A :=
  (C.motion i.1).integral.mem i.2.val

def low (f : Fin n → Slot m) : Finset (Fin n) :=
  univ.filter fun i => C.l ≤ (f i).2.val ∧
    (f i).2.val * R.den ≤ (C.motion (f i).1).cap

end Contact

/-- Specialization data. The selected coordinate residues are algebraically
independent, with many chosen at low indices. The Hilbert polynomial
comparison concerns the generic table over the rational base field. -/
structure Component (C : Contact R γ d b) (N : ℕ) where
  k : Type
  [field : Field k]
  [coeff : Algebra k K]
  [residue : Algebra k D.Res]
  ground : ∀ a, algebraMap k K a ∈ A
  n : ℕ
  choice : Fin n → Slot m
  independent : IndependentLifts k D (C.table ∘ choice)
  many : 8*m ≤ (C.low choice).card*N
  generic : Projection.growth k r D C.table choice (d^(4*m+2))
  completion : DenseAt D A (Projection.table k r D C.table)

attribute [instance] Component.field Component.coeff Component.residue

namespace Component

variable {C : Contact R γ d b} (W : Component C N)

def block (j : Fin 2) :=
  (C.low W.choice).filter (fun i => (W.choice i).1 = j)

theorem precise_branch (j : Fin 2) (h : (C.low W.choice).card ≤ 2*(W.block j).card) :
    ∃ B : Branch (C.motion j) d N, B.low.card = (W.block j).card := by
  let P := Projection.coordinate W.k r D (C.table ∘ W.choice)
  have hp : P ≤ A := Projection.contain _ _ _ _ W.ground R.ground
    (fun i => C.table_in (W.choice i))
  let := (Subfield.inclusion (ground_mono D hp)).toAlgebra
  let := residue_tower (D := D) hp
  let S := Projection.fieldSpace W.k r D C.table W.choice
  let H : Hilbert S (d^(4*m+2)) := Projection.bound _ _ _ _ _ W.generic
  have hs : ∀ a : Size.ground D A, (a:D.Res) ∈ reduction D P S :=
    DenseAt.residues C.table W.choice W.completion
  let := H.finite_projection
  let := finite_residue H hs
  have hr := W.independent.with_root R.value R.step_pos
  obtain ⟨φ,v,hv,hg,he⟩ := on_ground (P := P) W.independent.free hr
  let := φ.toAlgebra
  refine ⟨{
    P := P
    generic := S
    residues := hs
    hilbert := H
    k := W.k
    n := W.n
    basis := v
    free := hv
    generates := hg
    low := W.block j
    slot i := (W.choice i).2.val
    cutoff := ?_
    identify := ?_
    many := W.many.trans (Nat.mul_le_mul_right N h) },rfl⟩
  · intro i hi
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    have hc := (mem_filter.mp h₁).2.2
    rwa [h₂] at hc
  intro i hi
  have hj := (mem_filter.mp hi).2
  rw [(C.motion j).integral.coeff]
  apply Subtype.ext
  change D.red (D.inside ((C.motion j).integral.high (W.choice i).2.val)) =
    (v i : D.Res)
  rw [he]
  exact congrArg (fun a => D.red (D.inside ((C.motion a).integral.high (W.choice i).2.val)))
    hj.symm

theorem branch (j : Fin 2) (h : (C.low W.choice).card ≤ 2*(W.block j).card) :
    Nonempty (Branch (C.motion j) d N) :=
  (W.precise_branch j h).elim (fun B _ => ⟨B⟩)

include W in
theorem some_branch : ∃ j : Fin 2, Nonempty (Branch (C.motion j) d N) := by
  obtain ⟨j,hj⟩ := choose_block (C.low W.choice) (fun i => (W.choice i).1)
  exact ⟨j,W.branch j hj⟩

end Component

end BeyondBox.FibreFamily
