module

public import BeyondBox.FieldParameters.Residue
public import BeyondBox.FieldParameters.Partition

/-!
# Canonical finite partitions by simultaneous precision
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open MeasureTheory

namespace Partition
variable {Y X : Type*} [MeasurableSpace Y]

/-- Construct a partition by taking the image of each finite-valued
residue map. The point is only used to totalize the centre off the image. -/
def ofRead (point : Y) (read : ℕ → Y → X) (finite : ∀ n, (Set.range (read n)).Finite)
    (coherent : ∀ n y z, read (n+1) y = read (n+1) z → read n y = read n z)
    (measurable : ∀ n x, x ∈ Set.range (read n) → MeasurableSet {y | read n y = x}) :
    Partition Y X := by
  let c := fun n x ↦ if h : x ∈ Set.range (read n) then Classical.choose h else point
  have hc (n x) (h : x ∈ Set.range (read n)) : read n (c n x) = x := by
    unfold c
    rw [dite_eq_left h]
    exact Classical.choose_spec h
  exact {
    cell := fun n ↦ (finite n).toFinset
    read := read
    center := c
    forget := fun n x ↦ read n (c (n+1) x)
    mem := fun n y ↦ (finite n).mem_toFinset.mpr ⟨y,rfl⟩
    read_center := fun n x hx ↦ hc n x ((finite n).mem_toFinset.mp hx)
    coherent := fun n y ↦ coherent n _ _ (hc (n+1) _ ⟨y,rfl⟩)
    measured := fun n x hx ↦ measurable n x ((finite n).mem_toFinset.mp hx)
  }

end Partition

namespace Residue

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {p : Nat.Primes} {m b : ℕ}
    {C : ℝ} (A : Residue μ p m b C)

abbrev Code := ℕ × ℕ

def code {e : ℕ} (z : Digit p e) : Code := (z.1.val,z.2.val)

theorem code_injective {e : ℕ} : Function.Injective (code (p := p) (e := e)) :=
  fun _ _ h ↦ Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

def read (n : ℕ) (y : Y) := code (A.key (n + overhead b p) y)

theorem key_read {e n : ℕ} (he : e ≤ n + overhead b p) {y z : Y} (h : A.read n y = A.read n z) :
    A.key e y = A.key e z := A.coherent he y z (code_injective h)

theorem finite_read (n : ℕ) : (Set.range (A.read n)).Finite := by
  refine (Set.finite_range (code (p := p) (e := n + overhead b p))).subset ?_
  exact fun _ ⟨y,h⟩ ↦ ⟨_, h⟩

def cells : Partition Y Code :=
  Partition.ofRead A.point A.read A.finite_read
    (fun n y z h ↦ congrArg code (A.key_read (e := n + overhead b p) (by omega) h)) (by
      intro n x hx
      obtain ⟨y, rfl⟩ := hx
      simp only [read, code_injective.eq_iff]
      exact A.measurable _ _)

theorem finite_precision (n : ℕ) (y z : Y) (h : A.cells.read n y = A.cells.read n z) :
    min n (A.k y) = min n (A.k z) ∧ (A.k y < n → A.v y = A.v z ∧ A.d y = A.d z) := by
  have he := A.key_read (n := n) (e := n + overhead b p) le_rfl h
  constructor
  · have h₀ := A.valuation _ _ _ he
    unfold k
    unfold overhead at h₀
    omega
  · intro hy
    exact A.precision _ _ _ (Nat.add_le_add_right hy.le _) he

def row (e n : ℕ) (x : Code) : Digit p e := A.key e (A.cells.center n x)

theorem row_reads {e n : ℕ} (he : e ≤ n) (y : Y) :
    A.row e n (A.cells.read n y) = A.key e y :=
  A.key_read (n := n) (he.trans (Nat.le_add_right _ _))
    (A.cells.read_center _ _ (A.cells.mem _ _))

end Residue

end BeyondBox.FieldParameters
