module

public import BeyondBox.TwistKummer.Projection
public import BeyondBox.GranvilleTwists.Kernel

/-!
# Odd maps from a binary double cover and exact specialization
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistKummer

open BeyondBox.GranvilleTwists

variable {I : Type*}

/-- The function-field construction also applies over a geometric
extension, with w a square root of f(x₁). -/
def ordinates {K : Type*} [Field K] (z : I → K) (w : K) : Option I → K
  | none => w
  | some i => z i / w

theorem ordinates_odd {K : Type*} [Field K] (z : I → K) (w : K) (i : Option I) :
    ordinates z (-w) i = -ordinates z w i := by
  cases i <;> simp [ordinates, div_neg]

theorem ordinates_sq {K : Type*} [Field K] {z : I → K} {w : K}
    {F : Option I → K} (hw : w ≠ 0) (he : w^2 = F none)
    (hz : ∀ i, z i ^ 2 = F none * F (some i)) (i : Option I) :
    ordinates z w i ^ 2 = F i := by
  cases i with
  | none => exact he
  | some j =>
    rw [ordinates, div_pow, hz, ← he]
    field_simp

variable {f : ℚ → ℚ}

/-- Rational data at a regular parameter. Clearing squares gives
f(x₁) = F times a nonzero rational square. The integer value F is signed. -/
structure ChartValue (f : ℚ → ℚ) (I : Type*) where
  x : Option I → ℚ
  z : I → ℚ
  F : ℤ
  scale : ℚ
  nz : F ≠ 0
  scale_ne : scale ≠ 0
  cleared : f (x none) = F * scale^2
  graph : ∀ i, z i^2 = f (x none) * f (x (some i))

namespace ChartValue

variable (V : ChartValue f I)

def root : ℚ := squarePart V.F * V.scale

theorem root_ne : V.root ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (part_pos V.nz).ne') V.scale_ne

theorem root_sq : (kernel V.F:ℚ) * V.root ^ 2 = f (V.x none) := by
  rw [root, mul_pow, ← mul_assoc, V.cleared]
  exact congrArg (· * V.scale^2) (by exact_mod_cast (decomp V.F).symm)

def y (u : ℚ) : Option I → ℚ
  | none => u
  | some i => V.z i / ((kernel V.F:ℚ)*u)

theorem y_neg (u : ℚ) (i : Option I) : V.y (-u) i = -V.y u i := by
  cases i <;> simp [y, div_neg]

theorem y_sq (i : Option I) :
    (kernel V.F:ℚ) * (V.y V.root i)^2 = f (V.x i) := by
  cases i with
  | none => exact V.root_sq
  | some i =>
    have hk : (kernel V.F:ℚ) ≠ 0 := by exact_mod_cast (kernel_squarefree V.F).ne_zero
    have hr := V.root_ne
    rw [y, div_pow, V.graph, ← V.root_sq]
    field_simp

def Matches (P : Points f I) : Prop :=
  P.x = V.x ∧ ∀ i, (P.project i).z = V.z i

def Specializes (P : Points f I) : Prop :=
  P.d = kernel V.F ∧ P.x = V.x ∧
    (P.y = V.y V.root ∨ P.y = V.y (-V.root))

/-- Equality of the x coordinates alone would lose the relative signs.
The z coordinates force exactly the same sign choice in every coordinate. -/
theorem recovery {P : Points f I} (h : V.Matches P) : V.Specializes P := by
  have hh : (P.d:ℚ) * P.y none ^ 2 = (kernel V.F:ℚ) * V.root ^ 2 := by
    rw [P.on_twist, h.1, V.root_sq]
  have hd : P.d = kernel V.F := by
    refine Rat.sq_mul_squarefree_unique P.squarefree (kernel_squarefree V.F)
      (P.y none) V.root (P.nz _) ?_
    rw [mul_comm, hh, mul_comm]
  have hs : P.y none = V.root ∨ P.y none = -V.root := by
    rw [← sq_eq_sq_iff_eq_or_eq_neg]
    apply mul_left_cancel₀ P.d_ne
    rwa [← hd] at hh
  have hy : P.y = V.y (P.y none) := by
    funext j
    cases j with
    | none => rfl
    | some i =>
      rw [y, ← hd, ← h.2 i]
      apply (eq_div_iff (mul_ne_zero P.d_ne (P.nz _))).mpr
      exact mul_comm _ _
  refine ⟨hd, h.1, ?_⟩
  rcases hs with hs | hs
  · exact Or.inl (hy.trans (congrArg V.y hs))
  · exact Or.inr (hy.trans (congrArg V.y hs))

theorem sign {P : Points f I} (h : V.Specializes P) (hp : 0 < P.d) : 0 < V.F := by
  have hk : 0 < kernel V.F := h.1 ▸ hp
  have hs : 0 < (squarePart V.F:ℤ) := by exact_mod_cast part_pos V.nz
  exact (decomp V.F).symm ▸ mul_pos hk (pow_pos hs 2)

end ChartValue

end BeyondBox.TwistKummer
