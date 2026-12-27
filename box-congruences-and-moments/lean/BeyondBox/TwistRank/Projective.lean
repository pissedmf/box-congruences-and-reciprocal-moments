module

public import BeyondBox.TwistRank.Automorphisms
public import BeyondBox.TwistRank.Equivalence
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
# The projective stabilizer as a finite set of graphs
-/

@[expose] public section

noncomputable section

open Polynomial Filter
open scoped Classical

namespace BeyondBox.TwistRank

open BeyondBox.TwistKummer

namespace Mobius

theorem no_common (M : Mobius) (x : ℚ) :
    M.den.eval x = 0 → M.num.eval x ≠ 0 := by
  intro hd hn
  apply M.nonsingular
  simp only [den,num,eval_add,eval_mul,eval_C,eval_X] at hd hn
  linear_combination M.a * hd - M.c * hn

theorem at_of_cross (M N : Mobius) (h : M.num*N.den = N.num*M.den)
    {x y : ℚ} (he : M.At x y) : N.At x y := by
  have hx := congrArg (eval x) h
  rw [eval_mul,eval_mul,he.2] at hx
  have ha : N.num.eval x = y*N.den.eval x := by
    apply mul_right_cancel₀ he.1
    rw [← hx]
    ring
  refine ⟨?_,ha⟩
  intro hn
  exact N.no_common x hn (ha.trans (by rw [hn,mul_zero]))

theorem at_compose (M N : Mobius) {x y z : ℚ} (hxy : N.At x y) (hyz : M.At y z) :
    (M.compose N).At x z := by
  obtain ⟨hn,hd⟩ := M.compose_at N hxy
  exact ⟨by rw [hd]; exact mul_ne_zero hyz.1 hxy.1,by rw [hn,hd,hyz.2,mul_assoc]⟩

theorem has_value (M : Mobius) {x : ℚ} (h : M.den.eval x ≠ 0) :
    ∃ y, M.At x y := ⟨_,h,(div_mul_cancel₀ _ h).symm⟩

end Mobius

/-- Representatives are identified by their rational graphs. -/
def Stabilizer {g : ℕ} (F : BinaryForm g) :=
  {p : ℚ → ℚ → Prop // ∃ M : Mobius, M.Equivalent F F ∧ M.At = p}

namespace Stabilizer

variable {g : ℕ} {F : BinaryForm g}

def matrix (i : Stabilizer F) := i.property.choose

theorem same (i : Stabilizer F) : i.matrix.Equivalent F F := i.property.choose_spec.1

theorem graph (i : Stabilizer F) : i.matrix.At = i.val := i.property.choose_spec.2

def of_equiv (M : Mobius) (h : M.Equivalent F F) : Stabilizer F := ⟨M.At,M,h,rfl⟩

theorem represent {M : Mobius} (h : M.Equivalent F F) :
    (of_equiv M h).matrix.At = M.At := (of_equiv M h).graph

instance : Nonempty (Stabilizer F) :=
  ⟨of_equiv Mobius.identity (Mobius.equivalent_refl F)⟩

theorem distinct (i j : Stabilizer F) (h : i ≠ j) :
    i.matrix.num*j.matrix.den ≠ j.matrix.num*i.matrix.den := by
  intro he
  apply h
  apply Subtype.ext
  rw [← i.graph,← j.graph]
  funext x y
  exact propext ⟨Mobius.at_of_cross _ _ he, Mobius.at_of_cross _ _ he.symm⟩

theorem finite_of_genus (F : BinaryForm g) (hg : 2 ≤ g) : Finite (Stabilizer F) :=
  Mobius.finite_binary (AlgebraicClosure ℚ) matrix distinct F hg same

end Stabilizer
end BeyondBox.TwistRank
