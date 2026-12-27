module

public import BeyondBox.MomentGeometry.Pruning
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Tactic.GCongr

/-!
# Product sampling and avoidance of exceptional restrictions
-/

@[expose] public section

noncomputable section

section

open Finset Function
open scoped Classical

namespace BeyondBox.MomentGeometry.Selection

variable {I J κ X Y : Type} [Fintype κ] {ℓ p R : ℕ} [Fact ℓ.Prime]

/-- Extend vanishing from a product by testing one coordinate at a time. -/
theorem tensor {U : Type} [Fintype U] [DecidableEq U] (P : U → Y → Prop)
    (F : (U → Y) → ℝ)
    (step : ∀ q i, (∀ y, P i y → F (update q i y) = 0) → ∀ y, F (update q i y) = 0)
    (h : ∀ q, (∀ i, P i (q i)) → F q = 0) : ∀ q, F q = 0 := by
  have aux (s : Finset U) (q : U → Y) (hq : ∀ i ∉ s, P i (q i)) : F q = 0 := by
    induction s using Finset.induction_on generalizing q with
    | empty => exact h q (fun i => hq i (notMem_empty _))
    | insert i s hi ih =>
      rw [← update_eq_self i q]
      apply step
      intro y hy
      refine ih _ fun j hj => ?_
      by_cases e : j = i
      · simpa [e] using hy
      rw [update_of_ne e]
      exact hq j (by simp [hj,e])
  exact fun q => aux univ q (by simp)

/-- Square integrability on the interval is encoded by Features. These
columns describe their evaluation on the entire support, including the
choice of lifts of residue parameters. -/
structure Chart (X I J κ Y : Type) [Fintype κ] (ℓ : ℕ) [Fact ℓ.Prime]
    (s : X → κ → ZMod ℓ) (c : ZMod ℓ → J → ℝ) (b : X → I → ℝ) where
  keep : ZMod ℓ → Prop
  atPoint : X → ZMod ℓ → Y
  φ : Y → I × J → ℝ
  values : ∀ x u, keep u → ∀ q, φ (atPoint x u) q = b x q.1 * c u q.2
  zero : ∀ u, ¬keep u → ∀ j, c u j = 0

variable [Fintype I] [Fintype J] {s : X → κ → ZMod ℓ}
  {c : ZMod ℓ → J → ℝ} {b : X → I → ℝ} (P : Chart X I J κ Y ℓ s c b)

def Chart.Hits (a : Form κ ℓ) (y : Y) :=
  ∃ x, P.keep (affine (s x) a) ∧ y = P.atPoint x (affine (s x) a)

theorem Chart.extend {a : Form κ ℓ} (h : Detects (sample s b c a)) (F : Y → ℝ)
    (hf : ∃ w : I × J → ℝ, ∀ y, F y = ∑ q, w q * P.φ y q)
    (hz : ∀ y, P.Hits a y → F y = 0) : ∀ y, F y = 0 := by
  obtain ⟨w,hw⟩ := hf
  have h₀ : ∀ q, w q = 0 := by
    refine h w fun x => ?_
    by_cases hk : P.keep (affine (s x) a)
    · have h' := hz _ ⟨x,hk,rfl⟩
      rw [hw] at h'
      simp only [P.values _ _ hk] at h'
      exact h'
    simp [sample,P.zero _ hk]
  intro y
  simp [hw,h₀]

theorem Chart.product {a : Form κ ℓ} (h : Detects (sample s b c a))
    (F : (Fin R → Y) → ℝ)
    (hf : ∀ y i, ∃ w : I × J → ℝ, ∀ z, F (update y i z) = ∑ q, w q * P.φ z q)
    (hz : ∀ y, (∀ i, P.Hits a (y i)) → F y = 0) : ∀ y, F y = 0 :=
  tensor (fun _ => P.Hits a) F (fun y i => P.extend h _ (hf y i)) hz

end BeyondBox.MomentGeometry.Selection

end

/-!
## Bounded integral affine lifts retaining the selected congruences
-/

section

open Finset Function
open scoped Classical

namespace BeyondBox.MomentGeometry.Selection

variable {κ Y : Type} [Fintype κ] {ℓ p R : ℕ} [Fact ℓ.Prime]

def digit (a : Form κ ℓ) : Option κ → ZMod ℓ
  | none => a.1
  | some i => a.2 i

def lift (u : ZMod ℓ) (i : Fin p) : ℤ := (u.val:ℤ) + ℓ * (i.val:ℤ)

theorem lift_bounds (u : ZMod ℓ) (i : Fin p) : 0 ≤ lift u i ∧ lift u i < (ℓ:ℤ) * p := by
  refine ⟨by unfold lift; positivity,?_⟩
  have hu := u.val_lt
  have hh := Nat.mul_le_mul_left ℓ i.isLt
  rw [Nat.mul_succ] at hh
  unfold lift
  exact_mod_cast (show u.val + ℓ*i.val < ℓ*p by omega)

theorem lift_cast (u : ZMod ℓ) (i : Fin p) : ((lift u i : ℤ) : ZMod ℓ) = u := by
  simp [lift]

theorem lift_inj (u : ZMod ℓ) :
    Function.Injective (fun i : Fin p => ((lift u i:ℤ) : ℝ)) := by
  intro i j e
  have h : lift u i = lift u j := Int.cast_injective e
  unfold lift at h
  have hz : (ℓ:ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne ℓ)
  exact Fin.ext (by exact_mod_cast mul_left_cancel₀ hz (add_left_cancel h))

def Lifts (a : Form κ ℓ) (p : ℕ) (b : Option κ → ℤ) :=
  ∀ j, ∃ i : Fin p, b j = lift (digit a j) i

def value (b : Option κ → ℤ) (x : κ → ℤ) := b none + ∑ i, b (some i) * x i

theorem congruence {a : Form κ ℓ} {b : Option κ → ℤ} (h : Lifts a p b) (x : κ → ℤ) :
    (value b x : ZMod ℓ) = affine (fun i => x i) a := by
  have he (j) : (b j : ZMod ℓ) = digit a j := by
    obtain ⟨i,hi⟩ := h j
    rw [hi,lift_cast]
  simp [value,he,digit,affine]

omit [Fintype κ] in
theorem bounds {a : Form κ ℓ} {b : Option κ → ℤ} (h : Lifts a p b) :
    ∀ j, 0 ≤ b j ∧ b j < (ℓ:ℤ)*p := by
  intro j
  obtain ⟨i,hi⟩ := h j
  rw [hi]
  exact lift_bounds _ _

/-- The grid of coefficient lifts detects any polynomial whose degree
in each variable is strictly less than p. -/
theorem grid (a : Form κ ℓ) (F : (Option κ → ℤ) → ℝ)
    (hf : ∀ b i, ∃ f : Polynomial ℝ, f.natDegree < p ∧
      ∀ z, F (update b i z) = f.eval (z:ℝ))
    (hz : ∀ b, Lifts a p b → F b = 0) : ∀ b, F b = 0 := by
  refine tensor (fun j z => ∃ i : Fin p, z = lift (digit a j) i) F ?_ hz
  intro b i h z
  obtain ⟨f,hd,he⟩ := hf b i
  have he' : f = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero f
    (lift_inj (p := p) (digit a i))
    (fun j => by rw [← he]; exact h _ ⟨j,rfl⟩) (by simpa only [Fintype.card_fin] using hd)
  rw [he,he',Polynomial.eval_zero]

end BeyondBox.MomentGeometry.Selection

end
