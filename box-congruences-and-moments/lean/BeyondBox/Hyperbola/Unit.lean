module

public import BeyondBox.Hyperbola.Transform

/-!
# The external unit estimate and elementary changes of coefficient
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Endpoint
open scoped Topology

namespace Hyperbola

variable {a h : ℤ} {q d j b u v m n : ℕ} {x X y Y U V Z C : ℝ}

/-- Shparlinski, Modular hyperbolas, (10), with slack uniform for q ≤ Z^202.
Real endpoints only change the expected count by O(1). -/
def UnitEstimate :=
  ∀ᶠ Z : ℝ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ Z^202 →
    ∀ h : ℤ, IsCoprime h (q:ℤ) →
    ∀ x X y Y : ℝ, 0 ≤ x → x ≤ X → X-x ≤ q → 0 ≤ y → y ≤ Y → Y-y ≤ q →
    |count 1 h q x X y Y - (X-x)*(Y-y)*((q.totient:ℝ)/q^2)| ≤ Z*√(q:ℝ)

def Local (Z : ℝ) (q : ℕ) (a h : ℤ) (D : ℝ) :=
  ∀ x X y Y : ℝ, 0 ≤ x → x ≤ X → X-x ≤ q → 0 ≤ y → y ≤ Y → Y-y ≤ q →
    |count a h q x X y Y - (X-x)*(Y-y)*D| ≤ Z*√(q:ℝ)

theorem unit_change (ha : IsCoprime a (q:ℤ)) (hh : IsCoprime h (q:ℤ)) :
    ∃ k : ℤ, IsCoprime k (q:ℤ) ∧ congr a h q = congr 1 k q := by
  obtain ⟨r,s,he⟩ := ha
  have hi : IsCoprime r (q:ℤ) := ⟨a,s,by rwa [mul_comm a]⟩
  refine ⟨r*h,hi.mul_left hh,?_⟩
  funext p
  apply propext
  rw [congr,congr,one_mul]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨r*k+s*p.1*p.2,?_⟩
    linear_combination r*hk - p.1*p.2*he
  · rintro ⟨k,hk⟩
    refine ⟨a*k-s*h,?_⟩
    linear_combination a*hk + h*he

theorem nonunit_empty (ha : ¬IsCoprime a (q:ℤ)) (hh : IsCoprime h (q:ℤ)) :
    box a h q x X y Y = ∅ := by
  apply filter_eq_empty_iff.mpr
  rintro ⟨u,v⟩ _ ⟨k,hk⟩
  obtain ⟨r,s,he⟩ := hh
  apply ha
  refine ⟨r*u*v,s-r*k,?_⟩
  change a*u*v-h=q*k at hk
  linear_combination r*hk + he

theorem unit_local (hU : UnitEstimate) :
    ∀ᶠ Z : ℝ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ Z^202 →
      ∀ a h : ℤ, IsCoprime h (q:ℤ) → ∃ D, Local Z q a h D := by
  filter_upwards [hU,eventually_ge_atTop (0:ℝ)] with Z hu hz
  intro q hq hZ a h hh
  by_cases ha : IsCoprime a (q:ℤ)
  · obtain ⟨k,hk,hc⟩ := unit_change ha hh
    refine ⟨(q.totient:ℝ)/q^2,?_⟩
    unfold Local count box
    rw [hc]
    exact hu q hq hZ k hk
  refine ⟨0,?_⟩
  intro x X y Y _ _ _ _ _ _
  simp only [count,nonunit_empty ha hh,card_empty,Nat.cast_zero,mul_zero,sub_zero,abs_zero]
  positivity

end Hyperbola

end BeyondBox.Pairs
