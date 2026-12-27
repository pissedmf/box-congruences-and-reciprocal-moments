module

public import BeyondBox.SphereCaps.Denominator
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Sites, radii and the uniform cap inequalities
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.SphereCaps

def InCube (z : Vec ℝ) (r : ℝ) (x : Vec ℤ) : Prop :=
  ∀ i, |(x i : ℝ) - z i| ≤ r

def RationalSites (Q : Form) (c : Vec ℚ) (u : ℚ) (z : Vec ℝ) (r : ℝ)
    (S : Finset (Vec ℤ)) : Prop :=
  ∀ x ∈ S, Q.q (fun i => (x i : ℚ) - c i) = u ∧ InCube z r x

def offset (c : Vec ℝ) (x : Vec ℤ) : Vec ℝ := fun i => (x i : ℝ) - c i

def Sites (Q : Form) (c : Vec ℝ) (R : ℝ) (z : Vec ℝ) (r : ℝ)
    (S : Finset (Vec ℤ)) : Prop :=
  ∀ x ∈ S, Q.q (offset c x) = R^2 ∧ InCube z r x

def estimate (b R r ε : ℝ) : ℝ := (1+r)^ε * (1+r^2/(b*R))

def embed (c : Vec ℚ) : Vec ℝ := fun i => (c i : ℝ)

theorem norm_cast (Q : Form) (x : Vec ℤ) (c : Vec ℚ) :
    Q.q (offset (embed c) x) = (Q.q (fun i => (x i : ℚ) - c i) : ℚ) := by
  change Q.q (fun i => (x i : ℝ) - (c i : ℝ)) = _
  simpa using (Q.q_rat_real (fun i => (x i : ℚ) - c i)).symm

def RationalEstimate (Q : Form) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
    ∀ (c : Vec ℚ) (R : ℝ) (z : Vec ℝ) (r : ℝ) (S : Finset (Vec ℤ)),
      0 < R → 0 ≤ r → Sites Q (embed c) R z r S →
        (S.card : ℝ) ≤ A * estimate (den (embed c)) R r ε

/-- The `ℓ∞` version also controls Euclidean caps and is convenient
for projection to coordinate slices. -/
def CubeBound (Q : Form) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
    ∀ (c : Vec ℝ) (R : ℝ) (z : Vec ℝ) (r : ℝ) (S : Finset (Vec ℤ)),
      0 < R → 0 ≤ r → Sites Q c R z r S →
        (S.card : ℝ) ≤ A * estimate (den c) R r ε

/-- Euclidean distance written by its square. -/
def Ball {d : ℕ} (z : Fin d → ℝ) (r : ℝ) (x : Fin d → ℤ) :=
  (∑ i, ((x i : ℝ) - z i) ^ 2) ≤ r ^ 2

theorem Ball.coordinate {d : ℕ} {z : Fin d → ℝ} {r : ℝ} {x : Fin d → ℤ}
    (h : Ball z r x) (hr : 0 ≤ r) (i : Fin d) : |(x i : ℝ) - z i| ≤ r := by
  apply le_of_sq_le_sq _ hr
  rw [sq_abs]
  exact (single_le_sum (f := fun i => ((x i : ℝ) - z i)^2) (fun i _ => sq_nonneg _)
    (mem_univ i)).trans h

/-- C05, Theorem 1, as a finite-subset inequality, uniform in both
centres and both radii. The nonrational case has `den c = 0`. -/
def CapBound (Q : Form) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧
    ∀ (c : Vec ℝ) (R : ℝ) (z : Vec ℝ) (r : ℝ) (S : Finset (Vec ℤ)),
      0 < R → 0 ≤ r →
      (∀ x ∈ S, Q.q (offset c x) = R^2 ∧ Ball z r x) →
        (S.card : ℝ) ≤ A * (1+r)^ε * (1+r^2/(den c * R))

theorem CubeBound.cap {Q : Form} (h : CubeBound Q) : CapBound Q := by
  intro ε hε
  obtain ⟨A,hA,h⟩ := h ε hε
  refine ⟨A,hA,?_⟩
  intro c R z r S hR hr hs
  rw [mul_assoc]
  exact h c R z r S hR hr (fun x hx => ⟨(hs _ hx).1,(hs _ hx).2.coordinate hr⟩)

end BeyondBox.SphereCaps
