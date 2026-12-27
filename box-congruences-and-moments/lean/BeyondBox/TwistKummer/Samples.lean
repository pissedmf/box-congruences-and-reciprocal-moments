module

public import BeyondBox.TwistKummer.Radical
public import BeyondBox.TwistKummer.Presentation
public import BeyondBox.RadicalBound.Coordinates
public import BeyondBox.RadicalBound.Source

/-!
# Primitive signed vectors for each cover, including the point at infinity
-/

@[expose] public section

noncomputable section

open BeyondBox.RadicalBound BeyondBox.GranvilleTwists OAI.NumberTheory.Vojta Filter Asymptotics Polynomial
open scoped Classical

namespace BeyondBox.TwistKummer.BinaryForm


variable {g : ℕ} (F : BinaryForm g)

/-- Both signs of a primitive vector are allowed. -/
abbrev Sample := {x : Pair // IsCoprime x.a x.b ∧ F.value x.a x.b ≠ 0}

def height (x : F.Sample) : ℝ := x.val.height

def signed (x : F.Sample) : ℤ := F.value x.val.a x.val.b

def size (x : F.Sample) : ℕ := (F.signed x).natAbs

def twist (x : F.Sample) : ℕ := (kernel (F.signed x)).natAbs

def part (x : F.Sample) : ℕ := squarePart (F.signed x)

theorem decompose (x : F.Sample) :
    F.size x = F.twist x * F.part x ^ 2 := natAbs_decomp _

theorem coeff_value (x : Pair) :
    Pair.value (Pair.coefficients (2*g+2) F.poly) x = F.value x.a x.b := by
  have hd : F.poly.natDegree < 2*g+2+1 := by rcases F.degree with h | h <;> omega
  let f : ℕ → ℤ → ℤ := fun i z ↦ z * x.a^i * x.b^(2*g+2-i)
  have ht := F.poly.sum_over_range' (f := f) (fun _ ↦ by simp [f]) _ hd
  rw [Finset.sum_range (fun i ↦ f i (F.poly.coeff i))] at ht
  simpa only [value, Pair.value, Pair.coefficients, Polynomial.sum_def, f, mul_assoc]
    using ht.symm

def growth : Growth F.height F.size (2*g+2) := by
  have h := Pair.growth (fun x : F.Sample ↦ x.val)
    (Pair.coefficients (2*g+2) F.poly) (fun x ↦ x.property.1)
    (fun x ↦ by rw [F.coeff_value]; exact x.property.2)
  simp only [F.coeff_value] at h
  exact h

abbrev Model := Models F.height F.size (2*g+2) 2

/-- The same geometry furnishes the pointwise, shell and full-box
statements for the actual integral form of this presentation. -/
theorem boxes (M : F.Model) (v : TruncatedHeightInequality) :
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ x, weight F.height F.size (2*g+2) x ≤ C * F.height x ^ (2+ε)) ∧
    BoxBound F.height (weight F.height F.size (2*g+2)) ∧
    ShellBound F.height (weight F.height F.size (2*g+2)) ∧
    BoxBound F.height (fun x ↦ F.part x) ∧ ShellBound F.height (fun x ↦ F.part x) := by
  obtain ⟨hp, hd⟩ := M.estimates F.growth v
  refine ⟨?_, radical_box F.growth hd, radical_shell F.growth hd,
    square_box F.growth hd F.decompose, square_shell F.growth hd F.decompose⟩
  intro ε he
  simpa only [Nat.cast_ofNat] using hp.bound F.growth ε he

theorem high (M : F.Model) (v : TruncatedHeightInequality) (hg : 2 ≤ g) :
    HighTail (2*g+2) F.height (fun x ↦ F.twist x) := by
  obtain ⟨hp, hd⟩ := M.estimates F.growth v
  exact high_tail F.growth hd hp F.decompose (by omega)

theorem quartic_count (Q : BinaryForm 1) (M : Q.Model) (v : TruncatedHeightInequality)
    {a b ε : ℝ} (ha : 0 ≤ a) (hb : 1 ≤ b) (he : 0 < ε) {S : ℝ → Finset Q.Sample}
    (hS : ∀ᶠ X in atTop, ∀ x ∈ S X, (Q.twist x : ℝ) ≤ X ∧ Q.height x ≤ b * X ^ a) :
    (fun X ↦ ((S X).card : ℝ)) =O[atTop] fun X ↦ X ^ (1/2+ε) :=
  quartic Q.growth (M.estimates Q.growth v).2 Q.decompose ha hb he hS

end BeyondBox.TwistKummer.BinaryForm
