module

public import BeyondBox.Limit.Difference
public import BeyondBox.MultiplierMoment.Defs

/-!
# Quantitative uniform tests and the quadratic pair law
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs BeyondBox.Pairs.Limit
open scoped Classical

namespace BeyondBox.ApproxPath

open BeyondBox.MultiplierMoment

def closeZero (α z : ℝ) (w : ℕ) : Prop := ∃ k : ℤ, |α*w-k| ≤ z

def PairSaving (α σ ν s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
    |((pairs (closeZero α (s*(N:ℝ)^(-σ))) N).card : ℝ) - s*(N:ℝ)^(2-σ)| ≤
      C*(N:ℝ)^(2-σ-ν)

def signs : Finset ℤ := {1,-1,2,-2,4,-4}

def BoxTest (u : ℚ) (N : ℕ) (s σ ρ C : ℝ) : Prop :=
  (N:ℝ)^(σ+2*ρ) ≤ u.den ∧
  ∀ t : ℝ, s/2 ≤ t → t ≤ 2*s → ∀ x y : ℕ, x ≤ 2*N → y ≤ 2*N →
    |(F u.den u.num (initial x) (initial y) (initial ⌊t*(u.den:ℝ)*(N:ℝ)^(-σ)⌋₊) : ℝ) -
      t*(N:ℝ)^(-σ)*x*y| ≤ C*(N:ℝ)^(2-σ-ρ)

/-- It suffices to find one common rational approximation at each scale.
The tests at its six dilates use their own reduced denominators. -/
def ApproxTest (α σ ρ ν s : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∃ r : ℚ,
    |α-(r:ℝ)| ≤ C*(N:ℝ)^(-2-σ-ν) ∧
    ∀ j ∈ signs, BoxTest (j*r) N s σ ρ C

theorem F_mod {q : ℕ} {a b : ℤ} (hab : a ≡ b [ZMOD q]) (I J L : Finset ℤ) :
    F q a I J L = F q b I J L := by
  unfold F
  congr 1
  apply filter_congr
  rintro ⟨u,v,w⟩ _
  have ht := (hab.mul_right u).mul_right v
  exact ⟨fun h => ht.symm.trans h,fun h => ht.trans h⟩

theorem BoxTest.of_mod (u : ℚ) (N : ℕ) (s σ ρ C : ℝ)
    (hd : (N:ℝ)^(σ+2*ρ) ≤ u.den)
    (h : ∀ t : ℝ, s/2 ≤ t → t ≤ 2*s → ∀ x y : ℕ, x ≤ 2*N → y ≤ 2*N →
      |(F u.den (u.num%u.den).toNat (initial x) (initial y)
        (initial ⌊t*(u.den:ℝ)*(N:ℝ)^(-σ)⌋₊) : ℝ) -
        t*(N:ℝ)^(-σ)*x*y| ≤ C*(N:ℝ)^(2-σ-ρ)) :
    BoxTest u N s σ ρ C := by
  refine ⟨hd,?_⟩
  have hn : (u.den:ℤ) ≠ 0 := by exact_mod_cast u.den_pos.ne'
  have hm : u.num ≡ ((u.num%u.den).toNat : ℤ) [ZMOD u.den] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ hn)]
    simp [Int.ModEq]
  intro t hl hu x y hx hy
  rw [F_mod hm]
  exact h t hl hu x y hx hy

end BeyondBox.ApproxPath
