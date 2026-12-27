module

public import BeyondBox.TwistRank.Lift
public import BeyondBox.TwistRank.Frobenius

/-!
# From the Frobenius tests to a common row subgroup
-/

@[expose] public section

noncomputable section

open Function
open scoped Classical

namespace BeyondBox.TwistRank

variable {V : Type*} [AddCommGroup V] {M : ℕ} {S : AddSubgroup (V × V)}


/-- A subalgebra consisting of triangular matrices preserves a common
coordinate line, even if triangularity initially allows either orientation. -/
theorem Reduced.common_axis {p : ℕ} [Fact p.Prime]
    (h : ∀ a b c d : ZMod p, Reduced S a b c d → b*c = 0) :
    (∀ a b c d : ZMod p, Reduced S a b c d → b = 0) ∨
      (∀ a b c d : ZMod p, Reduced S a b c d → c = 0) := by
  by_cases hb : ∀ a b c d : ZMod p, Reduced S a b c d → b = 0
  · exact Or.inl hb
  push Not at hb
  obtain ⟨a,b,c,d,hu,hb⟩ := hb
  have hc := (mul_eq_zero.mp (h _ _ _ _ hu)).resolve_left hb
  right
  intro e f g i hv
  by_contra hg
  have hf := (mul_eq_zero.mp (h _ _ _ _ hv)).resolve_right hg
  have hz := h _ _ _ _ (hu.add hv)
  rw [hc,hf,add_zero,zero_add] at hz
  exact mul_ne_zero hb hg hz

/-- Standard geometric and Galois-theoretic inputs for a rational finite
subgroup in coordinates on the M-torsion. The bases at odd primes are
chosen to diagonalize complex conjugation. At two we use the permutation
action on the three nonzero points. -/
structure GaloisFacts (S : AddSubgroup (V × V)) (M : ℕ) : Prop where
  transposition : 2 ∣ M →
    ((Finset.range 5).filter fun x => (x^3 + 1)%5 = x).card = 1 →
    Reduced S (0 : ZMod 2) 1 1 0
  conjugation : ∀ p : ℕ, p.Prime → p ∣ M → p ≠ 2 → Reduced S (1 : ZMod p) 0 0 (-1)
  mazur : ∀ p : ℕ, p.Prime → p ∣ M →
    ((∀ a b c d : ZMod p, Reduced S a b c d → b = 0) ∨
      (∀ a b c d : ZMod p, Reduced S a b c d → c = 0)) → Listed p
  frobenius : ∀ p : ℕ, p.Prime → p ∣ M → ∀ l, GoodProbe l → p ≠ l →
    ∃ a b c d : ZMod p, Reduced S a b c d ∧ a+d = frobeniusTrace l ∧ a*d-b*c = l

theorem GaloisFacts.crossing (g : GaloisFacts S M) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ M) : ∃ a b c d : ZMod p, Reduced S a b c d ∧ b*c ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  by_contra! h
  obtain ⟨l, hl, hne, hn⟩ := no_frobenius_root (g.mazur p hp hd (Reduced.common_axis h))
  obtain ⟨a, b, c, d, hf, ht, hdet⟩ := g.frobenius p hp hd l hl hne
  apply hn a
  rw [← ht, ← hdet, h a b c d hf]
  ring

theorem GaloisFacts.projector (g : GaloisFacts S M) {p : ℕ} (hp : p.Prime)
    (hd : p ∣ M) : Reduced S (1 : ZMod p) 0 0 0 := by
  by_cases h : p = 2
  · subst p
    have ht := g.transposition hd root_patterns.2
    obtain ⟨a,b,c,d,hc,htr,hdet⟩ :=
      g.frobenius 2 Nat.prime_two hd 3 (Or.inl rfl) (by decide)
    rw [trace_three] at htr
    have cases' : ∀ a b c d : ZMod 2, a+d = ((-3 : ℤ) : ZMod 2) →
        a*d-b*c = (3 : ℕ) → b = 1 ∧ c = 1 ∧
          (a = 0 ∧ d = 1 ∨ a = 1 ∧ d = 0) := by decide
    have ht' : (1 : ZMod 2) + 1 = 0 := by decide
    rcases cases' a b c d htr hdet with ⟨rfl,rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩
    · have he : Reduced S (0 : ZMod 2) 0 0 1 := by simpa [ht'] using hc.add ht
      simpa [ht'] using Reduced.one.add he
    · simpa [ht'] using hc.add ht
  let : Fact p.Prime := ⟨hp⟩
  have hn : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_two, ne_eq, ZMod.natCast_eq_zero_iff]
    intro h'
    have := Nat.le_of_dvd (by decide : 0 < 2) h'
    have := hp.two_le
    omega
  have hu : Reduced S (2 : ZMod p) 0 0 0 := by
    simpa [one_add_one_eq_two] using Reduced.one.add (g.conjugation p hp hd h)
  simpa [hn] using hu.scale (2 : ZMod p)⁻¹

theorem GaloisFacts.residue (g : GaloisFacts S M) : FullResidue S M := by
  apply Reduced.residual
  intro p hp hd
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,c,d,h,hbc⟩ := g.crossing hp hd
  exact Reduced.matrix_units (g.projector hp hd) ⟨a,b,c,d,h,left_ne_zero_of_mul hbc⟩
    ⟨a,b,c,d,h,right_ne_zero_of_mul hbc⟩

theorem GaloisFacts.common (g : GaloisFacts S M) (hm : 0 < M)
    (hz : ∀ x ∈ S, M • x = 0) :
    ∃ L : AddSubgroup V, ∀ x y : V, (x,y) ∈ S ↔ x ∈ L ∧ y ∈ L :=
  common_rows S M hm hz g.residue

end BeyondBox.TwistRank
