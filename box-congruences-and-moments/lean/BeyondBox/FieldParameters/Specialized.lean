module

public import BeyondBox.FieldParameters.Discrete
public import BeyondBox.FieldParameters.Presentation

/-!
# Rational specialization in the local models
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open MeasureTheory BranchFactors

namespace Canonical
variable {τ ι : Type*} [Fintype ι] {R : Reduced τ} {m B b k d : ℕ}
    {Y : Nat.Primes → Type*} [∀ p, MeasurableSpace (Y p)] {μ : ∀ p, Measure (Y p)}
    {C : ℝ} {Z : Cover R ι m B} {J : Coordinates τ}
    {A : ∀ p, Residue (μ p) p m b C}

def integerDigit (p : Nat.Primes) (e : ℕ) (a b : ℤ) : Digit p e :=
  (Modulus.digit _ (pow_pos p.property.pos _) a, Modulus.digit _ (pow_pos p.property.pos _) b)

/-- The local points given by the two signs of an integral representative.
Only primitive points occur in these specialization identities. -/
structure Specialization (Z : Cover R ι m B) (J : Coordinates τ)
    (A : ∀ p, Residue (μ p) p m b C) where
  atPrime : ∀ p, Vector τ → Y p
  residue : ∀ p w, w.2.2 = 1 → ∀ e, (A p).key e (atPrime p w) =
    integerDigit p e (coord J.u w) (coord J.v w)
  branch : ∀ p w, w.2.2 = 1 →
    (A p).h (atPrime p w) = (R.F w.1).factorization p.val
  weighted : ∀ p w, w.2.2 = 1 →
    (A p).v (atPrime p w) = (Z.branch.delta (Z.f w.1)).factorization p.val
  disc : ∀ p w, w.2.2 = 1 →
    (A p).d (atPrime p w) = (Z.disc w.1).factorization p.val

def register (R : Reduced τ) (J : Coordinates τ)
    (A : ∀ p, Residue (μ p) p m b C) (T : ℝ) (k d : ℕ) :=
  Discrete.table A (wholeBox R T) (coord J.u) (coord J.v) k d

theorem Specialization.precision (S : Specialization Z J A) (T : ℝ) (hb : 0 < b)
    (ha : Adequate b) (hk : 0 < k) (hd : 0 < d) :
    Precision Z J (register R J A T k d) T b k d where
  modulus := Modulus.sieve_q hb hk hd
  box := rfl
  digits := fun _ ↦ rfl
  prim := rfl
  exactAt := by
    intro w hw p hp
    let e := (Modulus.sieve b k d).q.factorization p.val.val
    have hc := ((signed_iff R T w).mp hw).2
    change (A p.val).exactAt (k.factorization p.val.val)
      (integerDigit p.val e (coord J.u w) (coord J.v w)) ↔ _
    rw [← S.residue p.val w hc, (A p.val).exact_iff (Modulus.selected hb ha hk hd p.val hp),
      Residue.k, S.branch p.val w hc]
  deep := by
    intro w hw p hp
    let e := (Modulus.sieve b k d).q.factorization p.val.val
    have hc := ((signed_iff R T w).mp hw).2
    change (A p.val).deep (integerDigit p.val e (coord J.u w) (coord J.v w)) ↔ _
    rw [← S.residue p.val w hc, (A p.val).deep_iff (Modulus.auxiliary hb hk hd p.val hp),
      S.branch p.val w hc]
  charge := by
    intro w hw p hp he
    let e := (Modulus.sieve b k d).q.factorization p.val.val
    have hc := ((signed_iff R T w).mp hw).2
    change (A p.val).exactAt (k.factorization p.val.val)
      (integerDigit p.val e (coord J.u w) (coord J.v w)) at he
    change (A p.val).charge (k.factorization p.val.val)
      (integerDigit p.val e (coord J.u w) (coord J.v w)) = _
    rw [← S.residue p.val w hc] at he ⊢
    rw [(A p.val).charge_eq (Modulus.selected hb ha hk hd p.val hp) _ he, Residue.ratio,
      S.weighted p.val w hc, S.disc p.val w hc]

end Canonical

end BeyondBox.FieldParameters
