module

public import BeyondBox.WeightedDiagonal.Surface
public import BeyondBox.WeightedDiagonal.Lang

/-!
# The quotient and the extraction of a section from a tuple relation
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open MvPolynomial OAI.NumberTheory.Vojta
variable {k : ℕ} {α P : Type}

/-- A nonzero function of independent slots that vanishes on a power of
a set has a nonzero one-slot specialization vanishing on that set. -/
theorem slot_section {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → P) → Prop) (S : Set P)
    (hg : ∃ z, g z) (hs : ∀ z, (∀ i, z i ∈ S) → ¬g z) :
    ∃ (z : ι → P) (i : ι), (∃ p, g (Function.update z i p)) ∧
      ∀ p ∈ S, ¬g (Function.update z i p) := by
  by_contra h
  have haux : ∀ T : Finset ι, ∃ z, g z ∧ ∀ i ∈ T, z i ∈ S := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨z,hz⟩ := hg
      exact ⟨z,hz,by simp⟩
    | @insert i T hi ih =>
      obtain ⟨z,hz,hT⟩ := ih
      have he : ∃ p ∈ S, g (Function.update z i p) := by
        by_contra! hne
        exact h ⟨z,i,⟨z i, by simpa using hz⟩,hne⟩
      obtain ⟨p,hp,hg'⟩ := he
      refine ⟨Function.update z i p,hg',?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa using hp
      · have hji : j ≠ i := by rintro rfl; contradiction
        rw [Function.update_of_ne hji]
        exact hT j hj
  obtain ⟨z,hz,hT⟩ := haux univ
  exact hs z (fun i => hT i (mem_univ _)) hz

/-- Toric extension criterion and the surface coordinate ring. -/
structure Surface where
  F : Type
  [field : Field F]
  p : Polynomial (MvPolynomial (Fin 3) F)
  cubic : p.degree = 3
  factor : ℕ → MvPolynomial (Fin 3) F
  nonzero : ∀ m, factor m ≠ 0
  sections : ℕ → ℕ
  extension : ∀ m : ℕ, 4*m + 2*(3*m) + 2*m = 3*(4*m) →
    (∀ r : Ray, ∀ l : ℕ, l = 2 ∨ l = 3 ∨ l = 5 →
      (4*m) * (r.w l + 1) ≤ (4*m) * (r.a + r.b + r.c) +
        (4*m) * r.c + (if l = 5 then 3*m*r.b else 0)) →
    (∀ x, ∑ i, powers m x i = 2*m) →
    (∀ c : Fin (m+1) × Fin (m+1) → F,
      AdjoinRoot.of p (factor m * ∑ i, monomial (powers m i) (c i)) = 0 → ∀ i, c i = 0) →
    Fintype.card (Fin (m+1) × Fin (m+1)) ≤ sections (4*m)

theorem Surface.big (S : Surface) (m : ℕ) : (4*m)^2 ≤ 16 * S.sections (4*m) := by
  let : Field S.F := S.field
  refine (quadratic_growth m).trans (Nat.mul_le_mul_left _
    (S.extension m (free_degree m) (fun r _ hl => pluricanonical r hl m) (powers_degree m) ?_))
  exact sections_independent S.p (by rw [S.cubic]; norm_num) _ (S.nonzero m) m

/-- The fixed quotient used for every twist. -/
structure QuotientData (L : LangBase) (R : Point k → α) (N : Point k → ℕ) (P : Type) where
  S : Surface
  model : L.Variety
  stabilizer : Type
  left : stabilizer → Fin 9 → ℕ
  right : stabilizer → Fin 9 → ℕ
  faithful : ∀ h i, left h i ≠ 0 ∨ right h i ≠ 0
  reidTai : (∀ m, (4*m)^2 ≤ 16*S.sections (4*m)) →
    (∀ h, 9 ≤ ∑ i, (left h i + right h i)) → L.general model
  Galois : Type
  Root : Type
  act : Root → P → P
  conjugate : Galois → P → P
  lift : Point k → P
  twist : ∀ a : α, ∀ σ : Galois, ∃ ζ : Root,
    ∀ x, 0 < N x → R x = a → conjugate σ (lift x) = act ζ (lift x)
  Q : Type
  π : (Fin 9 → P) → Q
  galois : Galois → Q → Q
  equivariant : ∀ z σ, galois σ (π z) = π (conjugate σ ∘ z)
  invariant : ∀ z ζ, π (act ζ ∘ z) = π z
  rational : Q → Prop
  descent : ∀ y, (∀ σ, galois σ y = y) → rational y

variable {L : LangBase} {R : Point k → α} {N : Point k → ℕ}

theorem QuotientData.nondense (M : QuotientData L R N P) (v : TruncatedHeightInequality) :
    ¬L.dense M.model :=
  weak_lang v L M.model (M.reidTai M.S.big (fun h => age_nine _ _ (M.faithful h)))

theorem QuotientData.descends (M : QuotientData L R N P)
    (a : α) (z : Fin 9 → P)
    (hz : ∀ i, z i ∈ M.lift '' {x | 0 < N x ∧ R x = a}) :
    M.rational (M.π z) := by
  apply M.descent
  intro σ
  obtain ⟨ζ,hζ⟩ := M.twist a σ
  have hg : M.conjugate σ ∘ z = M.act ζ ∘ z := by
    funext i
    obtain ⟨x,hx,hxz⟩ := hz i
    simp only [Function.comp_apply, ← hxz]
    exact hζ x hx.1 hx.2
  rw [M.equivariant,hg,M.invariant]

end BeyondBox.WeightedDiagonal
