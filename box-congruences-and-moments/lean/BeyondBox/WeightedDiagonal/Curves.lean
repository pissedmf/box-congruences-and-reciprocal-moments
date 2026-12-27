module

public import BeyondBox.WeightedDiagonal.Sections

/-!
# Bounded-degree sections and uniformity on the remaining curves
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.WeightedDiagonal

open MvPolynomial OAI.NumberTheory.Vojta
variable {k : ℕ} {α P : Type} {L : LangBase}
  {R : Point k → α} {N : Point k → ℕ} {M : QuotientData L R N P}

/-- Proper closed sets on an affine chart may be enlarged to a single
hypersurface. The variables are indexed in the same order as the tuple
grid with one copy. -/
def Proper (W : Set (Point k)) : Prop :=
  ∃ f : MvPolynomial (Fin (1*(3*k))) ℤ, f ≠ 0 ∧ ∀ x ∈ W,
    eval (flatten (fun _ : Fin 1 => x)) f = 0

/-- Geometric data for bounded-degree sections in one Veronese
embedding. A component not defined over the base field can use an
empty set of smooth rational points, with intersections put in E. -/
structure Curves (M : QuotientData L R N P) (g : (Fin 9 → P) → Prop) where
  C : Type
  genus : C → ℕ
  onCurve : C → Set (Point k)
  bound : ℕ
  genus_le : ∀ u, genus u ≤ bound
  cover : ∀ a : α, ∀ (z : Fin 9 → P) (i : Fin 9),
    (∃ p, g (Function.update z i p)) →
    ∃ U : Finset C, U.card ≤ bound ∧ ∀ x, 0 < N x → R x = a →
      ¬g (Function.update z i (M.lift x)) → ∃ u ∈ U, x ∈ onCurve u
  sweeps : ℕ → Prop
  hilbert : ¬Proper {x | ∃ u, genus u ≤ 1 ∧ x ∈ onCurve u} →
    ∃ j, j ≤ 1 ∧ sweeps j
  restriction : ∀ j, sweeps j → 2 < 2*j
  smooth : C → Type
  normalization : ∀ u, ∃ E : Finset (Point k), E.card ≤ bound ∧
    ∃ f : {x | x ∈ onCurve u ∧ x ∉ E} → smooth u, Function.Injective f
  chm : L.Weak → ∀ n : ℕ, 2 ≤ n → ∃ b : ℕ, ∀ u, genus u = n →
    ∀ T : Finset (smooth u), T.card ≤ b

variable {g : (Fin 9 → P) → Prop}

namespace Curves

variable (D : Curves M g)

def low : Set (Point k) := {x | ∃ u, D.genus u ≤ 1 ∧ x ∈ D.onCurve u}

theorem low_proper : Proper D.low := by
  by_contra h
  obtain ⟨j,hj,hs⟩ := D.hilbert h
  have := D.restriction j hs
  omega

theorem smooth_bound (hL : L.Weak) :
    ∃ b : ℕ, ∀ u, 2 ≤ D.genus u → ∀ T : Finset (D.smooth u), T.card ≤ b := by
  have h : ∀ n : ℕ, ∃ b : ℕ, 2 ≤ n → ∀ u, D.genus u = n →
      ∀ T : Finset (D.smooth u), T.card ≤ b := by
    intro n
    by_cases hn : 2 ≤ n
    · obtain ⟨b,hb⟩ := D.chm hL n hn
      exact ⟨b,fun _ => hb⟩
    · exact ⟨0,fun h' => (hn h').elim⟩
  choose b hb using h
  refine ⟨(range (D.bound+1)).sup b,fun u hu T => ?_⟩
  exact (hb _ hu u rfl T).trans (le_sup (f := b)
    (mem_range.mpr (Nat.lt_succ_of_le (D.genus_le u))))

theorem section_bound (hL : L.Weak) :
    ∃ b : ℕ, ∀ E : Finset (Point k), (∀ x ∈ E, x ∉ D.low) →
      ∀ u, (E.filter fun x => x ∈ D.onCurve u).card ≤ b := by
  obtain ⟨b,hb⟩ := D.smooth_bound hL
  refine ⟨b+D.bound,fun E hE u => ?_⟩
  let T := E.filter fun x => x ∈ D.onCurve u
  by_cases hu : 2 ≤ D.genus u
  · obtain ⟨F,hF,f,hf⟩ := D.normalization u
    let U := T \ F
    let φ (x : U) : D.smooth u :=
      f ⟨x.val,(mem_filter.mp (mem_sdiff.mp x.property).1).2, (mem_sdiff.mp x.property).2⟩
    have hφ : Function.Injective φ := by
      intro x y h
      exact Subtype.ext (congrArg (fun t : {x | x ∈ D.onCurve u ∧ x ∉ F} => t.val) (hf h))
    have ht := hb u hu (univ.image φ)
    rw [card_image_of_injective _ hφ, card_univ, Fintype.card_coe] at ht
    have hl : T.card ≤ U.card + F.card := by
      refine (card_le_card ?_).trans (card_union_le U F)
      intro x hx
      by_cases h : x ∈ F
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
    exact hl.trans (Nat.add_le_add ht hF)
  · have ht : T = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hE x (mem_filter.mp hx).1 ⟨u,by omega,(mem_filter.mp hx).2⟩
    change T.card ≤ _
    rw [ht,card_empty]
    exact Nat.zero_le _

end Curves

/-- From Lang's exceptional locus pull a nonzero equation back to the
ninefold product. Its slices have fixed degree. -/
structure TwistData (R : Point k → α) (N : Point k → ℕ) where
  fields : LangBase
  surface : Type
  quotient : QuotientData fields R N surface
  equation : ¬fields.dense quotient.model →
    ∃ g : (Fin 9 → surface) → Prop, (∃ z, g z) ∧
      (∀ z, quotient.rational (quotient.π z) → ¬g z) ∧ Nonempty (Curves quotient g)

/-- D04, uniform multiplicity outside one hypersurface. The assertion
for every finite set also bounds the full cardinality of each fibre. -/
theorem uniform_twists (v : TruncatedHeightInequality) (T : TwistData R N) :
    ∃ W : Set (Point k), Proper W ∧ ∃ b : ℕ, ∀ a : α, ∀ E : Finset (Point k),
      (∀ x ∈ E, 0 < N x ∧ R x = a ∧ x ∉ W) → E.card ≤ b := by
  obtain ⟨g,hg,hvan,⟨D⟩⟩ := T.equation (T.quotient.nondense v)
  obtain ⟨b,hb⟩ := D.section_bound (weak_lang v T.fields)
  refine ⟨D.low,D.low_proper,D.bound*b,fun a E hE => ?_⟩
  let S := T.quotient.lift '' {x | 0 < N x ∧ R x = a}
  obtain ⟨z,i,hz,hn⟩ := slot_section g S hg
    (fun y hy => hvan y (T.quotient.descends a y hy))
  obtain ⟨U,hU,hu⟩ := D.cover a z i hz
  let A := fun u => E.filter fun x => x ∈ D.onCurve u
  have hsub : E ⊆ U.biUnion A := by
    intro x hx
    obtain ⟨hp,hr,_⟩ := hE x hx
    obtain ⟨u,hi,ho⟩ := hu x hp hr (hn _ ⟨x,⟨hp,hr⟩,rfl⟩)
    exact mem_biUnion.mpr ⟨u,hi,mem_filter.mpr ⟨hx,ho⟩⟩
  calc
    _ ≤ ∑ u ∈ U, (A u).card := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _ ∈ U, b := sum_le_sum fun u _ => hb E (fun x hx => (hE x hx).2.2) u
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hU

end BeyondBox.WeightedDiagonal
