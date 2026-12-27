module

public import BeyondBox.StructuredEnergy.Directions

/-!
# Counting a surface by its plane sections
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

open scoped Polynomial.Bivariate

open BeyondBox.ExpansionReduction

variable {K : Type*} [Field K] [DecidableEq K] {A B S : Finset K}
  {f : K → K → K → K} {g : K → K → K} {n d : ℕ} {R : ℝ}

def PlaneBudget (A B : Finset K) (d : ℕ) (R : ℝ) : Prop :=
  ∀ F : K[X][Y], Irreducible F → Nonlinear F → BoxDeg F d →
    ((planeSites A B F).card : ℝ) ≤ R

def zeros (A B : Finset K) (g : K → K → K) :=
  (A ×ˢ B).filter fun w => g w.1 w.2 = 0

def triples (A B S : Finset K) (f : K → K → K → K) :=
  (A ×ˢ B ×ˢ S).filter fun w => f w.1 w.2.1 w.2.2 = 0

theorem triple_first (A B S : Finset K) (f : K → K → K → K) :
    (triples A B S f).card = ∑ x ∈ A, (zeros B S (f x)).card := by
  simp only [triples,zeros,card_filter,sum_product]

theorem triple_last (A B S : Finset K) (f : K → K → K → K) :
    (triples A B S f).card = ∑ z ∈ S, (zeros A B (fun x y => f x y z)).card := by
  rw [← triple_first S A B (fun z x y => f x y z)]
  let e : (K × K × K) ≃ K × K × K :=
    ⟨fun w => (w.2.2,w.1,w.2.1), fun w => (w.2.1,w.2.2,w.1), fun _ => rfl, fun _ => rfl⟩
  apply card_equiv e
  intro w
  simp [e,triples]
  tauto

theorem triple_flip (A B S : Finset K) (f : K → K → K → K) :
    (triples A B S f).card = (triples B A S (flipXY f)).card := by
  let e : (K × K × K) ≃ K × K × K :=
    ⟨fun w => (w.2.1,w.1,w.2.2), fun w => (w.2.1,w.1,w.2.2), fun _ => rfl, fun _ => rfl⟩
  apply card_equiv e
  intro w
  constructor
  · intro hw
    obtain ⟨hw,he⟩ := mem_filter.mp hw
    obtain ⟨ha,hb⟩ := mem_product.mp hw
    obtain ⟨hb,hs⟩ := mem_product.mp hb
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hb,mem_product.mpr ⟨ha,hs⟩⟩,he⟩
  · intro hw
    obtain ⟨hw,he⟩ := mem_filter.mp hw
    obtain ⟨hb,ha⟩ := mem_product.mp hw
    obtain ⟨ha,hs⟩ := mem_product.mp ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hs⟩⟩,he⟩

theorem section_cost (ha : A.card ≤ n) (hb : B.card ≤ n) (hR : 0 ≤ R)
    (pc : PlaneBudget A B d R) (hs : Split g d) :
    ∃ L : Finset (Option K × K), L.card ≤ d ∧ (∀ ℓ ∈ L, Contains g ℓ) ∧
      ((zeros A B g).card : ℝ) ≤ d * R + L.card + ∑ ℓ ∈ L, weight A B n ℓ.1 := by
  obtain ⟨G,L,hG,hL,hg,hl,hc⟩ := hs
  refine ⟨L,hL,hl,?_⟩
  let P := fun ℓ => (A ×ˢ B).filter (hits ℓ)
  have hsub : zeros A B g ⊆ G.biUnion (planeSites A B) ∪ L.biUnion P := by
    intro w hw
    obtain ⟨hw,he⟩ := mem_filter.mp hw
    rcases hc _ _ he with ⟨F,hF,hf⟩|⟨ℓ,hℓ,hℓ'⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨F,hF,mem_filter.mpr ⟨hw,hf⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨ℓ,hℓ,mem_filter.mpr ⟨hw,hℓ'⟩⟩)
  have h := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_biUnion_le card_biUnion_le))
  have h' := (Nat.cast_le (α := ℝ)).mpr h
  push_cast at h'
  apply h'.trans
  rw [add_assoc]
  apply add_le_add
  · have hu := sum_le_sum (s := G) fun F hF =>
      pc F (hg _ hF).1 (hg _ hF).2.1 (hg _ hF).2.2
    rw [sum_const, nsmul_eq_mul] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hG) hR)
  · have hu := sum_le_sum (s := L) fun ℓ _ => weight_card ha hb ℓ
    simpa only [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] using hu

end BeyondBox.StructuredEnergy
