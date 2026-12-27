module

public import BeyondBox.TwistLogTest.Data

/-!
# Removing repeated twists by slicing at the exact square parts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLogTest

/-- On positive directions with first coordinate larger than the second,
these four inequalities exclude the harmonic cross-ratio group. -/
def avoids (z w : Vec) : Prop :=
  z.1*w.2 ≠ w.1*z.2 ∧ z.1*w.1 ≠ z.2*w.2 ∧
  (z.1+z.2)*w.2 ≠ (z.1-z.2)*w.1 ∧ (z.1-z.2)*w.2 ≠ (z.1+z.2)*w.1

theorem Direction.avoids_of_ne {z w : Vec} (hz : Direction z) (hw : Direction w)
    (h : z ≠ w) : avoids z w := by
  have h1 := hz.cone
  have h2 := hw.cone
  have h3 := hz.den
  have h4 := hw.den
  have h5 : z.2 < z.1 := by omega
  have h6 : w.2 < w.1 := by omega
  refine ⟨fun he => ?_, ?_, ?_, ?_⟩
  · have hdiv1 : z.1 ∣ w.1 := hz.cop.dvd_mul_right.mp (by rw [← he]; exact dvd_mul_right _ _)
    have hdiv2 : w.1 ∣ z.1 := hw.cop.dvd_mul_right.mp (by rw [he]; exact dvd_mul_right _ _)
    have he' := Nat.dvd_antisymm hdiv1 hdiv2
    rw [← he'] at he
    exact h (Prod.ext he' (mul_left_cancel₀ hz.positive.ne' he.symm))
  · exact ne_of_gt (Nat.mul_lt_mul_of_lt_of_lt h5 h6)
  · have h7 : z.1 + z.2 < 3*(z.1-z.2) := by omega
    apply ne_of_lt
    calc
      _ < 3*(z.1-z.2)*w.2 := Nat.mul_lt_mul_of_pos_right h7 h4
      _ = (z.1-z.2)*(3*w.2) := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left h2 (by omega)
  · exact ne_of_lt (Nat.mul_lt_mul_of_lt_of_lt (by omega) h6)

/-- Finite consequence of the determinant estimate used in the collision count.
The height bound is B⁴ and the constant is uniform in m,n. -/
def SalbergerSplit (C : ℕ) : Prop :=
  ∀ (B m n : ℕ), 0 < B → 0 < m → 0 < n → ∀ S : Finset (Vec × Vec),
    (∀ z ∈ S, 0 < z.1.2 ∧ z.1.2 < z.1.1 ∧ z.1.1 ≤ B^4 ∧ z.1.1.Coprime z.1.2 ∧
      0 < z.2.2 ∧ z.2.2 < z.2.1 ∧ z.2.1 ≤ B^4 ∧ z.2.1.Coprime z.2.2 ∧
      avoids z.1 z.2 ∧ n^2 * quartic z.1 = m^2 * quartic z.2) →
    S.card ≤ C * B^7

def collisions {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α) (f : α → β) : Finset (α × α) :=
  (s ×ˢ s).filter fun z => z.1 ≠ z.2 ∧ f z.1 = f z.2

lemma card_le_image_add_collisions {α β : Type*} [DecidableEq α] [DecidableEq β]
    (s : Finset α) (f : α → β) : s.card ≤ (s.image f).card + (collisions s f).card := by
  let T := (collisions s f).image Prod.fst
  have hinj : Set.InjOn f ↑(s \ T) := by
    intro x hx y hy he
    obtain ⟨hx',hxt⟩ := mem_sdiff.mp hx
    obtain ⟨hy',_⟩ := mem_sdiff.mp hy
    by_contra hn
    exact hxt (mem_image.mpr ⟨(x,y),mem_filter.mpr
      ⟨mem_product.mpr ⟨hx',hy'⟩,hn,he⟩,rfl⟩)
  have hsub : s ⊆ (s \ T) ∪ T := by
    intro x hx
    by_cases ht : x ∈ T
    · exact mem_union_right _ ht
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,ht⟩)
  have hi : (s \ T).card ≤ (s.image f).card := card_le_card_of_injOn f
    (fun x hx => mem_image.mpr ⟨x,(mem_sdiff.mp hx).1,rfl⟩) hinj
  exact (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add hi card_image_le))

lemma collision_slice {S : Finset Seed} {B C m n : ℕ} (hS : SalbergerSplit C)
    (hb : 0 < B) (hm : 0 < m) (hn : 0 < n) (hinj : Set.InjOn vector ↑S)
    (hdir : ∀ z ∈ S, Direction (vector z) ∧ (vector z).1 ≤ B^4 ∧
      quartic (vector z) = modulus z.1 ^ 2 * twist z) :
    ((collisions S twist).filter fun z =>
      modulus z.1.1 = m ∧ modulus z.2.1 = n).card ≤ C * B^7 := by
  let T := (collisions S twist).filter fun z => modulus z.1.1 = m ∧ modulus z.2.1 = n
  let g := fun z : Seed × Seed => (vector z.1,vector z.2)
  have ht {z} (h : z ∈ T) : z.1 ∈ S ∧ z.2 ∈ S := by
    exact mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1
  have hi : Set.InjOn g ↑T := by
    intro x hx y hy he
    exact Prod.ext (hinj (ht hx).1 (ht hy).1 (congrArg Prod.fst he))
      (hinj (ht hx).2 (ht hy).2 (congrArg Prod.snd he))
  apply (card_image_of_injOn hi).symm.le.trans
  refine hS _ _ _ hb hm hn _ ?_
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  obtain ⟨hcol,hx1,hx2⟩ := mem_filter.mp hx
  obtain ⟨_,hne,hd⟩ := mem_filter.mp hcol
  obtain ⟨ha,hb1,he1⟩ := hdir _ (ht hx).1
  obtain ⟨hb',hb2,he2⟩ := hdir _ (ht hx).2
  have h1 := ha.cone
  have h2 := hb'.cone
  have hne' : vector x.1 ≠ vector x.2 := fun h => hne (hinj (ht hx).1 (ht hx).2 h)
  simp only [g]
  refine ⟨ha.den,by omega,hb1,ha.cop,hb'.den,by omega,hb2,hb'.cop,
    ha.avoids_of_ne hb' hne',?_⟩
  rw [he1,he2,hx1,hx2,hd]
  ring

theorem collisions_bound {S : Finset Seed} {B C M : ℕ} (hS : SalbergerSplit C)
    (hb : 0 < B) (hinj : Set.InjOn vector ↑S)
    (hm : ∀ z ∈ S, 0 < modulus z.1 ∧ modulus z.1 ≤ M)
    (hdir : ∀ z ∈ S, Direction (vector z) ∧ (vector z).1 ≤ B^4 ∧
      quartic (vector z) = modulus z.1 ^ 2 * twist z) :
    (collisions S twist).card ≤ M^2 * (C * B^7) := by
  let f := fun (p : ℕ × ℕ) => (collisions S twist).filter
    fun z => modulus z.1.1 = p.1 ∧ modulus z.2.1 = p.2
  let I := (Icc 1 M) ×ˢ (Icc 1 M)
  have hs : collisions S twist ⊆ I.biUnion f := by
    intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hz).1
    exact mem_biUnion.mpr ⟨(modulus z.1.1,modulus z.2.1),mem_product.mpr
      ⟨mem_Icc.mpr (hm _ hx),mem_Icc.mpr (hm _ hy)⟩,mem_filter.mpr ⟨hz,rfl,rfl⟩⟩
  refine ((card_le_card hs).trans card_biUnion_le).trans ?_
  have he (p) (hp : p ∈ I) : (f p).card ≤ C * B^7 := by
    obtain ⟨h1,h2⟩ := mem_product.mp hp
    exact collision_slice hS hb (mem_Icc.mp h1).1 (mem_Icc.mp h2).1 hinj hdir
  exact (sum_le_sum he).trans_eq (by simp [I,card_product,sq])

end BeyondBox.TwistLogTest
