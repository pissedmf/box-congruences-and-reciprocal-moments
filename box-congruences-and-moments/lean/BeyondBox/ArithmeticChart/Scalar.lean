module

public import BeyondBox.ArithmeticChart.Comparison
public import BeyondBox.Products

/-!
# The full multilinear comparison from measured blocks
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse BeyondBox.Height BeyondBox.BaseCase
open scoped Classical

namespace BeyondBox.ArithmeticChart

open BoxMoments.Geometry
open scoped Pointwise

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {D : ι → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {pairs : Datum → Prop} {C : ι → ℝ} {K ε : ℝ} {p : ℕ} [Fact p.Prime]

def residueSet (p : ℕ) (A : Finset ℤ) := A.image fun x : ℤ => (x : ZMod p)

def smallDoubling {R : Type*} [Add R] [DecidableEq R] (A : Finset R) (K : ℝ) :=
  ((A + A).card : ℝ) ≤ K * A.card

omit [Fintype ι] [DecidableEq ι] in
theorem doubling_row (S : ι → Finset ℤ) (i : ι)
    (h : smallDoubling (residueSet p (S i)) K) : Doubling (singleSets p S i) K := by
  let A := residueSet p (S i)
  let u (x : ZMod p) (_ : Unit) := x
  have hi : Function.Injective u := fun _ _ he => congrFun he ()
  have he : singleSets p S i = A.image u := by
    simp only [A,residueSet,singleSets,image_image,Function.comp_def,u]
  have hs : A.image u + A.image u ⊆ (A + A).image u := by
    intro z hz
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_add.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hw
    exact mem_image.mpr ⟨x+y,add_mem_add hx hy,rfl⟩
  rw [he]
  apply to_doubling
  rw [card_image_of_injective _ hi]
  exact (Nat.cast_le.mpr ((card_le_card hs).trans card_image_le)).trans h

theorem residue_lifts (A : Finset (ZMod p)) : residueSet p (lifts A) = A := by
  simp [residueSet,lifts,image_image,Function.comp_def]

theorem rect_window (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Path.Window (Grid.rect (fun _ : ι => 1)) :=
  Path.rect_window (fun _ => Nat.zero_lt_one)

theorem rect_degree (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Degree (Grid.rect (fun _ : ι => 1)) (Fintype.card ι + 1) := by
  refine ⟨Nat.succ_pos _,?_,(rect_window ι).axes⟩
  intro e he
  refine (sum_le_card_nsmul univ e 1 (fun i _ => Grid.mem_rect.mp he i)).trans ?_
  rw [card_univ,smul_eq_mul,mul_one]
  exact Nat.le_succ _

/-- Every row may have its own digit rank. The constants precede all
choices of admissible sets and of the prime. -/
theorem multilinear (hV : Truncated pairs)
    (hm : (single (rect_window ι)).Realizations pairs D (Fintype.card ι + 1))
    (hc : ∀ i, 0 ≤ C i) (h : ProgressionCover D (Singles ι) C K) (he : 0 < ε) :
    ∃ (k : ℕ) (B : ℝ), 1 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime] (S : ι → Finset ℤ),
      (∀ i, (S i).Nonempty) → (∀ i, Set.InjOn (fun x : ℤ => (x : ZMod p)) (S i)) →
      (∀ i, smallDoubling (residueSet p (S i)) K) →
      MultiBound p S k (B * ((box S).card : ℝ)^ε) := by
  obtain ⟨k,B,hB⟩ := scalar (rect_window ι) (rect_degree ι) hV hm he hc
  refine ⟨k,max 1 B,le_max_left _ _,?_⟩
  intro p hp S hn hi hs
  have hn' : ∀ i, (singleSets p S i).Nonempty := fun i => (hn i).image _
  obtain ⟨g⟩ := h p _ hn' (fun i => doubling_row S i (hs i))
  have ht := Sparse.multilinear (hB p S g hn hi) hn hi
  intro F E hE hu
  exact (ht F E hE hu).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    (zero_le_one.trans (le_max_left _ _)))

end BeyondBox.ArithmeticChart
