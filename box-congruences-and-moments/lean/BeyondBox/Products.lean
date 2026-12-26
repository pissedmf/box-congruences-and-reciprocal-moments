module

public import BeyondBox.Scalar
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Tactic.FinCases

/-!
# Multilinear products at and beyond the critical size

We pass from residue sets to the original box path test by canonical lifts.
The pigeonhole lower bound holds for any nonzero input sets. No polynomial
comparison is needed for that direction.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Pointwise

namespace BeyondBox

variable {p K : ℕ} [Fact p.Prime] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {B : ℝ}

def lifts (A : Finset (ZMod p)) : Finset ℤ := A.image fun x => (x.val : ℤ)

theorem cast_lift (x : ZMod p) : ((x.val : ℤ) : ZMod p) = x := by simp

theorem lifts_inj (A : Finset (ZMod p)) :
    Set.InjOn (fun x : ℤ => (x : ZMod p)) (lifts A) := by
  intro x hx y hy he
  obtain ⟨a, _, rfl⟩ := mem_image.mp hx
  obtain ⟨b, _, rfl⟩ := mem_image.mp hy
  simp only [cast_lift] at he
  rw [he]

@[simp] theorem card_lifts (A : Finset (ZMod p)) : (lifts A).card = A.card := by
  exact card_image_of_injective A fun x y h => ZMod.val_injective p (by exact_mod_cast h)

theorem product_fibre (A : ι → Finset (ZMod p))
    (h : MultiBound p (fun i => lifts (A i)) K B) (c : ZMod p) (hc : c ≠ 0) :
    ((fibre (box A) (fun x => ∏ i, x i) c).card : ℝ) ≤
      B * max 1 ((box A).card / (p : ℝ)) := by
  let f (x : ι → ZMod p) (i : ι) : ℤ := (x i).val
  have hf : Function.Injective f := by
    intro x y he
    funext i
    exact ZMod.val_injective p (Int.ofNat_inj.mp (congrFun he i))
  have hh : (box (fun i => lifts (A i))).card = (box A).card := by simp [card_box]
  rw [← card_image_of_injective _ hf, ← hh]
  apply h (fun _ => [Path.productEq (fun _ => Polynomial.X) c])
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact mem_box.mpr fun i => mem_image_of_mem _ (mem_box.mp (mem_filter.mp hx).1 i)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    apply Path.product_good _ (fun _ => Polynomial.X) c _ (fun _ => Nat.one_pos)
      (fun _ => Polynomial.monic_X) (fun _ => Polynomial.natDegree_X) (isUnit_iff_ne_zero.mpr hc)
    simpa only [f, Polynomial.eval_X, cast_lift] using (mem_filter.mp hx).2

theorem some_large_fibre (A : ι → Finset (ZMod p)) (hA : ∀ i, 0 ∉ A i) :
    ∃ c : ZMod p, c ≠ 0 ∧
      (box A).card ≤ (p - 1) * (fibre (box A) (fun x => ∏ i, x i) c).card := by
  let T : Finset (ZMod p) := univ.erase 0
  let f (x : ι → ZMod p) := ∏ i, x i
  have hne : T.Nonempty := ⟨1, mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩⟩
  have hm (x) (hx : x ∈ box A) : f x ∈ T := by
    exact mem_erase.mpr ⟨prod_ne_zero_iff.mpr fun i _ he =>
      hA i (he ▸ mem_box.mp hx i), mem_univ _⟩
  obtain ⟨c, hc, hc'⟩ := exists_max_image T (fun t => (fibre (box A) f t).card) hne
  refine ⟨c, (mem_erase.mp hc).1, ?_⟩
  calc
    _ = ∑ t ∈ T, (fibre (box A) f t).card := by
      simp only [fibre, sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr hm]
    _ ≤ ∑ _t ∈ T, (fibre (box A) f c).card := sum_le_sum hc'
    _ = _ := by simp [T, ZMod.card, f]

def pairs (A : Finset (ZMod p)) (c : ZMod p) :=
  (A ×ˢ A).filter (fun z => z.1 * z.2 = c)

theorem pairs_bound {A : Finset (ZMod p)}
    (h : MultiBound p (fun _ : Fin 2 => lifts A) K B) (c : ZMod p) (hc : c ≠ 0) :
    ((pairs A c).card : ℝ) ≤ B * max 1 ((A.card : ℝ)^2 / p) := by
  have hi : (pairs A c).card ≤
      (fibre (box (fun _ : Fin 2 => A)) (fun x => ∏ i, x i) c).card := by
    apply card_le_card_of_injOn (fun z => ![z.1, z.2])
    · intro z hz
      obtain ⟨hz, he⟩ := mem_filter.mp hz
      refine mem_filter.mpr ⟨mem_box.mpr ?_, by simpa [Fin.prod_univ_two] using he⟩
      intro i
      fin_cases i
      · exact (mem_product.mp hz).1
      · exact (mem_product.mp hz).2
    · intro z _ w _ he
      exact Prod.ext (congrFun he 0) (congrFun he 1)
  refine (Nat.cast_le.mpr hi).trans ?_
  simpa [card_box] using product_fibre (fun _ : Fin 2 => A) h c hc

theorem pairs_zero (A : Finset (ZMod p)) : (pairs A 0).card ≤ 2 * A.card := by
  have sub : pairs A 0 ⊆ ({0} ×ˢ A) ∪ (A ×ˢ {0}) := by
    intro z hz
    obtain ⟨hm, he⟩ := mem_filter.mp hz
    rcases mul_eq_zero.mp he with h | h
    · exact mem_union_left _ (mem_product.mpr ⟨mem_singleton.mpr h, (mem_product.mp hm).2⟩)
    · exact mem_union_right _ (mem_product.mpr ⟨(mem_product.mp hm).1, mem_singleton.mpr h⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by simp [two_mul]))

/-- Corollary 2.4 with the zero fibre separated explicitly. -/
theorem energy_of_fibres (A : Finset (ZMod p)) (hB : 0 ≤ B)
    (h : ∀ c, c ≠ 0 → ((pairs A c).card : ℝ) ≤ B) :
    (A.mulEnergy A : ℝ) ≤ (4 + B) * (A.card : ℝ)^2 := by
  let T : Finset (ZMod p) := univ.erase 0
  have ht : ∑ c ∈ T, (pairs A c).card ≤ A.card^2 := by
    unfold pairs
    rw [sum_card_fiberwise_eq_card_filter, sq, ← card_product]
    exact card_filter_le _ _
  have hz : ((pairs A 0).card : ℝ)^2 ≤ 4 * (A.card : ℝ)^2 := by
    have h0 : ((pairs A 0).card : ℝ) ≤ 2 * A.card := by exact_mod_cast pairs_zero A
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) h0 2).trans_eq (by ring)
  have he : A.mulEnergy A = ∑ c ∈ T, (pairs A c).card^2 + (pairs A 0).card^2 :=
    (mulEnergy_eq_sum_sq A A).trans (sum_erase_add _ (fun c => (pairs A c).card^2)
      (mem_univ 0)).symm
  rw [he, Nat.cast_add, Nat.cast_sum, Nat.cast_pow, add_comm, add_mul]
  refine add_le_add hz ?_
  calc
    _ ≤ ∑ c ∈ T, B * (pairs A c).card := by
      refine sum_le_sum fun c hc => ?_
      rw [Nat.cast_pow, sq]
      exact mul_le_mul_of_nonneg_right (h c (mem_erase.mp hc).1) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast ht) hB

theorem energy_bound {A : Finset (ZMod p)} (hB : 0 ≤ B)
    (h : MultiBound p (fun _ : Fin 2 => lifts A) K B) :
    (A.mulEnergy A : ℝ) ≤
      (4 + B * max 1 ((A.card : ℝ)^2 / p)) * (A.card : ℝ)^2 :=
  energy_of_fibres A (by positivity) (pairs_bound h)

theorem product_set {A : Finset (ZMod p)} (hB : 0 ≤ B)
    (h : MultiBound p (fun _ : Fin 2 => lifts A) K B) :
    min ((A.card : ℝ)^2) p ≤ ((A * A).card : ℝ) * (4 + B) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast NeZero.pos p
  rcases A.eq_empty_or_nonempty with rfl | ha
  · simp [hp.le]
  have ha' : 0 < (A.card : ℝ)^2 := by have := ha.card_pos; positivity
  have he : (A.card : ℝ)^2 * (A.card : ℝ)^2 ≤ (↑(A * A).card : ℝ) * A.mulEnergy A :=
    by exact_mod_cast le_card_mul_mul_mulEnergy A A
  have h1 := he.trans (mul_le_mul_of_nonneg_left (energy_bound hB h) (Nat.cast_nonneg _))
  rw [← mul_assoc] at h1
  have h2 := le_of_mul_le_mul_right h1 ha'
  rcases le_total ((A.card : ℝ)^2) p with hl | hl
  · rw [max_eq_left ((div_le_one hp).mpr hl), mul_one] at h2
    exact (min_le_left _ _).trans h2
  · have hm := (one_le_div hp).mpr hl
    rw [max_eq_right hm] at h2
    have hg : (A.card : ℝ)^2 ≤ (↑(A * A).card : ℝ) *
        ((4+B) * ((A.card : ℝ)^2 / p)) := by
      refine h2.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      rw [add_mul]
      exact add_le_add_left (le_mul_of_one_le_right (by norm_num) hm) _
    rw [← mul_assoc, ← mul_div_assoc, le_div_iff₀ hp, mul_comm] at hg
    exact (min_le_right _ _).trans (le_of_mul_le_mul_right hg ha')

end BeyondBox
