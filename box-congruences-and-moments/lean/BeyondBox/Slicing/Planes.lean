module

public import BeyondBox.Slicing.Sections

/-!
# The cost of a finite projection and of the bad planes

A single nonzero univariate polynomial on each vertical line gives
the required bound even on reducible sections.
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.Slicing

variable {α F : Type*} [Field F] [DecidableEq F]
  {n d : ℕ} {B D : ℝ} {S : Finset F}
  {E : Finset α} {s : α → Fin n → S} {y : α → Fin 2 → F}

def plane (E : Finset α) (s : α → Fin n → S) (y : α → Fin 2 → F)
    (t : Fin n → S) := (E.filter fun x => s x = t).image y

def Multiplicity (E : Finset α) (s : α → Fin n → S) (y : α → Fin 2 → F) (D : ℝ) :=
  ∀ t z, (((E.filter fun x => s x = t).filter fun x => y x = z).card : ℝ) ≤ D

theorem bad (t : Fin n → S) (hv : ∀ x ∈ E, y x 1 ∈ S)
    (R : F → Polynomial F) (hr : ∀ v ∈ S, R v ≠ 0 ∧ (R v).natDegree ≤ d)
    (he : ∀ x ∈ E, s x = t → (R (y x 1)).eval (y x 0) = 0) :
    ((plane E s y t).card : ℝ) ≤ S.card * (d : ℝ) := by
  refine count_by_targets _ (fun z => z 1) S ?_ (Nat.cast_nonneg d) ?_
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact hv _ (mem_filter.mp hx).1
  intro v hv
  apply Nat.cast_le.mpr
  refine le_trans ?_ (((R v).roots.toFinset_card_le.trans (R v).card_roots').trans (hr v hv).2)
  refine card_le_card_of_injOn (fun z => z 0) ?_ ?_
  · intro z hz
    obtain ⟨hz,hz'⟩ := mem_filter.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [← hz']
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (hr _ (hz' ▸ hv)).1).mpr
      (he x (mem_filter.mp hx).1 (mem_filter.mp hx).2))
  · intro z hz w hw h
    funext i
    fin_cases i
    · exact h
    exact (mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm

theorem from_planes (Q : MvPolynomial (Fin n) F) (hq : Q ≠ 0)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hm : Multiplicity E s y D)
    (hv : ∀ x ∈ E, y x 1 ∈ S) (R : (Fin n → S) → F → Polynomial F)
    (hr : ∀ t v, v ∈ S → R t v ≠ 0 ∧ (R t v).natDegree ≤ d)
    (he : ∀ x ∈ E, (R (s x) (y x 1)).eval (y x 0) = 0)
    (hg : ∀ t, eval (Subtype.val ∘ t) Q ≠ 0 → ((plane E s y t).card : ℝ) ≤ B) :
    (E.card : ℝ) ≤ (S.card : ℝ)^n * (B + Q.totalDegree * (d : ℝ)) * D := by
  have hh (t) : ((E.filter fun x => s x = t).card : ℝ) ≤ (plane E s y t).card * D :=
    count_by_images _ _ fun z _ => hm t z
  have hx := sections (Subtype.val : S → F) Subtype.val_injective Q hq E s
    (mul_nonneg hB hD) (D := (d : ℝ) * D) (by positivity)
    (fun t ht => (hh t).trans (mul_le_mul_of_nonneg_right (hg t ht) hD)) (fun t => by
      rw [Fintype.card_coe,← mul_assoc]
      exact (hh t).trans (mul_le_mul_of_nonneg_right
        (bad t hv (R t) (hr t) (fun x hx ht => ht ▸ he x hx)) hD))
  rw [Fintype.card_coe] at hx
  exact hx.trans_eq (by ring)

end BeyondBox.Slicing
