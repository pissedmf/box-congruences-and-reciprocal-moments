module

public import BeyondBox.StructuredEnergy.Section

/-!
# The trivariate estimate at a fixed scale, with both hypotheses visible
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

open scoped Polynomial.Bivariate

variable {K : Type*} [Field K] [DecidableEq K] {A B S : Finset K}
  {f : K → K → K → K} {n d : ℕ} {R M : ℝ}

theorem repeats (h : DirectionBound f d) (L : K → Finset (Option K × K))
    (hc : ∀ z, ∀ ℓ ∈ L z, Contains (fun x y => f x y z) ℓ) :
    FewRepeats S L (d*(d-1)) := by
  intro a
  let T := (S.sigma L).filter fun w => w.2.1 = a
  let g := fun w : Sigma (fun _ : K => Option K × K) => (w.1,w.2.2)
  have hi : Set.InjOn g (↑T : Set _) := by
    rintro ⟨z,s,b⟩ hz ⟨z',s',b'⟩ hz' he
    simp only [T,mem_coe,mem_filter,g,Prod.mk.injEq] at hz hz' he
    obtain ⟨rfl,rfl⟩ := he
    rw [show s = s' from hz.2.trans hz'.2.symm]
  rw [← card_image_of_injOn hi]
  apply h a
  intro w hw
  obtain ⟨⟨z,s,b⟩,hz,rfl⟩ := mem_image.mp hw
  obtain ⟨hz,he⟩ := mem_filter.mp hz
  change s = a at he
  subst s
  exact hc z (a,b) (mem_sigma.mp hz).2

theorem regular_surface (ha : A.card ≤ n) (hb : B.card ≤ n) (hs : S.card ≤ n)
    (hR : 0 ≤ R) (pc : PlaneBudget A B d R)
    (h₁ : ((diff A).mulEnergy (diff A) : ℝ) ≤ M)
    (h₂ : ((diff B).mulEnergy (diff B) : ℝ) ≤ M)
    (hc : ∀ z, Split (fun x y => f x y z) d) (hd : DirectionBound f d) :
    ((triples A B S f).card : ℝ) ≤
      n * (d * R + d) + Real.sqrt (n * (d:ℝ) * ((d*(d-1):ℕ) * (2 * (n:ℝ)^2 + M))) := by
  let L := fun z => (section_cost ha hb hR pc (hc z)).choose
  have hl : ∀ z, (L z).card ≤ d ∧ (∀ ℓ ∈ L z, Contains (fun x y => f x y z) ℓ) ∧
      ((zeros A B (fun x y => f x y z)).card : ℝ) ≤ d * R + (L z).card +
        ∑ ℓ ∈ L z, weight A B n ℓ.1 := fun z => (section_cost ha hb hR pc (hc z)).choose_spec
  have hr := repeats (S := S) hd L (fun z => (hl z).2.1)
  have hw := sum_lines hs (fun z _ => (hl z).1) hr h₁ h₂
  rw [triple_last,Nat.cast_sum]
  have he := sum_le_sum (s := S) fun z _ =>
    (hl z).2.2.trans (add_le_add (add_le_add le_rfl (Nat.cast_le.mpr (hl z).1)) le_rfl)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at he
  exact he.trans (add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs)
    (by positivity)) hw)

theorem invariant_surface {a : K} (ha : A.card ≤ n) (hb : B.card ≤ n) (hs : S.card ≤ n)
    (hR : 0 ≤ R) (pc : PlaneBudget B S d R)
    (hc : ∀ x, Split (f x) d) (hi : Invariant f a) (hn : NoPlane f) :
    ((triples A B S f).card : ℝ) ≤ n * (d * R + d) := by
  rw [triple_first,Nat.cast_sum]
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ha) (by positivity))
  have he : ∀ x ∈ A, ((zeros B S (f x)).card : ℝ) ≤ d * R + d := by
    intro x _
    obtain ⟨L,_,hl,h⟩ := section_cost hb hs hR pc (hc x)
    have hL : L = ∅ := eq_empty_iff_forall_notMem.mpr fun ℓ hℓ =>
      transverse hn hi x ℓ (hl _ hℓ)
    simp [hL] at h
    exact h.trans (le_add_of_nonneg_right (by positivity))
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum he

/-- With two structured inputs a cylinder is excluded. With three structured
inputs, the two additional plane estimates for transverse slices suffice. -/
theorem surface_bound (ha : A.card ≤ n) (hb : B.card ≤ n) (hs : S.card ≤ n)
    (hR : 0 ≤ R) (pc : PlaneBudget A B d R)
    (h₁ : ((diff A).mulEnergy (diff A) : ℝ) ≤ M)
    (h₂ : ((diff B).mulEnergy (diff B) : ℝ) ≤ M)
    (hc : SurfaceData f d)
    (hex : ¬ Cylinder f ∨ (PlaneBudget A S d R ∧ PlaneBudget B S d R)) :
    ((triples A B S f).card : ℝ) ≤
      n * (d * R + d) + Real.sqrt (n * (d:ℝ) * ((d*(d-1):ℕ) * (2 * (n:ℝ)^2 + M))) := by
  rcases hex with h|⟨hAS,hBS⟩
  · exact regular_surface ha hb hs hR pc h₁ h₂ hc.cutZ (outside_cylinder hc h)
  rcases directions hc.bezout with h|⟨a,hi⟩|hi
  · exact regular_surface ha hb hs hR pc h₁ h₂ hc.cutZ h
  · exact (invariant_surface ha hb hs hR hBS hc.cutX hi hc.noPlane).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  · rw [triple_flip]
    exact (invariant_surface hb ha hs hR hAS hc.cutY hi hc.noPlane.flip).trans
      (le_add_of_nonneg_right (Real.sqrt_nonneg _))

end BeyondBox.StructuredEnergy
