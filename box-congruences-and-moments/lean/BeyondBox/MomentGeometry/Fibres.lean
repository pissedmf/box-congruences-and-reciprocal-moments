module

public import BeyondBox.MomentGeometry.Completions
public import BeyondBox.MomentGeometry.Regular

/-!
# Subtracting the fixed coordinates on each fibre
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MomentGeometry

variable {t p a : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
  {A : Finset (ZMod p)} {k : Fin t → ℕ} {B : ℝ}

def powers (k : Fin t → ℕ) (x : ι → A) : Fin t → ZMod p :=
  fun j => ∑ i, (x i : ZMod p) ^ k j

def Budget (ι : Type) [Fintype ι] (k : Fin t → ℕ) (A : Finset (ZMod p)) (a : ℕ) (B : ℝ) :=
  ∀ (ν : Fin t → ZMod p) (E : Finset (ι → A)),
    (∀ y ∈ E, powers k y = ν) →
    (∀ y ∈ E, ¬ Motion k a univ (liftPoint ∘ y)) →
    (E.card : ℝ) ≤ B

theorem total_split (x : ι → A) (I : Finset ι) :
    powers k x = powers k (fun i : I => x i) + powers k (fun j : ↥(Iᶜ) => x j) := by
  funext j
  simp only [powers,Pi.add_apply]
  rw [← sum_add_sum_compl I (fun i => (x i : ZMod p) ^ k j)]
  exact congrArg₂ (· + ·) (sum_subtype I (fun _ => Iff.rfl) _)
    (sum_subtype Iᶜ (fun _ => Iff.rfl) _)

theorem restricted_fibre (I : Finset ι) (hc : Budget I k A a B)
    (z : ↥(Iᶜ) → A) (ν : Fin t → ZMod p) (E : Finset (ι → A))
    (hz : ∀ x ∈ E, (fun i : ↥(Iᶜ) => x i) = z)
    (hv : ∀ x ∈ E, powers k x = ν)
    (hm : ∀ x ∈ E, ¬ Motion k a I (liftPoint ∘ x)) :
    (E.card : ℝ) ≤ B := by
  let r (x : ι → A) := fun i : I => x i
  have hr : Set.InjOn r ↑E := by
    intro x hx y hy h
    exact joint_injective (I := I) (fun i hi => congrFun h ⟨i,hi⟩)
      (fun j hj => congrFun ((hz x hx).trans (hz y hy).symm) ⟨j,hj⟩)
  rw [← card_image_iff.mpr hr]
  refine hc (ν - powers k z) (E.image r) ?_ ?_
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    apply eq_sub_iff_add_eq.mpr
    rw [← hz x hx]
    exact (total_split x I).symm.trans (hv _ hx)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact fun h => hm x hx (Motion.lift h)

/-- Use the decision procedure on the filter itself. -/
theorem passed {α : Type} {s : Finset α} {x : α} {p : α → Prop} {D : DecidablePred p}
    (h : x ∈ @Finset.filter α p D s) : x ∈ s ∧ p x := by
  let := D
  exact mem_filter.mp h

theorem from_test {b : ℕ} {P : MvPolynomial ι (Closure p)}
    (h : ∀ S, Valid k a b S (test P S)) (hc : ∀ I : Finset ι, Budget I k A a B) :
    ∃ pick, Counts pick (powers (ι := ι) (A := A) k) B (capacity b (Fintype.card ι)) := by
  choose pick hp using fun x : ι → A => pick_maximal h (liftPoint ∘ x)
  have he (x) (I : Finset ι) (hx : pick x = I) : MaximalAt P (liftPoint ∘ x) I :=
    hx ▸ hp x
  refine ⟨pick,?_,?_⟩
  · intro I y
    refine Nat.cast_le.mpr (completion_bound (I := I) h (liftPoint_injective A) _
      (fun x hx => he x I (passed hx).2.1) ?_)
    intro x hx w hw i hi
    exact congrFun ((passed hx).2.2.trans (passed hw).2.2.symm) ⟨i,hi⟩
  · intro I z ν
    exact restricted_fibre I (hc I) z ν _ (fun _ hx => (passed hx).2.2.1)
      (fun _ hx => (passed hx).2.2.2)
      (fun x hx => (h I).excludes _ (he x I (passed hx).2.1).1)

end BeyondBox.MomentGeometry
