module

public import BeyondBox.Mixed.Family

/-!
# Nonzero norm levels on vector sets and measured digit boxes

The two statements use the same one-block comparison. Digit sites
are counted with their full multiplicities.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse BeyondBox.Curves
open scoped Classical

namespace BeyondBox.Mixed

variable {p d k : ℕ} [Fact p.Prime] {t : ZMod p} {f : Polynomial (ZMod p)}
  {D : Type*} [Fintype D] [DecidableEq D] {ε A C : ℝ}

def geometric (f : Polynomial (ZMod p)) (z : Fin d → ZMod p) :=
  ∏ x : f.rootSet (Closure p), ∑ j, algebraMap (ZMod p) (Closure p) (z j) * x.val ^ j.val

theorem geometric_eq (e : Fin d ≃ f.rootSet (Closure p)) (z : Fin d → ZMod p) :
    geometric f z = norm e z := (Equiv.prod_comp e _).symm

def unitMap {α : Type*} (x : α) (_ : Unit) := x

theorem unit_inj {α : Type*} : Function.Injective (unitMap (α := α)) :=
  fun _ _ h => congrFun h ()

theorem set (hc : Estimate D d k ε A) (hA : 0 ≤ A) (he : 0 ≤ ε) (hC : 0 ≤ C)
    (hs : Squarefree f) (hd : f.natDegree = d) (ht : t ≠ 0)
    (S : Finset (Fin d → ZMod p)) (hne : S.Nonempty)
    (h : Enclosure (One D) (K := One (Fin d)) (fun _ => S) (fun _ => C))
    (E : Finset (Fin d → ZMod p)) (hE : E ⊆ S)
    (hx : ∀ z ∈ E, geometric f z = algebraMap (ZMod p) (Closure p) t) :
    (E.card : ℝ) ≤ (A * overhead (One D) (fun _ => C) ε) *
      (S.card : ℝ)^ε * phi S id (price d) := by
  obtain ⟨e⟩ := roots (L := Closure p) hs hd
  have hl := sets hA he (fun _ => hC) hc h (fun _ => hne) (accepted e ht)
    (E.image unitMap) (by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact Fintype.mem_piFinset.mpr fun _ => hE hx) (by
      intro z hz
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hz
      exact (geometric_eq e x).symm.trans (hx _ hx')) (admissible_price d)
  simpa [card_image_of_injective _ unit_inj,size,shape] using hl

theorem multiset (hc : Estimate D d k ε A)
    (hs : Squarefree f) (hd : f.natDegree = d) (ht : t ≠ 0)
    (s : Widths D) (a : (D → ℤ) →+ (Fin d → ZMod p)) (b : Fin d → ZMod p)
    (E : Finset (D → ℤ)) (hE : E ⊆ s.grid)
    (hx : ∀ x ∈ E, geometric f (a x + b) = algebraMap (ZMod p) (Closure p) t) :
    (E.card : ℝ) ≤ A * (s.grid.card : ℝ)^ε * phi s.grid (fun x => a x + b) (price d) := by
  obtain ⟨e⟩ := roots (L := Closure p) hs hd
  have hl := hc p (fun _ => s) trivial (fun _ => a) (fun _ => b) (Fibre e t)
    (accepted e ht) (E.image unitMap) (by
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
      exact Fintype.mem_piFinset.mpr fun _ => hE hx) (by
      intro z hz
      obtain ⟨x,hx',rfl⟩ := mem_image.mp hz
      exact (geometric_eq e _).symm.trans (hx _ hx')) _ (admissible_price d)
  rw [phi_translate]
  simpa [card_image_of_injective _ unit_inj,volume_eq,flatProduct] using hl

end BeyondBox.Mixed
