module

public import BeyondBox.PlaneEstimate.Symbols

/-!
# Simultaneous smoothness and bounded osculation tests
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.PlaneEstimate

open MvPolynomial BeyondBox.Specialization BeyondBox.ExpansionReduction

variable {d p k : ℕ} [Fact p.Prime]

def orders (k : ℕ) :=
  (Grid.rect (fun _ : Fin 2 => k)).filter fun κ => 0 < κ 0 + κ 1

abbrev chosen (d k : ℕ) :=
  Fin 2 × (∀ κ : orders k, ↥(Osculation.tests (universal d) (point d) κ.val))

def witness (v : chosen d k) : Symbols d :=
  eval (point d) (pderiv v.1 (universal d)) * ∏ κ : orders k, (v.2 κ).val

def chart (d : ℕ) : Chart PlaneRows where
  Param := Parameters d
  eqs := {eval (point d) (universal d)}
  tests k := univ.image (witness (d := d) (k := k))

instance (d : ℕ) : Fintype (chart d).Param := inferInstanceAs (Fintype (Parameters d))

theorem witness_value (c : Parameters d → ZMod p) (y : Values PlaneRows p) (v : chosen d k) :
    atSite c y (witness v) =
    eval (coord y) (pderiv v.1 (eqn c)) * ∏ κ : orders k, atSite c y (v.2 κ).val := by
  rw [witness,map_mul,map_prod,substitute,← pderiv_map,specialize]

theorem pass_iff (c : Parameters d → ZMod p) (y : Values PlaneRows p) :
    (chart d).Pass c k y ↔ Regular k (eqn c) (coord y) := by
  change ((∀ f ∈ ({eval (point d) (universal d)} : Finset (Symbols d)), atSite c y f = 0) ∧
    ∃ f ∈ univ.image (witness (d := d) (k := k)), IsUnit (atSite c y f)) ↔ _
  simp only [mem_singleton,forall_eq]
  rw [substitute,specialize,Regular]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨f,hf,hu⟩
    obtain ⟨v,_,rfl⟩ := mem_image.mp hf
    rw [witness_value,isUnit_iff_ne_zero,mul_ne_zero_iff,prod_ne_zero_iff] at hu
    refine ⟨⟨v.1,hu.1⟩,?_⟩
    intro κ hk hd
    let j : orders k := ⟨κ,mem_filter.mpr ⟨Grid.mem_rect.mpr hd,hk⟩⟩
    exact (criterion c y κ).mpr ⟨_,(v.2 j).property,hu.2 j (mem_univ _)⟩
  · rintro ⟨⟨i,hi⟩,ht⟩
    have aux (j : orders k) : ∃ f ∈ Osculation.tests (universal d) (point d) j.val,
        atSite c y f ≠ 0 := by
      obtain ⟨hj,hh⟩ := mem_filter.mp j.property
      exact (criterion c y _).mp (ht j hh (Grid.mem_rect.mp hj))
    choose f hf hu using aux
    let v : chosen d k := ⟨i,fun j => ⟨f j,hf j⟩⟩
    refine ⟨witness v,mem_image_of_mem _ (mem_univ v),?_⟩
    rw [witness_value,isUnit_iff_ne_zero]
    exact mul_ne_zero hi (prod_ne_zero_iff.mpr fun j _ => hu j)

theorem decreasing (d : ℕ) : Decreasing (chart d).family := by
  rintro p hp R ⟨c,rfl⟩ k l hkl y hy
  rw [pass_iff (d := d) c y] at hy ⊢
  exact ⟨hy.1,hy.2.1,fun κ h hh => hy.2.2 κ h (fun i => (hh i).trans hkl)⟩

end BeyondBox.PlaneEstimate
