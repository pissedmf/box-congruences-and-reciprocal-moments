module

public import BeyondBox.Generic.Products
public import BeyondBox.Jacobian.Generic

/-!
# Transferring moving polynomial tuples to a quotient field

The equation is an identity over the product ring. Nonconstancy
is a finite disjunction, with one option for each positive coefficient
in each component. One of these options survives in the field.
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.Generic

variable {I ι : Type*} [Fintype ι] {F : I → Type*} [∀ i, Field (F i)]
  {L : Type*} [Field L] {k : ℕ}

theorem motion (q : (∀ i, F i) →+* L) (f : ι → Polynomial (∀ i, F i))
    (hd : ∀ j, (f j).natDegree ≤ k)
    (hv : ∀ i, ∃ j, ((f j).map (proj F i)).natDegree ≠ 0) :
    ∃ j, ((f j).map q).natDegree ≠ 0 := by
  let h (z : ι × Fin k) := (f z.1).coeff (z.2.val+1)
  have hh (i) : ∃ z, h z i ≠ 0 := by
    obtain ⟨j,hj⟩ := hv i
    let P := (f j).map (proj F i)
    have hp : P.natDegree ≠ 0 := hj
    have hn : P.natDegree ≤ k := natDegree_map_le.trans (hd j)
    let z : Fin k := ⟨P.natDegree-1,by omega⟩
    refine ⟨(j,z),?_⟩
    have hl := leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (Nat.pos_of_ne_zero hp))
    rw [leadingCoeff] at hl
    have he : z.val + 1 = P.natDegree := Nat.sub_add_cancel (Nat.pos_of_ne_zero hp)
    change proj F i ((f j).coeff (z.val + 1)) ≠ 0
    rw [← coeff_map,he]
    exact hl
  obtain ⟨⟨j,r⟩,hj⟩ := one_survives q h hh
  refine ⟨j,fun he => hj ?_⟩
  change q ((f j).coeff (r.val+1)) = 0
  rw [← coeff_map]
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem map_sum_comp {R S : Type*} [CommRing R] [CommRing S] (u : R →+* S)
    (P : R[X]) (f : ι → R[X]) :
    (∑ j, P.comp (f j)).map u = ∑ j, (P.map u).comp ((f j).map u) := by
  change (mapRingHom u) (∑ j, P.comp (f j)) = _
  rw [map_sum]
  exact sum_congr rfl fun j _ => map_comp _ _ _

theorem moves (q : (∀ i, F i) →+* L)
    (P : Polynomial (∀ i, F i)) (u : ι → ∀ i, F i)
    (h : ∀ i, Moves (P.map (proj F i)) k (fun j => u j i)) :
    Moves (P.map q) k (q ∘ u) := by
  choose f z hd he hs hv using h
  choose g hg hp using fun j => assemble (fun i => f i j) (fun i => hd i j)
  refine ⟨fun j => (g j).map q, q z,fun j => natDegree_map_le.trans (hg j),?_,?_,?_⟩
  · intro j
    have h₀ : (g j).coeff 0 = u j := by
      funext i
      change proj F i ((g j).coeff 0) = _
      rw [← coeff_map,hp,coeff_zero_eq_eval_zero]
      exact he i j
    rw [← coeff_zero_eq_eval_zero,coeff_map,h₀]
    rfl
  · have h₀ : ∑ j, P.comp (g j) = C z := by
      apply separate
      intro i
      rw [map_sum_comp,map_C]
      simp only [hp]
      exact hs i
    rw [← map_sum_comp,h₀,map_C]
  · refine motion q g hg fun i => ?_
    simp only [hp]
    exact hv i

end BeyondBox.Generic
