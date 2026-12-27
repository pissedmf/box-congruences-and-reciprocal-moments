module

public import BeyondBox.CubicRows.Fibre
public import BeyondBox.CubicRows.Curve

/-!
# Translating a good row and removing the branch intercepts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicRows

open CubicFourier Icosahedron

variable {p : ℕ} [Fact p.Prime] {Ω I : Type} [Field Ω]

theorem root_count (hp : 5 < p) (hm : p % 15 = 2) (d c x : ZMod p)
    (hd : d ≠ 0) :
    rootCount (d,x+c) = #((family d c).fibre x) := by
  have hab := branch_nonzero hp hm ((x+c) / d)
  have hv : d * J d (x+c) ≠ 0 := by
    rw [J_eq _ _ hd]
    exact mul_ne_zero hd (mul_ne_zero (pow_ne_zero _ hd) (mul_ne_zero hab.1 hab.2))
  have h3 : d^3 ≠ 0 := pow_ne_zero _ hd
  have hi : Function.Injective (fun y : ZMod p => y / d^3) := by
    intro a b e
    change a / d^3 = b / d^3 at e
    exact (div_mul_cancel₀ a h3).symm.trans
      ((congrArg (fun y => y * d^3) e).trans (div_mul_cancel₀ b h3))
  rw [rootCount, ite_eq_left hv, Equation.fibre]
  refine card_bijective _ (Finite.injective_iff_bijective.mp hi) (fun y => ?_)
  simp only [mem_filter,mem_univ,true_and,value_eq,R_eq d _ _ hd,
    mul_eq_zero, pow_ne_zero 9 hd, false_or]

theorem avoid [Fintype I] (ι : ZMod p →+* Ω) (s : Slopes Ω)
    (hp : 5 < p) (hm : p % 15 = 2)
    (d c : I → ZMod p) (hd : ∀ i, ι (d i) ≠ 0) (x : ZMod p) :
    ι x ∉ branchSet ι s d c := by
  intro h
  obtain ⟨⟨i,j⟩,_,e⟩ := mem_image.mp h
  apply private_slope ι ι.injective hp hm _ (s.branch j) ((x + c i) / d i)
  rw [map_div₀,map_add,div_eq_iff (hd i)]
  exact (eq_sub_iff_add_eq.mp e.symm)

theorem rows_aux (ι : ZMod p →+* Ω) (A : Library ι) (hp : 81 < p) (hm : p % 15 = 2)
    (s : Slopes Ω) (h2 : (2 : Ω) ≠ 0) (h3 : (3 : Ω) ≠ 0) :
    RowModels p 1377 := by
  intro b hb
  have hp' : 5 < p := by omega
  obtain ⟨E,hE,hrows⟩ := good_rows s ι hp' hm (fun i => (b i).1) (fun i => (b i).2)
    (separated_inj hb)
  refine ⟨E,?_,?_⟩
  · simp only [Fintype.card_fin] at hE
    exact_mod_cast hE.trans (by decide : 4 * 4 + (4 * 4) ^ 2 ≤ 1377)
  intro D hD S _
  obtain ⟨hn,hinj⟩ := hrows D hD
  let d (i : ↥S) := D + (b i.val).1
  let c (i : ↥S) := (b i.val).2
  have hd (i) : ι (d i) ≠ 0 := by unfold d; rw [map_add]; exact hn i.val
  have hd' (i) : d i ≠ 0 := (map_ne_zero_iff ι ι.injective).mp (hd i)
  have hi : Function.Injective (fun u : ↥S × Fin 4 => s.γ u.2 * ι (d u.1) - ι (c u.1)) := by
    intro u v e
    have h : ((u.1.val,u.2) : Fin 4 × Fin 4) = (v.1.val,v.2) := by
      apply hinj
      simpa only [d,c,map_add] using e
    exact Prod.ext (Subtype.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have h3' : (3 : ZMod p) ≠ 0 := by
    intro e
    exact h3 (by rw [← map_ofNat ι 3, e, map_zero])
  refine model A hp S (rootRow b D) (fun i => family (d i) (c i)) (branchSet ι s d c)
    ?_ (avoid ι s hp' hm d c hd) (fun i => leading h3' _ _) (prime_disc ι s h2 d c hd)
    (transitive ι s h2 h3 d c hd hi) ?_
  · have hs : Fintype.card ↥S ≤ 4 := by simpa using card_le_univ S
    refine card_image_le.trans ?_
    rw [card_univ,Fintype.card_prod,Fintype.card_fin]
    exact Nat.mul_le_mul_right _ hs
  · intro i x
    exact congrArg (Nat.cast : ℕ → ℂ) (root_count hp' hm (d i) (c i) x (hd' i))

end BeyondBox.CubicRows
