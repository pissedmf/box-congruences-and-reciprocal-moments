module

public import BeyondBox.CubicRows.Standard

/-!
# Normalized cubics, their branch intercepts and geometric transitivity
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicRows

open CubicFourier Icosahedron Polynomial

theorem separated_inj {X : Type*} {b : Fin 4 → X} (h : Separated (b 0) (b 1) (b 2) (b 3)) :
    Function.Injective b := by
  obtain ⟨h01,h02,h03,h12,h13,h23⟩ := h
  intro i j he
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact (h01 he).elim
    | exact (h01 he.symm).elim
    | exact (h02 he).elim
    | exact (h02 he.symm).elim
    | exact (h03 he).elim
    | exact (h03 he.symm).elim
    | exact (h12 he).elim
    | exact (h12 he.symm).elim
    | exact (h13 he).elim
    | exact (h13 he.symm).elim
    | exact (h23 he).elim
    | exact (h23 he.symm).elim

variable {k K Ω I : Type} [Field k] [Field Ω] [Field K]

def family (d c : k) : Equation k :=
  ⟨F₀ (scaled d c), F₁ (scaled d c), F₂ (scaled d c), -27⟩

theorem leading (h3 : (3 : k) ≠ 0) (d c : k) : (family d c).d ≠ 0 := by
  change (-27 : k) ≠ 0
  rw [show (-27 : k) = -(3 ^ 3) by ring]
  exact neg_ne_zero.mpr (pow_ne_zero _ h3)

theorem value_eq (d c x y : k) : (family d c).value x y = F ((x+c)/d) y := by
  have e : (evalRingHom x) (scaled d c) = (x+c)/d := by
    change (scaled d c).eval x = _
    simp [scaled, div_eq_mul_inv]
    ring
  change evalRingHom x (F₀ (scaled d c)) + evalRingHom x (F₁ (scaled d c)) * y +
    evalRingHom x (F₂ (scaled d c)) * y^2 + -27 * y^3 = _
  simp only [F,F₀,F₁,F₂,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,e]
  ring

theorem disc_eq (ι : k →+* Ω) (d c : k) (z : Ω) :
    (family d c).disc ι z =
      2 ^ 12 * A₀ ((z+ι c)/ι d) ^ 5 * B₀ ((z+ι c)/ι d) ^ 3 := by
  let ψ := eval₂RingHom ι z
  have e : ψ (scaled d c) = (z+ι c)/ι d := by
    change (scaled d c).eval₂ ι z = _
    simp [scaled,div_eq_mul_inv]
    ring
  change cubicDisc (ψ (F₀ (scaled d c))) (ψ (F₁ (scaled d c))) (ψ (F₂ (scaled d c)))
    (ι (-27)) = _
  rw [← cubicDisc_F]
  simp only [F₀,F₁,F₂,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,e]

theorem generic_eq [Algebra Ω[X] K] (ι : k →+* Ω) (d c : k) :
    (family d c).poly ((algebraMap Ω[X] K).comp (mapRingHom ι)) =
      FPoly (translate K (ι d) (ι c)) := by
  let ψ := (algebraMap Ω[X] K).comp (mapRingHom ι)
  have e : ψ (scaled d c) = translate K (ι d) (ι c) := by
    change algebraMap Ω[X] K ((scaled d c).map ι) = _
    simp [scaled, translate]
  change (family d c).poly ψ = _
  rw [cubic_eq]
  simp only [Equation.poly,family,F₀,F₁,F₂,map_add,map_sub,map_mul,map_pow,map_neg,map_ofNat,e]

theorem transitive [Fintype I] (ι : k →+* Ω)
    (s : Slopes Ω) (h2 : (2 : Ω) ≠ 0) (h3 : (3 : Ω) ≠ 0)
    (d c : I → k) (hd : ∀ i, ι (d i) ≠ 0)
    (sep : Function.Injective (fun t : I × Fin 4 => s.γ t.2 * ι (d t.1) - ι (c t.1))) :
    Transitive ι (fun i => family (d i) (c i)) := by
  intro K L _ _ _ _ _ _ _ x hx roots a b
  simp only [generic_eq] at roots
  obtain ⟨g,hg⟩ := cover_transitive s h2 h3 _ _ hd sep x hx roots a b univ
  exact ⟨g,fun i => hg i (mem_univ _)⟩

def branchSet [Fintype I] (ι : k →+* Ω) (s : Slopes Ω) (d c : I → k) :=
  univ.image (fun t : I × Fin 4 => s.γ t.2 * ι (d t.1) - ι (c t.1))

theorem prime_disc [Fintype I] (ι : k →+* Ω) (s : Slopes Ω) (h2 : (2 : Ω) ≠ 0)
    (d c : I → k) (hd : ∀ i, ι (d i) ≠ 0) (i : I) (z : Ω)
    (hz : z ∉ branchSet ι s d c) : (family (d i) (c i)).disc ι z ≠ 0 := by
  have hn (j : Fin 4) : (z + ι (c i)) / ι (d i) - s.γ j ≠ 0 := by
    intro h
    have h' := (div_eq_iff (hd i)).mp (sub_eq_zero.mp h)
    exact hz (mem_image.mpr ⟨(i,j),mem_univ _,(eq_sub_of_add_eq h').symm⟩)
  rw [disc_eq,s.A,s.B]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h2)
    (pow_ne_zero _ (mul_ne_zero (hn _) (hn _))))
    (pow_ne_zero _ (mul_ne_zero (hn _) (hn _)))

end BeyondBox.CubicRows
