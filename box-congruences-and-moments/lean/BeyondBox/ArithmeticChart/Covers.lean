module

public import BeyondBox.ArithmeticChart.Digits

/-!
# From a proper coset progression to one fixed digit format
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Sparse
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {W : Type*} [Fintype W] {p n r : ℕ} [Fact p.Prime]
  {A : Finset (W → ZMod p)} {C : ℝ}

/-- Standard direct-sum formulation. No basis or ambient digit
parametrization of the subgroup is supplied. -/
structure CosetProgression (n : ℕ) (A : Finset (W → ZMod p)) (C : ℝ) where
  s : Widths (Fin n)
  v : (Fin n → ℤ) →+ (W → ZMod p)
  b : W → ZMod p
  H : AddSubgroup (W → ZMod p)
  proper : ∀ x ∈ s.grid, ∀ y ∈ s.grid, ∀ h k : H,
    v x + h.val = v y + k.val → x = y ∧ h = k
  contains : ∀ y ∈ A, ∃ x ∈ s.grid, ∃ h : H, v x + h.val + b = y
  size : (s.grid.card : ℝ) * Nat.card H ≤ C * A.card

def join {I J : Type*} (s : Widths I) (t : Widths J) : Widths (I ⊕ J) where
  side := Sum.elim s.side t.side
  pos := by rintro (i|j); exact s.pos i; exact t.pos j

theorem mem_join {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {s : Widths I} {t : Widths J} {x : I ⊕ J → ℤ} :
    x ∈ (join s t).grid ↔ (x ∘ Sum.inl) ∈ s.grid ∧ (x ∘ Sum.inr) ∈ t.grid := by
  rw [Widths.mem_grid,Widths.mem_grid,Widths.mem_grid]
  constructor
  · exact fun h => ⟨fun i => h (.inl i),fun j => h (.inr j)⟩
  · rintro ⟨h,g⟩ (i|j)
    · exact h i
    · exact g j

variable [DecidableEq W]

theorem enclose (g : CosetProgression n A C) (hn : n ≤ r) :
    ∃ (w : Widths (Fin r ⊕ W)) (u : (Fin r ⊕ W → ℤ) →+ (W → ZMod p)) (b : W → ZMod p),
      Set.InjOn (fun x => u x + b) w.grid ∧
      (∀ y ∈ A, ∃ x ∈ w.grid, u x + b = y) ∧ (w.grid.card : ℝ) ≤ C * A.card := by
  let e := Fin.castLEEmb hn
  obtain ⟨s,hs⟩ := pad_grid g.s e
  obtain ⟨t,a,ht⟩ := subgroup_digits g.H
  let w := join s t
  let l (x : Fin r ⊕ W → ℤ) := (x ∘ Sum.inl) ∘ e
  let m (x : Fin r ⊕ W → ℤ) := a (x ∘ Sum.inr)
  have hl (x) (hx : x ∈ w.grid) : l x ∈ g.s.grid := hs.mapsTo (mem_join.mp hx).1
  have hi (x) (hx : x ∈ w.grid) (y) (hy : y ∈ w.grid)
      (he : l x = l y) (hm : m x = m y) : x = y := by
    obtain ⟨h₁,h₂⟩ := mem_join.mp hx
    obtain ⟨h₃,h₄⟩ := mem_join.mp hy
    funext i
    rcases i with i|j
    · exact congrFun (hs.injOn h₁ h₃ he) i
    · exact congrFun (ht.injOn h₂ h₄ hm) j
  let u : (Fin r ⊕ W → ℤ) →+ (W → ZMod p) := {
    toFun := fun x => g.v (l x) + (m x).val
    map_zero' := by
      change g.v 0 + (a 0).val = 0
      simp
    map_add' := by
      intro x y
      change g.v (l x + l y) + (a ((x ∘ Sum.inr) + (y ∘ Sum.inr))).val =
        g.v (l x) + (m x).val + (g.v (l y) + (m y).val)
      rw [map_add,map_add]
      exact add_add_add_comm _ _ _ _
  }
  refine ⟨w,u,g.b,?_,?_,?_⟩
  · intro x hx y hy he
    have h := g.proper _ (hl x hx) _ (hl y hy) (m x) (m y) (add_right_cancel he)
    exact hi x hx y hy h.1 h.2
  · intro y hy
    obtain ⟨x,hx,h,he⟩ := g.contains y hy
    obtain ⟨v,hv,hv'⟩ := hs.surjOn hx
    obtain ⟨z,hz,hz'⟩ := ht.surjOn (Set.mem_univ h)
    refine ⟨Sum.elim v z,mem_join.mpr ⟨hv,hz⟩,?_⟩
    change g.v (v ∘ e) + (a z).val + g.b = y
    change v ∘ e = x at hv'
    rw [hv',hz',he]
  · let f (x : w.grid) : g.s.grid × g.H := (⟨l x.val,hl _ x.property⟩,m x.val)
    have hf : Function.Injective f := by
      intro x y h
      exact Subtype.ext (hi _ x.property _ y.property
        (congrArg Subtype.val (congrArg Prod.fst h)) (congrArg Prod.snd h))
    have hq := Fintype.card_le_of_injective f hf
    rw [Fintype.card_coe,Fintype.card_prod,Fintype.card_coe,← Nat.card_eq_fintype_card] at hq
    exact (show (w.grid.card : ℝ) ≤ (g.s.grid.card : ℝ) * Nat.card g.H from by exact_mod_cast hq).trans g.size

end BeyondBox.ArithmeticChart
