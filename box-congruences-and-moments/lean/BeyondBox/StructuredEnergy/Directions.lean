module

public import BeyondBox.StructuredEnergy.SurfaceGeometry

/-!
# The slope alternative via finite differences and the transverse-plane exclusion
-/

@[expose] public section

noncomputable section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

open scoped Polynomial.Bivariate

open BeyondBox.ExpansionReduction

variable {K : Type*} [Field K] {f : K → K → K → K} {d : ℕ}

def Invariant (f : K → K → K → K) (a : K) : Prop :=
  ∀ x y z t, f (x+t) (y+a*t) z = f x y z

def flipXY (f : K → K → K → K) := fun y x z => f x y z

def DirectionBound (f : K → K → K → K) (d : ℕ) : Prop :=
  ∀ s T, Parallel f s T → T.card ≤ d*(d-1)

theorem directions (h : TranslationBezout f d) :
    DirectionBound f d ∨ (∃ a, Invariant f a) ∨ Invariant (flipXY f) 0 := by
  by_cases hn : ∃ a, Invariant f a
  · exact Or.inr (Or.inl hn)
  by_cases hv : Invariant (flipXY f) 0
  · exact Or.inr (Or.inr hv)
  left
  intro s T ht
  cases s with
  | none =>
    unfold Invariant flipXY at hv
    push Not at hv
    obtain ⟨y,x,z,t,he⟩ := hv
    apply h 0 t ⟨x,y,z,by simpa using he⟩ none T ht
    intro w hw r
    change f (w.2 + 0) (r+t) w.1 - f w.2 r w.1 = 0
    have hm : ∀ v, f w.2 v w.1 = 0 := ht _ hw
    rw [add_zero, hm, hm, sub_zero]
  | some a =>
    have ha : ¬ Invariant f a := fun h' => hn ⟨a,h'⟩
    unfold Invariant at ha
    push Not at ha
    obtain ⟨x,y,z,t,he⟩ := ha
    apply h t (a*t) ⟨x,y,z,he⟩ (some a) T ht
    intro w hw r
    have hm : ∀ v, f v (a*v+w.2) w.1 = 0 := ht _ hw
    change f (r+t) (a*r+w.2+a*t) w.1 - f r (a*r+w.2) w.1 = 0
    rw [show a*r+w.2+a*t = a*(r+t)+w.2 by ring, hm, hm, sub_zero]

theorem outside_cylinder (h : SurfaceData f d) (hn : ¬ Cylinder f) : DirectionBound f d := by
  rcases directions h.bezout with hd|⟨a,ha⟩|hv
  · exact hd
  · obtain ⟨G,hG⟩ := h.originX
    exfalso
    apply hn
    refine ⟨-a,1,G,Or.inr one_ne_zero,?_⟩
    intro x y z
    rw [← hG, ← ha x y z (-x), add_neg_cancel, one_mul, mul_neg, neg_mul, add_comm y]
  · obtain ⟨G,hG⟩ := h.originY
    exfalso
    apply hn
    refine ⟨1,0,G,Or.inl one_ne_zero,?_⟩
    intro x y z
    rw [← hG, one_mul,zero_mul,add_zero]
    simpa [flipXY] using (hv y x z (-y)).symm

theorem NoPlane.flip (h : NoPlane f) : NoPlane (flipXY f) := by
  intro x y z hx hy hz hi
  exact h y x z hy hx hz (fun u v r s hy' hx' => hi u v r s hx' hy')

/-- A line on a transverse section would sweep out an entire plane. -/
theorem transverse {a : K} (h : NoPlane f) (hi : Invariant f a)
    (x : K) (ℓ : Option K × K) : ¬ Contains (fun y z => f x y z) ℓ := by
  intro hl
  rcases ℓ with ⟨_|m,b⟩
  · obtain ⟨u,v,he⟩ := h (fun s _ => x+s) (fun s _ => b+a*s) (fun _ t => t)
      ⟨1,0,x,by intros; ring⟩ ⟨a,0,b,by intros; ring⟩ ⟨0,1,0,by intros; ring⟩
      (fun _ _ _ _ h₁ _ h₂ => ⟨add_left_cancel h₁,h₂⟩)
    exact he ((hi x b v u).trans (hl v))
  · obtain ⟨u,v,he⟩ := h (fun s _ => x+s) (fun s t => t+a*s) (fun _ t => m*t+b)
      ⟨1,0,x,by intros; ring⟩ ⟨a,1,0,by intros; ring⟩ ⟨0,m,b,by intros; ring⟩
      (fun _ _ _ _ h₁ h₂ _ => by
        have h₃ := add_left_cancel h₁
        rw [h₃] at h₂
        exact ⟨h₃, add_right_cancel h₂⟩)
    exact he ((hi x v (m*v+b) u).trans (hl v))

end BeyondBox.StructuredEnergy
