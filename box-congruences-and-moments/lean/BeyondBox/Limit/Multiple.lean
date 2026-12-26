module

public import BeyondBox.Limit.Triangle

/-!
# Removing two divisibility conditions on the triangle by scaling
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins BeyondBox.Pairs.Dilation
open scoped Topology

namespace Limit

variable {α u l A B C X δ t c ε η : ℝ} {r : ℚ} {P Q : ℕ → Prop} {w i j : ℕ}

variable {R : ℝ → ℝ → Prop}

variable {a b x y : ℝ} {f g : ℝ → ℝ → ℝ}

variable {s z d e : ℝ} {n : ℕ}

variable {p q m : ℕ}

def tri (P : ℕ → Prop) (X : ℝ) := pick P X 2 triangle

def sector (P : ℕ → Prop) (X : ℝ) (p q : ℕ) :=
  (tri P X).filter (fun v => p ∣ v.1 ∧ q ∣ v.2)

def lift (P : ℕ → Prop) (p q w : ℕ) := P (p*q*w)

theorem ArcTest.lift (h : ArcTest α u l P) (p q : ℕ) :
    ArcTest (α*(p*q:ℕ)) u l (Limit.lift P p q) := by
  constructor
  · intro w hw
    apply h.includes
    rw [strict,Nat.cast_mul (p*q),← mul_assoc]
    exact hw
  intro w hw
  have hi := h.excludes _ hw
  rw [closed,Nat.cast_mul (p*q),← mul_assoc] at hi
  exact hi

theorem scaled (hp : 0 < p) (hq : 0 < q) (hx : 0 < X) :
    (i,j) ∈ pick (lift P p q) X 2 (scale triangle p q) ↔
      (p*i,q*j) ∈ tri P X := by
  have ha := area.scale (by exact_mod_cast hp : (1:ℝ) ≤ p) (by exact_mod_cast hq : (1:ℝ) ≤ q)
  rw [uncap ha hx,tri,uncap area hx,scale,lift,show p*i*(q*j)=p*q*(i*j) by ring,
    Nat.cast_mul,Nat.cast_mul,mul_div_assoc,mul_div_assoc]
  simp [Nat.pos_iff_ne_zero,hp.ne',hq.ne']

theorem detach (P : ℕ → Prop) (hp : 0 < p) (hq : 0 < q) (hx : 0 < X) :
    (sector P X p q).card = (pick (lift P p q) X 2 (scale triangle p q)).card := by
  symm
  refine card_bij (fun v _ => (p*v.1,q*v.2)) ?_ ?_ ?_
  · rintro ⟨i,j⟩ h
    exact mem_filter.mpr ⟨(scaled hp hq hx).mp h,dvd_mul_right _ _,dvd_mul_right _ _⟩
  · rintro ⟨i,j⟩ _ ⟨i',j'⟩ _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    exact Prod.ext (Nat.eq_of_mul_eq_mul_left hp h₁) (Nat.eq_of_mul_eq_mul_left hq h₂)
  rintro ⟨i,j⟩ h
  obtain ⟨h,hp',hq'⟩ := mem_filter.mp h
  change p ∣ i at hp'
  change q ∣ j at hq'
  obtain ⟨u,rfl⟩ := hp'
  obtain ⟨v,rfl⟩ := hq'
  exact ⟨(u,v),(scaled hp hq hx).mpr h,rfl⟩

end Limit

end BeyondBox.Pairs
