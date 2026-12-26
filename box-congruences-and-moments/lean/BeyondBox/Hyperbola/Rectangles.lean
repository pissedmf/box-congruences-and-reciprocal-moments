module

public import BeyondBox.Hyperbola.Modulus

/-!
# A change of variables on arbitrary half-open rectangles
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Endpoint
open scoped Topology

namespace Hyperbola

variable {a h : ℤ} {q d j b u v m n : ℕ} {x X y Y U V Z C : ℝ}

def strip (x X : ℝ) := Ioc ⌊x⌋₊ ⌊X⌋₊

theorem mem_strip (hx : 0 ≤ x) (hX : 0 ≤ X) :
    u ∈ strip x X ↔ x < u ∧ (u:ℝ) ≤ X := by
  rw [strip,mem_Ioc,Nat.floor_lt hx,Nat.le_floor_iff hX]

theorem strip_zero (X : ℝ) : strip 0 X = segmentN ⌊X⌋₊ := by
  ext i
  simp [strip,segmentN]
  omega

theorem down (hd : 0 < d) (hx : 0 ≤ x) (hX : 0 ≤ X) :
    u ∈ strip (x/d) (X/d) ↔ d*u ∈ strip x X := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  rw [mem_strip (by positivity) (by positivity),mem_strip hx hX,Nat.cast_mul,
    div_lt_iff₀ hp,le_div_iff₀ hp,mul_comm (u:ℝ)]

def domain (x X y Y : ℝ) := strip x X ×ˢ strip y Y

def box (a h : ℤ) (q : ℕ) (x X y Y : ℝ) :=
  (domain x X y Y).filter (congr a h q)

theorem mem_box :
    (u,v) ∈ box a h q x X y Y ↔ u ∈ strip x X ∧ v ∈ strip y Y ∧ congr a h q (u,v) := by
  simp only [box,domain,mem_filter,mem_product,and_assoc]

def scale (m n : ℕ) (p : ℕ × ℕ) := (m*p.1,n*p.2)

theorem scale_part (hd : d = common h q) (hq : 0 < q)
    (hj : j ∈ d.divisors) (hb : b ∈ (d/j).divisors)
    (hx : 0 ≤ x) (hX : 0 ≤ X) (hy : 0 ≤ y) (hY : 0 ≤ Y) :
    (box a h q x X y Y).filter (inPart d j b) =
    (box (a*b) (h/d) (q/d) (x/(j*b:ℕ)) (X/(j*b:ℕ)) (y/(d/j:ℕ)) (Y/(d/j:ℕ))).image
      (scale (j*b) (d/j)) := by
  have hj' := Nat.pos_of_mem_divisors hj
  have hb' := Nat.pos_of_mem_divisors hb
  have hjd := Nat.dvd_of_mem_divisors hj
  have hr := quotient_pos (by rw [hd]; exact common_pos h hq) hjd
  have hm := mul_pos hj' hb'
  ext ⟨u,v⟩
  rw [mem_filter,mem_image]
  constructor
  · rintro ⟨hp,⟨u,rfl⟩,⟨v,rfl⟩⟩
    refine ⟨(u,v),?_,rfl⟩
    rwa [mem_box,down hm hx hX,down hr hy hY,← pull a hd hq hjd,← mem_box]
  rintro ⟨⟨i,k⟩,hp,he⟩
  change (j*b*i,d/j*k) = (u,v) at he
  cases he
  rw [mem_box,down hm hx hX,down hr hy hY,← pull a hd hq hjd,← mem_box] at hp
  exact ⟨hp,dvd_mul_right _ _,dvd_mul_right _ _⟩

end Hyperbola

end BeyondBox.Pairs
