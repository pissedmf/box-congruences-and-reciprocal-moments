module

public import BeyondBox.Grids.Separation

/-!
# Equal-length shifted subintervals and separation of descendants
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc
open scoped Topology ContDiff ENNReal

namespace Correlation

variable {k d p q n m i j u v w L N : ℕ} {α x y z R A B C D t ε : ℝ} {a : ℤ}

open Hyperbola (congr complete_row)
namespace Grids

variable {b M P r : ℕ} {U V X Y Z Δ : ℝ}

namespace Batch

variable (g : Batch d R)

variable {l l' : Label}

theorem next_positive : 0 < g.next := by linarith [g.grow,g.rp]

theorem next_lower : g.X^2 ≤ g.next :=
  pow_le_pow_left₀ g.positive.le (le_mul_of_one_le_left g.positive.le (scale_one d)) _

theorem location (h : l ∈ g.choices x) (hz : z ∈ Set.Icc (left d l) (left d l+1/g.next)) :
    z ∈ interval (l.1^d) l.2 ∧ center d l ≤ z ∧ z ≤ center d l+3/g.X^2 := by
  have hv := (g.valid_label h).1
  have ht := g.bounds hv
  have hp := (g.valid _ hv).1.pos
  have hq := g.positive
  have hi : 1/g.next ≤ 1/((l.1:ℝ)^d)^2 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) ht.2 _)
  obtain ⟨hl,hr⟩ := hz
  rw [left,mul_comm 2,pow_mul] at hl hr
  have hu : z ≤ center d l+3/((l.1:ℝ)^d)^2 := by
    simp only [div_eq_mul_inv] at hr hi ⊢
    linarith
  refine ⟨?_,by linarith [show 0 ≤ 2/((l.1:ℝ)^d)^2 by positivity],
    hu.trans (add_le_add_right (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ hq.le ht.1 _)) _)⟩
  simp only [interval,Set.mem_Icc,Int.cast_natCast,Nat.cast_pow]
  unfold center point at hl hu
  rw [Nat.cast_pow] at hl hu
  exact ⟨hl,hu⟩

theorem nesting (h : l ∈ g.choices x) :
    Set.Icc (left d l) (left d l+1/g.next) ⊆ Set.Icc x (x+1/R) := by
  intro z hz
  obtain ⟨_,ha,hb⟩ := g.location h hz
  obtain ⟨_,_,_,hl,_⟩ := g.valid_label h
  have hr := g.rp
  have hx := g.positive
  have hi : 3/g.X^2 ≤ 1/(4*R) := by
    field_simp
    nlinarith [g.xr,g.big]
  exact ⟨by linarith [hl.1,show 0 < 1/(4*R) by positivity],
    by linarith [hl.2,show 1/R=4*(1/(4*R)) by ring,show 3/(4*R)=3*(1/(4*R)) by ring]⟩

theorem apart (h : l ∈ g.choices x) (h' : l' ∈ g.choices y) (he : l ≠ l')
    (ha : z ∈ Set.Icc (left d l) (left d l+1/g.next))
    (hb : t ∈ Set.Icc (left d l') (left d l'+1/g.next)) :
    g.gap/2 ≤ |z-t| := by
  have hv := (g.location h ha).2
  have hu := (g.location h' hb).2
  have hg := g.space
  simp only [div_eq_mul_inv] at hg hu hv
  rw [le_abs]
  rcases le_abs.mp (g.separation h h' he) with h₁|h₁
  · left; linarith [hv.1,hu.2,g.gp]
  right; linarith [hu.1,hv.2,g.gp]

theorem wide : 1/g.next < g.gap/2 := by
  have hx := g.positive
  have hh := one_div_le_one_div_of_le (by positivity) g.next_lower
  have hg := g.space
  simp only [div_eq_mul_inv] at hg hh ⊢
  linarith [g.gp]

end Batch

end Grids

end Correlation

end BeyondBox.Pairs
