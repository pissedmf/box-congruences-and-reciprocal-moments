module

public import BeyondBox.Thin.Inverse

/-!
# Moving one exceptional coordinate to a short row
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

open BeyondBox.Pairs.Dilation (sample tile)
open scoped Topology

variable {c u F Z Y q : ℝ} {S T E M : Finset ℕ} {w m d : ℕ}
  {L : Finset (ℕ × ℕ)}

variable {i' j' : ℕ}

variable {bad : ℕ → Prop}

def RareAfter (A U Z F : ℝ) (bad : ℕ → Prop) := ∀ i : ℕ, U+i ≤ Z →
  ∀ E : Finset ℕ, E ⊆ segmentN ⌊A/exp (U+i)⌋₊ →
    (∀ x ∈ E, ¬ present (segment U (U+i)) x ∧
      ∃ p ∈ segment U Z, bad (x*p)) →
    (E.card:ℝ) ≤ A/exp (U+i)*(F*ratio U i)

def Exception (M : Finset ℕ) (A B J U Z : ℝ) (bad : ℕ → Prop) (x : Pair) :=
  x ∈ Size.box M ⌊A⌋₊ ⌊B⌋₊ ∧ ((x.1*x.2).divisors.card:ℝ) ≤ exp (20*J) ∧
  present (segment U Z) x.1 ∧ bad x.1

variable (g : Setup C X J H ε K c u r M) (h : Sides C X J A B)
    (hC : C ≤ exp J) (hZ : Z ≤ stop ε J)
    (hf : 0 ≤ F) (hm : RareAfter A (start ε J) Z F bad)
include g h hC hf hm

theorem Setup.shorten (hl : ∀ x ∈ L, Exception M A B J (start ε J) Z bad x)
    (hi : ∀ x ∈ L, index (start ε J) Z x.1 = i) :
    (L.card:ℝ) ≤ 40*J * ((X/H) * (9*C^3*(F*ratio (start ε J) i) + shortError K J)) := by
  have hx := g.xp
  have hh := g.hp
  have hk := g.kp
  have hj := g.jp
  let U := start ε J
  let P := exp (U+i)
  let f (x : Pair) := least (segment U Z) x.1
  let a (x : Pair) := shift (f x) x
  let E := (L.image a).image Prod.fst
  have hu : 0 < U := by unfold U; linarith [g.lo]
  have hr : 0 ≤ ratio (start ε J) i := by change 0 ≤ U/(U+i); positivity
  have hc := g.cp'
  rcases L.eq_empty_or_nonempty with hz|⟨x,hx'⟩
  · rw [hz,card_empty,Nat.cast_zero]; unfold shortError; positivity
  have hp (x) (hx : x ∈ L) : f x ∈ segment U Z ∧ f x ∣ x.1 := chosen (hl x hx).2.2.1
  have ht (x) (hx : x ∈ L) : U+i ≤ Z ∧ P ≤ f x ∧ (f x:ℝ) ≤ 3*P ∧
      ¬present (segment U (U+i)) x.1 := by
    unfold P f
    rw [← hi x hx]
    exact (position (hl x hx).2.2.1 hu.le).2
  have h₀ (x) (hx : x ∈ L) : 0 < x.1*x.2 ∧ ((x.1*x.2).divisors.card:ℝ) ≤ exp (20*J) := by
    obtain ⟨ha,hb,_⟩ := mem_box.mp (hl x hx).1
    exact ⟨Nat.mul_pos ha.1 hb.1,(hl x hx).2.1⟩
  have h₁ (x) (hx : x ∈ L) : (a x).1 ∈ segmentN ⌊A/P⌋₊ ∧
      (a x).2 ∈ segmentN ⌊3*P*B⌋₊ ∧ (a x).1*(a x).2 ∈ M := by
    obtain ⟨ha,hb,hw⟩ := mem_box.mp (hl x hx).1
    have hd := (hp x hx).2
    have hn := (mem_segment.mp (hp x hx).1).1.pos
    refine ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha.1 hd) hn,Nat.le_floor ?_⟩,
      mem_Icc.mpr ⟨Nat.mul_pos hn hb.1,Nat.le_floor ?_⟩,by unfold a; rwa [shift_prod hd]⟩
    · rw [le_div_iff₀ (exp_pos _)]
      have he : ((a x).1:ℝ)*f x = x.1 := by exact_mod_cast Nat.div_mul_cancel hd
      exact (mul_le_mul_of_nonneg_left (ht x hx).2.1 (Nat.cast_nonneg _)).trans
        (he.le.trans ((Nat.cast_le.mpr ha.2).trans (Nat.floor_le (g.ap h).le)))
    change ((f x*x.2:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul]
    exact mul_le_mul (ht x hx).2.2.1 ((Nat.cast_le.mpr hb.2).trans (Nat.floor_le (g.ap h.switch).le))
      (Nat.cast_nonneg _) (by unfold P; positivity)
  have hs : E ⊆ segmentN ⌊A/P⌋₊ := by
    intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact (h₁ w hw).1
  have h₂ := hm i (ht x hx').1 E hs (by
    intro t ht'
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht'
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    have hd := Nat.div_mul_cancel (hp w hw).2
    exact ⟨inherit_absence (ht w hw).2.2.2 ⟨f w,hd.symm⟩,f w,(hp w hw).1,
      show bad (w.1 / f w * f w) by rw [hd]; exact (hl w hw).2.2.2⟩)
  have h₃ : L.image a ⊆ region M E (segmentN ⌊3*P*B⌋₊) := by
    intro y hy
    refine mem_region.mpr ⟨mem_image_of_mem _ hy,?_⟩
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact (h₁ w hw).2
  exact (inverse (f:=f) (fun x hx => ⟨(mem_segment.mp (hp x hx).1).1,(hp x hx).2⟩)
    h₀).trans (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr (card_le_card h₃)).trans
      (g.moved h hC (exp_le_exp.mpr (by simp [U])) hs (mul_nonneg hf hr) h₂)) (by positivity))

end Thin

end BeyondBox.Pairs
