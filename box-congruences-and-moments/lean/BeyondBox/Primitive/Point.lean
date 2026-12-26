module

public import BeyondBox.Primitive.Sectors

/-!
# Primitive triples and their slices at a fixed first coordinate
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Size

namespace Primitive

theorem plane {ι : Type*} {s : Finset ι} {B D : ℝ} (hb : 0 < B) (hd : 0 < D)
    (a b : ι → ℝ) (hu : ∀ i ∈ s, 0 < a i ∧ a i ≤ B ∧ |b i| ≤ D)
    (hv : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 1 ≤ |b i * a j - b j * a i|) :
    (s.card:ℝ) ≤ 4*(B*D)+6 := by
  let f (i) := |b i| * B ≤ D * |a i|
  have hl : ((s.filter f).card:ℝ) ≤ 2*(B*D)+3 := by
    apply sector (a := a) (b := b) hb hd
    · intro i hi
      obtain ⟨h,he⟩ := mem_filter.mp hi
      exact ⟨(hu i h).1.ne',by rw [abs_of_pos (hu i h).1]; exact (hu i h).2.1,he⟩
    exact fun _ hi _ hj => hv _ (mem_filter.mp hi).1 _ (mem_filter.mp hj).1
  have hr : ((s.filter (fun i => ¬f i)).card:ℝ) ≤ 2*(D*B)+3 := by
    apply sector (a := b) (b := a) hd hb
    · intro i hi
      obtain ⟨h,he⟩ := mem_filter.mp hi
      have ht := lt_of_not_ge he
      refine ⟨fun hz => ?_,(hu i h).2.2,by linarith⟩
      rw [hz,abs_zero,zero_mul] at ht
      exact (mul_nonneg hd.le (abs_nonneg _)).not_gt ht
    intro i hi j hj hn
    have hh := hv _ (mem_filter.mp hj).1 _ (mem_filter.mp hi).1 (Ne.symm hn)
    rwa [mul_comm (a i),mul_comm (a j)]
  rw [← card_filter_add_card_filter_not f,Nat.cast_add]
  linarith

structure Point where
  x : ℕ
  y : ℕ
  z : ℤ
  deriving DecidableEq

namespace Point

def mul (v : Point) := v.x * v.y

def residual (β : ℝ) (v : Point) := β*v.mul - v.z

structure In (β A B D : ℝ) (v : Point) : Prop where
  xpos : 0 < v.x
  ypos : 0 < v.y
  xle : v.x ≤ A
  yle : v.y ≤ B
  error : |residual β v| ≤ D
  primitive : v.mul.Coprime v.z.natAbs

def swap (v : Point) : Point := ⟨v.y,v.x,v.z⟩

@[simp] theorem swap_swap (v : Point) : v.swap.swap = v := rfl

theorem swap_injective : Function.Injective swap :=
  Function.LeftInverse.injective swap_swap

@[simp] theorem swap_mul (v : Point) : v.swap.mul = v.mul := Nat.mul_comm _ _

variable {v w : Point} {β A B D : ℝ}

theorem In.swap (h : In β A B D v) : In β B A D v.swap := by
  refine ⟨h.ypos,h.xpos,h.yle,h.xle,?_,by rw [swap_mul]; exact h.primitive⟩
  rw [residual,swap_mul]; exact h.error

theorem In.reduced (h : In β A B D v) : v.y.Coprime v.z.natAbs :=
  h.primitive.coprime_dvd_left (dvd_mul_left _ _)

theorem In.factor (h : In β A B D v)
    (he : v.z * ↑w.y = w.z * ↑v.y) : v.y ∣ w.y := by
  have ha := congrArg Int.natAbs he
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast] at ha
  exact h.reduced.dvd_of_dvd_mul_left (ha.symm ▸ dvd_mul_left _ _)

theorem In.rigid (h : In β A B D v) (h' : In β A B D w)
    (hx : v.x = w.x) (he : v.z * ↑w.y = w.z * ↑v.y) : v = w := by
  have hy := Nat.dvd_antisymm (h.factor he) (h'.factor he.symm)
  rw [hy] at he
  have hz := mul_right_cancel₀ (show (w.y:ℤ) ≠ 0 by exact_mod_cast h'.ypos.ne') he
  cases v; cases w; congr

end Point

end Primitive

end BeyondBox.Pairs
