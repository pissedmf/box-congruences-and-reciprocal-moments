module

public import BeyondBox.Tail.Divisor

/-!
# Counting the primitive triples over an enlarged product arc
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins

namespace Tail

variable {A B C D X δ t l q : ℝ} {s : Finset Point} {r : ℚ}

def top (C X D : ℝ) := C^2*X^2/D

def gap (C X D : ℝ) := C/(X*D)

def products (r : ℚ) (C X D : ℝ) :=
  hits r (-2*gap C X D) (4*gap C X D) ⌊top C X D⌋₊

def volume (C X D : ℝ) := 4*C^3*X/D^2

theorem identity (hx : 0 < X) (hd : 0 < D) :
    top C X D * (4*gap C X D) = volume C X D := by
  unfold top gap volume
  field_simp

theorem shape {v : Point} (hp : In (r:ℝ) A B l v) (h : A*B ≤ top C X D) :
    0 < v.mul ∧ v.mul ≤ top C X D := by
  have ha := (Nat.cast_nonneg v.x).trans hp.xle
  exact ⟨Nat.mul_pos hp.xpos hp.ypos,by
    rw [Point.mul,Nat.cast_mul]
    exact (mul_le_mul hp.xle hp.yle (by positivity) ha).trans h⟩

theorem collect (h : A*B ≤ top C X D) (hl : 0 < gap C X D) (hu : 4*gap C X D ≤ 1)
    (hs : ∀ v ∈ s, In (r:ℝ) A B (gap C X D) v) :
    (s.card:ℝ) ≤ ∑ w ∈ products r C X D, (w.divisors.card:ℝ) := by
  have hm (v) (hv : v ∈ s) : v.mul ∈ products r C X D := by
    obtain ⟨hp,hb⟩ := shape (hs v hv) h
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,Nat.le_floor hb⟩,v.z,?_⟩
    have he := (hs v hv).error
    rw [Point.residual,abs_le] at he
    rw [Set.mem_Ico]
    constructor <;> linarith
  have he := sum_fiberwise_of_maps_to hm (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [← he]
  apply sum_le_sum
  intro w _
  rw [Nat.cast_le]
  apply card_le_card_of_injOn Point.x
  · intro v hv
    obtain ⟨hv,hw⟩ := mem_filter.mp hv
    rw [← hw]
    exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,(shape (hs v hv) h).1.ne'⟩
  intro v hv v' hv' h'
  obtain ⟨hv,hw⟩ := mem_filter.mp hv
  obtain ⟨hv',hw'⟩ := mem_filter.mp hv'
  have hy := hw.trans hw'.symm
  unfold Point.mul at hy
  rw [h'] at hy
  have ht := Nat.eq_of_mul_eq_mul_left (hs v' hv').xpos hy
  have hz : v.z = v'.z := by
    by_contra hn
    have hh : (1:ℝ) ≤ |(v.z:ℝ)-v'.z| := by
      exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hn)
    have ha := (hs v hv).error
    have hb := (hs v' hv').error
    rw [Point.residual,hw,abs_le] at ha
    rw [Point.residual,hw',abs_le] at hb
    rcases le_abs.mp hh with he|he <;> linarith
  cases v; cases v'; congr

end Tail

end BeyondBox.Pairs
