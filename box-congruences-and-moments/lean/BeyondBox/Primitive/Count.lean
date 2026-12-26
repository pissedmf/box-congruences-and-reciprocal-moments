module

public import BeyondBox.Primitive.Point

/-!
# An area bound with the shorter of the two side lengths as error
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Size

namespace Primitive

open Point

variable {β A B D : ℝ} {s : Finset Point}

theorem fixed (hb : 0 < B) (hd : 0 < D) (h : ∀ v ∈ s, In β A B D v)
    (hx : ∀ v ∈ s, ∀ w ∈ s, v.x = w.x) : (s.card:ℝ) ≤ 4*(B*D)+6 := by
  apply plane hb hd (fun v => v.y) (Point.residual β)
  · exact fun v hv => ⟨by exact_mod_cast (h v hv).ypos,(h v hv).yle,(h v hv).error⟩
  intro v hv w hw hn
  have h₁ := hx v hv w hw
  have he : Point.residual β v * w.y - Point.residual β w * v.y = ((w.z * v.y - v.z * w.y:ℤ):ℝ) := by
    unfold Point.residual Point.mul
    rw [h₁]
    push_cast
    ring
  have hl : 1 ≤ |w.z * v.y - v.z * w.y| :=
    Int.one_le_abs (sub_ne_zero.mpr fun he => hn ((h v hv).rigid (h w hw) h₁ he.symm))
  rw [he]
  exact_mod_cast hl

theorem restrict (hb : 0 < B) (hd : 0 < D) (h : ∀ v ∈ s, In β A B D v)
    {t : Finset ℕ} (ht : ∀ v ∈ s, v.x ∈ t) : (s.card:ℝ) ≤ t.card * (4*(B*D)+6) := by
  have he := sum_fiberwise_of_maps_to ht (fun _ => (1:ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at he
  rw [← he,← nsmul_eq_mul]
  apply sum_le_card_nsmul
  intro n _
  exact fixed hb hd (fun _ hv => h _ (mem_filter.mp hv).1)
    fun _ hv _ hw => (mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm

theorem horizontal (ha : 0 < A) (hb : 0 < B) (hd : 0 < D)
    (h : ∀ v ∈ s, In β A B D v) : (s.card:ℝ) ≤ 4*A*B*D+6*A := by
  have he (v) (hv : v ∈ s) : v.x ∈ segmentN ⌊A⌋₊ :=
    mem_Icc.mpr ⟨(h v hv).xpos,Nat.le_floor (h v hv).xle⟩
  have hs := restrict hb hd h he
  rw [segment_card] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_right (Nat.floor_le ha.le) (by positivity)).trans_eq
    (by ring))

theorem vertical (ha : 0 < A) (hb : 0 < B) (hd : 0 < D)
    (h : ∀ v ∈ s, In β A B D v) : (s.card:ℝ) ≤ 4*A*B*D+6*B := by
  have hh : ∀ v ∈ s.image swap, In β B A D v := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact (h w hw).swap
  rw [← card_image_of_injective s swap_injective]
  exact (horizontal hb ha hd hh).trans_eq (by ring)

end Primitive

end BeyondBox.Pairs
