module

public import BeyondBox.Primitive.Count

/-!
# Transferring a prime identifies one of two possible preimages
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

variable {p : ℕ} {v w : Point} {P : ℝ} {S : Finset ℕ}

def move (p : ℕ) (v : Point) : Point := ⟨v.x/p,p*v.y,v.z⟩

theorem move_mul (h : p ∣ v.x) : (move p v).mul = v.mul := by
  change v.x/p*(p*v.y) = v.x*v.y
  rw [← mul_assoc,Nat.div_mul_cancel h]

theorem move_in (h : In β A B D v) (hp : p ∣ v.x) (hP : 0 < P)
    (hl : P ≤ p) (hu : (p:ℝ) ≤ 3*P) : In β (A/P) (3*P*B) D (move p v) := by
  have hz : 0 < (p:ℝ) := hP.trans_le hl
  have hi : 0 < p := by exact_mod_cast hz
  refine ⟨Nat.div_pos (Nat.le_of_dvd h.xpos hp) hi,Nat.mul_pos hi h.ypos,?_,?_,?_,?_⟩
  · rw [le_div_iff₀ hP]
    have he : ((v.x/p:ℕ):ℝ)*p = v.x := by exact_mod_cast Nat.div_mul_cancel hp
    exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (v.x/p))).trans (he.le.trans h.xle)
  · change ((p*v.y:ℕ):ℝ) ≤ _
    rw [Nat.cast_mul]
    exact mul_le_mul hu h.yle (Nat.cast_nonneg _) (by positivity)
  · rw [Point.residual,move_mul hp]; exact h.error
  · rw [move_mul hp]; exact h.primitive

theorem reverse (h : p ∣ v.x) (hp : 0 < p) :
    (move p (move p v).swap).swap = v := by
  cases v
  simp only [move,swap,Nat.mul_div_cancel_left _ hp,Nat.mul_div_cancel' h]

theorem group_left (ha : 0 < A) (hb : 0 < B) (hd : 0 < D) (h : ∀ v ∈ s, In β A B D v)
    (f : ℕ → ℕ) (hP : 0 < P) (hl : ∀ v ∈ s, P ≤ f v.mul)
    (hu : ∀ v ∈ s, (f v.mul:ℝ) ≤ 3*P) (hx : ∀ v ∈ s, f v.mul ∣ v.x) :
    (s.card:ℝ) ≤ 12*A*B*D+6*(A/P) := by
  let g (v : Point) := move (f v.mul) v
  have hinj : Set.InjOn g ↑s := by
    intro v hv w hw he
    have ht : v.mul = w.mul :=
      (move_mul (hx _ hv)).symm.trans ((congrArg Point.mul he).trans (move_mul (hx _ hw)))
    have hm := congrArg (fun x : Point => (move (f v.mul) x.swap).swap) he
    have h₁ : 0 < (f v.mul:ℝ) := hP.trans_le (hl _ hv)
    have h₂ : 0 < (f w.mul:ℝ) := hP.trans_le (hl _ hw)
    change (move _ (move _ v).swap).swap = (move _ (move _ w).swap).swap at hm
    rw [reverse (hx _ hv) (by exact_mod_cast h₁),ht,
      reverse (hx _ hw) (by exact_mod_cast h₂)] at hm
    exact hm
  have hh : ∀ v ∈ s.image g, In β (A/P) (3*P*B) D v := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact move_in (h _ hw) (hx _ hw) hP (hl _ hw) (hu _ hw)
  rw [← card_image_of_injOn hinj]
  refine (horizontal (by positivity) (by positivity) hd hh).trans_eq ?_
  field_simp
  ring

end Primitive

end BeyondBox.Pairs
