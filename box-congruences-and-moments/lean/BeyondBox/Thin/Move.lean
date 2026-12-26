module

public import BeyondBox.Thin.Harmonic

/-!
# Applying the sieve after moving a prime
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

theorem sifted (m : Mertens) (h : Depth U V n) (hu : U ≤ W) (hv : W ≤ V)
    (ha : exp ((n+1)*V) ≤ A) (hb : 0 < B) (hd : 0 < Δ)
    (hs : ∀ v ∈ s, In β A B Δ v)
    (hp : ∀ v ∈ s, ¬ present (segment U W) v.mul) :
    (s.card:ℝ) ≤ A*(cost*(U/W))*(4*(B*Δ)+6) := by
  let t := avoid (segmentN ⌊A⌋₊) (segment U W) 1
  have ht (v) (hv : v ∈ s) : v.x ∈ t := by
    refine mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨(hs _ hv).xpos,Nat.le_floor (hs _ hv).xle⟩,one_dvd _⟩,?_⟩
    intro p h₁ h₂
    rw [Nat.div_one] at h₂
    exact hp v hv ⟨p,h₁,dvd_mul_of_dvd_left h₂ _⟩
  exact (restrict hb hd hs ht).trans (mul_le_mul_of_nonneg_right
    (counts m h hu hv ha) (by positivity))

theorem moved (m : Mertens) (d : Depth U V n) (hw : U ≤ W) (hv : W ≤ V)
    (ha : exp ((n+2)*V) ≤ A) (hb : 0 < B) (hd : 0 < Δ)
    (h : ∀ v ∈ s, In β A B Δ v)
    (f : ℕ → ℕ) (hP : P = exp W) (hl : ∀ v ∈ s, P ≤ f v.mul)
    (hu : ∀ v ∈ s, (f v.mul:ℝ) ≤ 3*P) (hx : ∀ v ∈ s, f v.mul ∣ v.x)
    (hs : ∀ v ∈ s, ¬ present (segment U W) v.mul) :
    (s.card:ℝ) ≤ cost * (U/W) * (12*A*B*Δ+6*(A/P)) := by
  have ep : 0 < P := hP.symm ▸ exp_pos _
  let g (v : Point) := move (f v.mul) v
  have hinj : Set.InjOn g ↑s := by
    intro v hv w hw he
    have ht : v.mul = w.mul :=
      (move_mul (hx _ hv)).symm.trans ((congrArg Point.mul he).trans (move_mul (hx _ hw)))
    have hm := congrArg (fun x : Point => (move (f v.mul) x.swap).swap) he
    have h₁ : 0 < (f v.mul:ℝ) := ep.trans_le (hl _ hv)
    have h₂ : 0 < (f w.mul:ℝ) := ep.trans_le (hl _ hw)
    change (move _ (move _ v).swap).swap = (move _ (move _ w).swap).swap at hm
    rw [reverse (hx _ hv) (by exact_mod_cast h₁),ht,
      reverse (hx _ hw) (by exact_mod_cast h₂)] at hm
    exact hm
  have hh : ∀ v ∈ s.image g, In β (A/P) (3*P*B) Δ v := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    exact move_in (h _ hw) (hx _ hw) ep (hl _ hw) (hu _ hw)
  rw [← card_image_of_injOn hinj]
  have he : exp (((n:ℝ)+1)*V) ≤ A/P := by
    rw [le_div_iff₀ ep,hP,← exp_add]
    exact (exp_le_exp.mpr (by linarith)).trans ha
  refine (sifted m d hw hv he (by positivity) hd hh ?_).trans_eq ?_
  · intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    unfold g
    rw [move_mul (hx _ hw)]
    exact hs _ hw
  field_simp
  ring

end Thin

end BeyondBox.Pairs
