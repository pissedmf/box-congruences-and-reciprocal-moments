module

public import BeyondBox.SparseSieve.Shape

/-!
# One change of coordinates and one target integer across the grid
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open MultiplierMoment

variable {α L s : ℝ} {j k : ℤ} {u v : ℕ} {r b : ℚ}

/-- The same integer pair `(w,k)` can be tested on the entire grid using
one change of coordinates supplied by the two convergents. -/
theorem common_coordinates_identity (h : Basis α L r b) (w k : ℤ) :
    ∃ X Y : ℤ, w = r.den*X + b.den*Y ∧ k = r.num*X + b.num*Y ∧
      ∀ v : Point, numer r.num b.num v * w - form r.den b.den v * k =
        det r.den b.den r.num b.num * (v.2*X - v.1*Y) := by
  let Δ := det r.den b.den r.num b.num
  have hΔ : Δ^2 = 1 := link_det h.link
  let X := Δ * (b.num*w - b.den*k)
  let Y := Δ * (r.den*k - r.num*w)
  have hw : w = r.den*X + b.den*Y := by
    unfold X Y
    unfold Δ det at *
    linear_combination -w * hΔ
  have hk : k = r.num*X + b.num*Y := by
    unfold X Y
    unfold Δ det at *
    linear_combination -k * hΔ
  refine ⟨X,Y,hw,hk,?_⟩
  intro v
  rw [hw,hk,numer,form,det]
  push_cast
  ring

/-- The coordinates in the common integral basis are unique. -/
theorem coordinates_unique (h : Basis α L r b) {X Y U V : ℤ}
    (hw : (r.den:ℤ)*X + b.den*Y = r.den*U + b.den*V)
    (hk : r.num*X + b.num*Y = r.num*U + b.num*V) : X = U ∧ Y = V := by
  have hd := link_det h.link
  have hn : det r.den b.den r.num b.num ≠ 0 := by
    intro hz
    rw [hz] at hd
    norm_num at hd
  constructor
  · apply mul_left_cancel₀ hn
    unfold det
    linear_combination b.num*hw - b.den*hk
  · apply mul_left_cancel₀ hn
    unfold det
    linear_combination r.den*hk - r.num*hw

/-- Width of the exceptional boundary, in the original phase variable. -/
def padding (L : ℝ) := (16:ℝ)/(mag L 22 * reserve L^2)

/-- A single integer k witnesses membership for every point of the
square as long as the irrational phase is inside both boundary margins. -/
theorem shared_target (h : Basis α L r b) (hj : j ∈ multipliers)
    (hu : (u:ℝ) ≤ 2*mag L 20) (hv : (v:ℝ) ≤ 2*mag L 20)
    (hl : padding L < (j:ℝ)*α*(u*v:ℕ)-k)
    (hh : (j:ℝ)*α*(u*v:ℕ)-k + padding L ≤ threshold L s) :
    ∃ X Y : ℤ, (j:ℤ)*(u*v:ℕ) = r.den*X + b.den*Y ∧ k = r.num*X+b.num*Y ∧
      ∀ p ∈ grid (mag L 8.9),
        let Q := form r.den b.den p
        let A := numer r.num b.num p
        let t := det r.den b.den r.num b.num * (p.2*X-p.1*Y)
        j*A*(u*v:ℕ) - Q*k = t ∧ t ∈ initial (cutoff L s Q) := by
  obtain ⟨X,Y,h₁,h₂,he⟩ := common_coordinates_identity h (j*(u*v:ℕ)) k
  refine ⟨X,Y,h₁,h₂,?_⟩
  intro p hp
  let Q := form r.den b.den p
  let A := numer r.num b.num p
  let t := det r.den b.den r.num b.num * (p.2*X-p.1*Y)
  have heq : j*A*(u*v:ℕ) - Q*k = t := by
    rw [show t = _ from (he p).symm]
    unfold Q A
    ring
  refine ⟨heq,?_⟩
  have hq : 0 < (Q:ℝ) := Nat.cast_pos.mpr (form_pos (mag_pos _ _).le hp r.den_pos)
  have he' : (t:ℝ) = (j*A:ℤ)*(u*v:ℕ)-(Q:ℝ)*k := by
    simpa only [Int.cast_sub,Int.cast_mul,Int.cast_natCast] using
      (congrArg (fun n : ℤ => (n:ℝ)) heq.symm)
  have hd := h.phase_change p (multiplier_bound hj) hu hv
  change |(j:ℝ)*α*(u*v:ℕ)*Q - (j*A:ℤ)*(u*v:ℕ)| ≤ edgeWidth L Q at hd
  rw [show edgeWidth L Q = padding L * Q by unfold edgeWidth padding; ring] at hd
  have hd' := abs_le.mp hd
  have hpos : 0 < (t:ℝ) := by
    linarith only [he',hd',mul_lt_mul_of_pos_right hl hq]
  have htop : (t:ℝ) ≤ threshold L s * Q := by
    linarith only [he',hd',mul_le_mul_of_nonneg_right hh hq.le]
  have ht : 0 < t := by exact_mod_cast hpos
  have he₁ : (t.toNat:ℝ) = t := by rw [← Int.cast_natCast,Int.toNat_of_nonneg ht.le]
  have he₂ : t.toNat ≤ cutoff L s Q := Nat.le_floor (he₁.trans_le htop)
  change t ∈ initial (cutoff L s Q)
  rw [mem_initial]
  omega

end BeyondBox.SparseSieve
