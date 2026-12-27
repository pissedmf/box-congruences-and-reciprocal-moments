module

public import BeyondBox.GranvilleTwists.Arguments
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Fintype.Pigeonhole

/-!
# Rational affine lines in the integral coincidence curve
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.GranvilleTwists

/-- A rational affine map preserving a finite set with at least two
members is the identity or a reflection. A repeat of a pair of iterates
suffices, even without constructing a permutation group. -/
theorem affine_sign {R : Finset ℂ} (hR : 1 < R.card) {a b : ℚ} (ha : a ≠ 0)
    (hm : ∀ z ∈ R, (a:ℂ) * z + b ∈ R) :
    (a = 1 ∨ a = -1) ∧ (a = 1 → b = 0) := by
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.mp hR
  let φ : ↥R → ↥R := fun z ↦ ⟨(a:ℂ) * z.val + b, hm z.val z.property⟩
  let u (k : ℕ) : ↥R := φ^[k] ⟨x, hx⟩
  let v (k : ℕ) : ↥R := φ^[k] ⟨y, hy⟩
  have hu (k : ℕ) : (u (k + 1)).val = (a:ℂ) * (u k).val + b := by
    unfold u
    rw [Function.iterate_succ_apply']
  have hv (k : ℕ) : (v (k + 1)).val = (a:ℂ) * (v k).val + b := by
    unfold v
    rw [Function.iterate_succ_apply']
  have hdif (k : ℕ) : (u k).val - (v k).val = (a:ℂ)^k * (x - y) := by
    induction k with
    | zero => simp [u, v]
    | succ k ih => rw [hu, hv, add_sub_add_right_eq_sub, ← mul_sub, ih, pow_succ', mul_assoc]
  obtain ⟨m, n, hmn, eq⟩ := Finite.exists_ne_map_eq_of_infinite fun k ↦ (u k, v k)
  have heu : u m = u n := congrArg Prod.fst eq
  have hev : v m = v n := congrArg Prod.snd eq
  have hp : (a:ℂ)^m = (a:ℂ)^n := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hxy)
    rw [← hdif, ← hdif, heu, hev]
  have hp' : a^m = a^n := by
    apply Rat.cast_injective (α := ℂ)
    exact (map_pow (Rat.castHom ℂ) a m).trans (hp.trans (map_pow (Rat.castHom ℂ) a n).symm)
  have hq : (a^2)^m = (a^2)^n := by
    rw [← pow_mul, ← pow_mul, mul_comm 2 m, mul_comm 2 n, pow_mul, pow_mul, hp']
  have hsq : a^2 = (1:ℚ)^2 := by
    rw [one_pow]
    by_contra h
    rcases lt_or_gt_of_ne h with h | h
    · exact hmn ((pow_right_strictAnti₀ (sq_pos_of_ne_zero ha) h).injective hq)
    · exact hmn ((pow_right_strictMono₀ h).injective hq)
  refine ⟨sq_eq_sq_iff_eq_or_eq_neg.mp hsq, fun h ↦ ?_⟩
  have hu' (k : ℕ) : (u k).val = x + (k:ℂ) * b := by
    induction k with
    | zero => simp [u]
    | succ k ih =>
      rw [hu, ih, h]
      push_cast
      ring
  have hmul : (m:ℂ) * b = (n:ℂ) * b :=
    add_left_cancel (a := x) (by rw [← hu', ← hu', heu])
  by_contra hb
  exact hmn (by exact_mod_cast mul_right_cancel₀ (by exact_mod_cast hb : (b:ℂ) ≠ 0) hmul)

abbrev complexForm (f : ℤ[X]) : ℂ[X] := f.map (Int.castRingHom ℂ)

/-- An affine component is specified by its rational slope and intercept
and the identity on all geometric points of the line. -/
def OnLine (f : ℤ[X]) (m l : ℕ) (x y : ℤ) : Prop :=
  ∃ a b : ℚ, a ≠ 0 ∧ (y:ℚ) = a * x + b ∧ ∀ z : ℂ,
    (l:ℂ)^2 * (complexForm f).eval z =
      (m:ℂ)^2 * (complexForm f).eval ((a:ℂ) * z + b)

/-- Every such line carrying this integer pair gives an actual integral
symmetry. Subtracting the identity at the two ends of an involution
eliminates the ratio of square parts. -/
theorem OnLine.symmetry {f : ℤ[X]} (hf : 1 < (complexForm f).roots.toFinset.card)
    {m l : ℕ} (hm : 0 < m) {x y : ℤ} (h : OnLine f m l x y) :
    ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (∀ z, f.eval (s * z + t) = f.eval z) ∧ s * x + t = y := by
  obtain ⟨a, b, ha, hxy, hline⟩ := h
  have hmap : ∀ z ∈ (complexForm f).roots.toFinset, (a:ℂ) * z + b ∈
      (complexForm f).roots.toFinset := by
    intro z hz
    obtain ⟨hne, hroot⟩ := mem_roots'.mp (Multiset.mem_toFinset.mp hz)
    refine Multiset.mem_toFinset.mpr (mem_roots'.mpr ⟨hne, ?_⟩)
    change (complexForm f).eval z = 0 at hroot
    have he := hline z
    rw [hroot, mul_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (by positivity)
  obtain ⟨hs, hb⟩ := affine_sign hf ha hmap
  obtain ⟨s, hs, he⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (s:ℚ) = a := by
    rcases hs with h | h
    · exact ⟨1, Or.inl rfl, by simp [h]⟩
    · exact ⟨-1, Or.inr rfl, by simp [h]⟩
  let t := y - s*x
  have ht : (t:ℚ) = b := by unfold t; push_cast; rw [hxy, he]; ring
  have ht₀ (h : s = 1) : t = 0 := by
    exact_mod_cast ht.trans (hb (by simpa [h] using he.symm))
  have hi (z : ℤ) : s * (s * z + t) + t = z := by
    rcases hs with h | h
    · simp [h, ht₀ h]
    · rw [h]; ring
  have hev (z : ℤ) : (complexForm f).eval (z:ℂ) = ((f.eval z : ℤ) : ℂ) :=
    eval_map_apply (Int.castRingHom ℂ) z
  have hz (z : ℤ) : (l:ℤ)^2 * f.eval z = (m:ℤ)^2 * f.eval (s*z + t) := by
    have h' := hline z
    have harg : (a:ℂ) * (z:ℂ) + b = ((s*z + t:ℤ):ℂ) := by
      rw [← he, ← ht]
      push_cast
      rfl
    rw [harg, hev, hev] at h'
    exact_mod_cast h'
  refine ⟨s, t, hs, fun z ↦ ?_, by unfold t; ring⟩
  have h' := hz (s*z + t)
  rw [hi] at h'
  have hpos : 0 < (l:ℤ)^2 + (m:ℤ)^2 := by positivity
  apply mul_left_cancel₀ hpos.ne'
  linarith only [hz z, h']

end BeyondBox.GranvilleTwists
