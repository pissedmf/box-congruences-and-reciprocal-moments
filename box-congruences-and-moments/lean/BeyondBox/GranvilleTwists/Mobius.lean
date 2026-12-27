module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Projective transformations and their finite coincidence sets
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.GranvilleTwists

/-- Projective coordinates with a single added point at infinity. -/
def project (u v : ℚ) : Option ℚ := if v = 0 then none else some (u/v)

def num : Option ℚ → ℚ
  | none => 1
  | some x => x

def den : Option ℚ → ℚ
  | none => 0
  | some _ => 1

theorem project_num_den (x : Option ℚ) : project (num x) (den x) = x := by
  cases x <;> simp [project, num, den]

theorem nonsingular (x : Option ℚ) : num x ≠ 0 ∨ den x ≠ 0 := by
  cases x <;> simp [num, den]

theorem project_eq {u v w t : ℚ} (hu : u ≠ 0 ∨ v ≠ 0) (hw : w ≠ 0 ∨ t ≠ 0) :
    project u v = project w t ↔ u*t = w*v := by
  by_cases hv : v = 0
  · have hu' := hu.resolve_right (not_not.mpr hv)
    by_cases ht : t = 0 <;> simp [project, hv, ht, hu']
  · by_cases ht : t = 0
    · have hw' := hw.resolve_right (not_not.mpr ht)
      simp [project, hv, ht, Ne.symm (mul_ne_zero hw' hv)]
    · simp only [project, ite_eq_right hv, ite_eq_right ht, Option.some.injEq, div_eq_div_iff hv ht]

/-- A representative before quotienting by rational scalars. -/
structure Mobius where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ
  det : a*d - b*c ≠ 0

namespace Mobius

def first (M : Mobius) (u v : ℚ) := M.a*u + M.b*v
def second (M : Mobius) (u v : ℚ) := M.c*u + M.d*v

def act (M : Mobius) (x : Option ℚ) : Option ℚ :=
  project (M.first (num x) (den x)) (M.second (num x) (den x))

theorem nonzero (M : Mobius) {u v : ℚ} (h : u ≠ 0 ∨ v ≠ 0) :
    M.first u v ≠ 0 ∨ M.second u v ≠ 0 := by
  by_contra! hzero
  obtain ⟨h₁, h₂⟩ := hzero
  unfold first at h₁
  unfold second at h₂
  rcases h with h | h
  · have : (M.a*M.d - M.b*M.c) * u = 0 := by
      linarith only [congrArg (· * M.d) h₁, congrArg (· * M.b) h₂]
    exact mul_ne_zero M.det h this
  · have : (M.a*M.d - M.b*M.c) * v = 0 := by
      linarith only [congrArg (· * M.c) h₁, congrArg (· * M.a) h₂]
    exact mul_ne_zero M.det h this

theorem agree (M N : Mobius) (x : Option ℚ) :
    M.act x = N.act x ↔
      (M.a*N.c - N.a*M.c)*num x^2 +
      (M.a*N.d + M.b*N.c - N.a*M.d - N.b*M.c)*num x*den x +
      (M.b*N.d - N.b*M.d)*den x^2 = 0 := by
  rw [act, act, project_eq (M.nonzero (nonsingular x)) (N.nonzero (nonsingular x))]
  unfold first second
  constructor <;> intro h <;> linarith only [h]

private theorem quadratic_zero {a b c x y z : ℚ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : a*x^2 + b*x + c = 0) (hy : a*y^2 + b*y + c = 0)
    (hz : a*z^2 + b*z + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have h₁ : a*(x+y)+b = 0 :=
    (mul_eq_zero.mp (show (x-y)*(a*(x+y)+b) = 0 by linarith only [hx, hy])).resolve_left
      (sub_ne_zero.mpr hxy)
  have h₂ : a*(x+z)+b = 0 :=
    (mul_eq_zero.mp (show (x-z)*(a*(x+z)+b) = 0 by linarith only [hx, hz])).resolve_left
      (sub_ne_zero.mpr hxz)
  have ha : a = 0 :=
    (mul_eq_zero.mp (show (y-z)*a = 0 by linarith only [h₁, h₂])).resolve_left
      (sub_ne_zero.mpr hyz)
  have hb : b = 0 := by simpa [ha] using h₁
  exact ⟨ha, hb, by simpa [ha,hb] using hx⟩

theorem determined (M N : Mobius) {x y z : ℚ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : M.act (some x) = N.act (some x)) (hy : M.act (some y) = N.act (some y))
    (hz : M.act (some z) = N.act (some z)) : M.act = N.act := by
  simp only [agree, num, den, one_pow, mul_one] at hx hy hz
  obtain ⟨ha,hb,hc⟩ := quadratic_zero hxy hxz hyz hx hy hz
  funext w
  simp [agree, ha,hb,hc]

end Mobius

theorem three_points {s : Set ℚ} (hs : s.Infinite) :
    ∃ x ∈ s, ∃ y ∈ s, ∃ z ∈ s, x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  obtain ⟨x, hx⟩ := hs.nonempty
  obtain ⟨y, hy, hyx⟩ := hs.exists_notMem_finset {x}
  obtain ⟨z, hz, hzx⟩ := hs.exists_notMem_finset {x, y}
  simp only [mem_insert, mem_singleton, not_or] at hyx hzx
  exact ⟨x, hx, y, hy, z, hz, Ne.symm hyx, Ne.symm hzx.1, Ne.symm hzx.2⟩

theorem Mobius.finite_agreement (M N : Mobius) (hne : M.act ≠ N.act) :
    {x | M.act x = N.act x}.Finite := by
  have hs : {q | M.act (some q) = N.act (some q)}.Finite := by
    by_contra h
    obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := three_points h
    exact hne (M.determined N hxy hxz hyz hx hy hz)
  refine ((hs.image some).insert none).subset ?_
  rintro (_ | q) hq
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨q, hq, rfl⟩

end BeyondBox.GranvilleTwists
