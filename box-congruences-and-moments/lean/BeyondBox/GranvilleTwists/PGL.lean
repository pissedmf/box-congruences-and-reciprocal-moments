module

public import BeyondBox.GranvilleTwists.Pullback

/-!
# The projective representative and the square multiple condition
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.GranvilleTwists

/-- Equal projective directions differ by a nonzero scalar. -/
theorem proportional {u v w z : ℚ} (hu : u ≠ 0 ∨ v ≠ 0) (hw : w ≠ 0 ∨ z ≠ 0)
    (he : project u v = project w z) : ∃ r : ℚ, r ≠ 0 ∧ w = u*r ∧ z = v*r := by
  have h := (project_eq hu hw).mp he
  by_cases hv : v = 0
  · have hu' := hu.resolve_right (not_not.mpr hv)
    rw [hv,mul_zero] at h
    have hz := (mul_eq_zero.mp h).resolve_left hu'
    have hw' := hw.resolve_right (not_not.mpr hz)
    exact ⟨w/u,div_ne_zero hw' hu',(mul_div_cancel₀ _ hu').symm,by rw [hz,hv,zero_mul]⟩
  have hz : z ≠ 0 := by
    intro hz
    have hw' := hw.resolve_right (not_not.mpr hz)
    rw [hz,mul_zero] at h
    exact mul_ne_zero hw' hv h.symm
  refine ⟨z/v,div_ne_zero hz hv,?_,(mul_div_cancel₀ _ hv).symm⟩
  rw [← mul_div_assoc,eq_div_iff hv,h]

namespace Mobius

variable {M N : Mobius}

def scale (M : Mobius) (r : ℚ) (hr : r ≠ 0) : Mobius where
  a := M.a*r
  b := M.b*r
  c := M.c*r
  d := M.d*r
  det := by
    convert mul_ne_zero M.det (pow_ne_zero 2 hr) using 1
    ring

theorem first_scale (M : Mobius) (r : ℚ) (hr : r ≠ 0) (u v : ℚ) :
    (M.scale r hr).first u v = M.first u v * r := by
  simp only [scale,first]
  ring

theorem second_scale (M : Mobius) (r : ℚ) (hr : r ≠ 0) (u v : ℚ) :
    (M.scale r hr).second u v = M.second u v * r := by
  simp only [scale,second]
  ring

theorem act_scale (M : Mobius) (r : ℚ) (hr : r ≠ 0) :
    (M.scale r hr).act = M.act := by
  funext x
  rw [act,act,project_eq ((M.scale r hr).nonzero (nonsingular x)) (M.nonzero (nonsingular x)),
    first_scale,second_scale]
  ring

private theorem entries (ha : M.a = N.a) (hb : M.b = N.b)
    (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M
  cases N
  simp_all

/-- Two representatives of a projective transformation agree up to
scalar. The images of infinity, zero and one suffice. -/
theorem scale_of_act (h : M.act = N.act) : ∃ r : ℚ, ∃ hr : r ≠ 0, N = M.scale r hr := by
  obtain ⟨r,hr,ha,hc⟩ := proportional (M.nonzero (nonsingular none))
    (N.nonzero (nonsingular none)) (congrFun h none)
  obtain ⟨s,-,hb,hd⟩ := proportional (M.nonzero (nonsingular (some 0)))
    (N.nonzero (nonsingular (some 0))) (congrFun h (some 0))
  simp only [num,den,first,second,mul_one,mul_zero,add_zero,zero_add] at ha hb hc hd
  have he := (M.agree N (some 1)).mp (congrFun h (some 1))
  rw [ha,hb,hc,hd] at he
  simp only [num,den,one_pow,mul_one] at he
  have ht : (M.a*M.d-M.b*M.c)*(s-r) = 0 := by linarith only [he]
  have hsr := sub_eq_zero.mp ((mul_eq_zero.mp ht).resolve_left M.det)
  subst s
  exact ⟨r,hr,entries ha hb hc hd⟩

end Mobius

variable {f : ℤ[X]} {k : ℕ} {M N : Mobius}

theorem Scales.transfer (hn : f.natDegree ≤ 2*k)
    (h : Scales f (2*k) M) (he : M.act = N.act) : Scales f (2*k) N := by
  obtain ⟨r,hr,rfl⟩ := Mobius.scale_of_act he
  obtain ⟨c,hc,h⟩ := h
  have hd : (rationalForm f).natDegree ≤ 2*k :=
    (natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ)) f).le.trans hn
  refine ⟨c*r^k,mul_ne_zero hc (pow_ne_zero _ hr),fun u v ↦ ?_⟩
  rw [Mobius.first_scale,Mobius.second_scale,homogeneous_scale hd,h,mul_pow,← pow_mul,
    mul_comm k 2,mul_assoc]

theorem scales_iff (hn : f.natDegree ≤ 2*k) (he : M.act = N.act) :
    Scales f (2*k) M ↔ Scales f (2*k) N :=
  ⟨fun h ↦ h.transfer hn he,fun h ↦ h.transfer hn he.symm⟩

end BeyondBox.GranvilleTwists
