module

public import BeyondBox.GranvilleTwists.Plane

/-!
# Determining linear components by active integral pairs
-/

@[expose] public section

noncomputable section

open MvPolynomial Finset
open scoped Classical

namespace BeyondBox.GranvilleTwists

namespace Plane

variable {f : Polynomial ℤ} {m l : ℕ}

/-- Two distinct points with both values of the polynomial nonzero
determine a rational affine line. Components parallel to either axis
are excluded by evaluating at a complex root. -/
theorem two_points {Q : Poly} (hQ : Q.totalDegree = 1)
    (hd : Q ∣ equation f m l) {z w : IPair f}
    (hz : eval (coord z) Q = 0) (hw : eval (coord w) Q = 0)
    (hne : z ≠ w) (hm : 0 < m) (hl : 0 < l) {r : ℂ}
    (hr : (complexForm f).eval r = 0) : OnLine f m l z.1.val z.2.val := by
  let α := (w.1.val:ℚ) - z.1.val
  let β := (w.2.val:ℚ) - z.2.val
  have hline (t : ℂ) :
      (l:ℂ)^2*(complexForm f).eval (z.1.val + t*(α:ℂ)) =
      (m:ℂ)^2*(complexForm f).eval (z.2.val + t*(β:ℂ)) := by
    unfold α β
    push_cast
    exact line_identity hQ hd hz hw t
  have hα : (α:ℂ) ≠ 0 := by
    intro ha
    have hb : (β:ℂ) ≠ 0 := by
      intro hb
      apply hne
      apply Prod.ext
      · apply Subtype.ext
        have ha' : α = 0 := by exact_mod_cast ha
        exact_mod_cast (sub_eq_zero.mp ha').symm
      · apply Subtype.ext
        have hb' : β = 0 := by exact_mod_cast hb
        exact_mod_cast (sub_eq_zero.mp hb').symm
    have he := hline ((r - z.2.val)/(β:ℂ))
    rw [ha,mul_zero,add_zero,div_mul_cancel₀ _ hb,
      show (z.2.val:ℂ)+(r-z.2.val)=r by ring,hr,mul_zero] at he
    exact mul_ne_zero (by positivity) (nonroot z.1) he
  have hβ : β ≠ 0 := by
    intro hb
    have he := hline ((r - z.1.val)/(α:ℂ))
    rw [hb,Rat.cast_zero,mul_zero,add_zero,div_mul_cancel₀ _ hα,
      show (z.1.val:ℂ)+(r-z.1.val)=r by ring,hr,mul_zero] at he
    exact mul_ne_zero (by positivity) (nonroot z.2) he.symm
  have ha : α ≠ 0 := by exact_mod_cast hα
  let a := β/α
  let b := (z.2.val:ℚ) - a*z.1.val
  refine ⟨a,b,div_ne_zero hβ ha,by unfold b; ring,?_⟩
  intro q
  have he := hline ((q-z.1.val)/(α:ℂ))
  rw [div_mul_cancel₀ _ hα,show (z.1.val:ℂ)+(q-z.1.val)=q by ring] at he
  have harg : (z.2.val:ℂ) + (q-z.1.val)/(α:ℂ)*(β:ℂ) = (a:ℂ)*q+b := by
    unfold b a
    push_cast
    field_simp
    ring
  rw [harg] at he
  exact he

end Plane

end BeyondBox.GranvilleTwists
