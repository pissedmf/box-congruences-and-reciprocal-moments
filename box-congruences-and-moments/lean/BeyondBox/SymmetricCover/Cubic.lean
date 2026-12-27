module

public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# The ordered-root model of the sextic fibre
-/

@[expose] public section

noncomputable section

open Function
open scoped Classical

namespace BeyondBox.SymmetricCover

variable {K : Type*} [Field K]

/-- The two reduced branch factors. -/
def branchA (u v : K) := u ^ 2 - v ^ 2

def branchD (u v : K) := 4 * u ^ 2 - 31 * v ^ 2

def cubic (u v z : K) := z ^ 3 - branchA u v * z - v * branchA u v

theorem branch_relation (u v : K) : branchD u v = 4 * branchA u v - 27 * v ^ 2 := by
  unfold branchD branchA
  ring

theorem cubic_discriminant (u v : K) :
    -4 * (-branchA u v) ^ 3 - 27 * (-v * branchA u v) ^ 2 =
      branchA u v ^ 2 * branchD u v := by
  rw [branch_relation]
  ring

theorem cubic_homogeneous (u v z c : K) :
    cubic (c * u) (c * v) (c * z) = c ^ 3 * cubic u v z := by
  unfold cubic branchA
  ring

theorem at_infinity (u z : K) :
    cubic u 0 z = z * (z - u) * (z + u) := by
  unfold cubic branchA
  ring

theorem cubic_sign (u v z : K) : cubic (-u) v z = cubic u v z := by
  unfold cubic branchA
  ring

/-- Three ordered roots of the monic cubic at finite parameter, given by Vieta. -/
def Ordered (a : K) (r : K × K × K) : Prop :=
  r.1 + r.2.1 + r.2.2 = 0 ∧ r.1 * r.2.1 + r.1 * r.2.2 + r.2.1 * r.2.2 = -a ∧
    r.1 * r.2.1 * r.2.2 = a

theorem Ordered.factor {t r s w : K} (h : Ordered (branchA t 1) (r, s, w)) (z : K) :
    cubic t 1 z = (z - r) * (z - s) * (z - w) := by
  rcases h with ⟨h₁, h₂, h₃⟩
  unfold cubic
  linear_combination z ^ 2 * h₁ - z * h₂ + h₃

theorem Ordered.vandermonde {a r s w : K} (h : Ordered a (r, s, w)) :
    (r - s) ^ 2 * (r - w) ^ 2 * (s - w) ^ 2 = a ^ 2 * (4 * a - 27) := by
  rcases h with ⟨h₁, h₂, h₃⟩
  change r + s + w = 0 at h₁
  change r * s + r * w + s * w = -a at h₂
  change r * s * w = a at h₃
  have hr : r = -(s + w) := by linear_combination h₁
  have hA : a = s ^ 2 + s * w + w ^ 2 := by rw [hr] at h₂; linear_combination h₂
  calc
    _ = 4 * (s ^ 2 + s * w + w ^ 2) ^ 3 - 27 * (r * s * w) ^ 2 := by rw [hr]; ring
    _ = _ := by rw [← hA, h₃]; ring

def fibre (a x : K) : Prop :=
  x ≠ 0 ∧ x + 1 ≠ 0 ∧ (x ^ 2 + x + 1) ^ 3 = a * x ^ 2 * (x + 1) ^ 2

theorem affine_model {x t : K} (hx : x ≠ 0) (hx' : x + 1 ≠ 0) :
    fibre (branchA t 1) x ↔
    (t * x * (x + 1)) ^ 2 = (x ^ 2 + x + 1) ^ 3 + x ^ 2 * (x + 1) ^ 2 := by
  simp only [fibre, branchA, hx, hx', ne_eq, not_false_eq_true, true_and]
  constructor <;> intro h <;> linear_combination -h

def rootTriple (x : K) : K × K × K :=
  ((x ^ 2 + x + 1) / x, -(x ^ 2 + x + 1) / (x + 1),
    -(x ^ 2 + x + 1) / (x * (x + 1)))

theorem rootTriple_ordered {a x : K} (h : fibre a x) : Ordered a (rootTriple x) := by
  rcases h with ⟨hx, hx', he⟩
  unfold Ordered rootTriple
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · field_simp
    ring
  · field_simp
    linear_combination -he
  · field_simp
    linear_combination he

private theorem triple_data {a r s w : K} (ha : a ≠ 0) (h : Ordered a (r, s, w)) :
    s ≠ 0 ∧ w ≠ 0 ∧ s + w ≠ 0 ∧ r = -(s + w) ∧ s ^ 2 + s * w + w ^ 2 = a ∧
      -(s + w) * s * w = a := by
  rcases h with ⟨h₁, h₂, h₃⟩
  change r + s + w = 0 at h₁
  change r * s + r * w + s * w = -a at h₂
  change r * s * w = a at h₃
  have hr : r = -(s + w) := by linear_combination h₁
  rw [hr] at h₂ h₃
  have hn : -(s + w) * s * w ≠ 0 := by rw [h₃]; exact ha
  simp only [mul_ne_zero_iff, neg_ne_zero] at hn
  exact ⟨hn.1.2, hn.2, hn.1.1, hr, by linear_combination -h₂, h₃⟩

theorem quotient_fibre {a r s w : K} (ha : a ≠ 0) (h : Ordered a (r, s, w)) :
    fibre a (s / w) := by
  obtain ⟨hs, hw, hsw, -, hA, h₃⟩ := triple_data ha h
  have hx : s / w + 1 = (s + w) / w := by field_simp
  refine ⟨div_ne_zero hs hw, hx.symm ▸ div_ne_zero hsw hw, ?_⟩
  rw [hx, show (s / w) ^ 2 + s / w + 1 = a / w ^ 2 by rw [← hA]; field_simp]
  rw [← h₃]
  field_simp

theorem rootTriple_quotient {a r s w : K} (ha : a ≠ 0) (h : Ordered a (r, s, w)) :
    rootTriple (s / w) = (r, s, w) := by
  obtain ⟨hs, hw, hsw, hr, hA, h₃⟩ := triple_data ha h
  unfold rootTriple
  rw [show (s / w) ^ 2 + s / w + 1 = a / w ^ 2 by rw [← hA]; field_simp,
    show s / w + 1 = (s + w) / w by field_simp, ← h₃, hr]
  apply Prod.ext
  · dsimp only
    field_simp
  · apply Prod.ext <;> dsimp only <;> field_simp

/-- The inverse chart is the second ordered root divided by the third. -/
def chartEquiv (a : K) (ha : a ≠ 0) :
    {x // fibre a x} ≃ {r // Ordered a r} where
  toFun x := ⟨rootTriple x.1, rootTriple_ordered x.2⟩
  invFun r := ⟨r.1.2.1 / r.1.2.2, quotient_fibre ha r.2⟩
  left_inv x := by
    apply Subtype.ext
    obtain ⟨x, hx, hx', h⟩ := x
    have hn : x ^ 2 + x + 1 ≠ 0 := by
      have hp : (x ^ 2 + x + 1) ^ 3 ≠ 0 := by
        rw [h]
        exact mul_ne_zero (mul_ne_zero ha (pow_ne_zero _ hx)) (pow_ne_zero _ hx')
      exact fun e => hp (by rw [e]; norm_num)
    dsimp only [rootTriple]
    field_simp
    rw [show x * (x + 1) + 1 = x ^ 2 + x + 1 by ring, div_self hn]
  right_inv r := Subtype.ext (rootTriple_quotient ha r.2)

end BeyondBox.SymmetricCover
