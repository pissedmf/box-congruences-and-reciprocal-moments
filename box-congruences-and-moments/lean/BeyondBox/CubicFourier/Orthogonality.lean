module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import BeyondBox.SquareAlgebra.Reduction
public import BeyondBox.CubicFourier.Loss
public import Mathlib.Tactic.LinearCombination
public import BeyondBox.Icosahedron.Quintic

/-!
# The square-zero phase and exact two-dimensional orthogonality
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open SquareAlgebra

abbrev Plane (p : ℕ) := ZMod p × ZMod p

variable {p : ℕ}

def pairing (a b : Plane p) : ZMod p := a.1 * b.1 + a.2 * b.2

def red (x : Plane (p ^ 2)) : Plane p := (reduce p x.1, reduce p x.2)

variable [Fact p.Prime]

def baseLift (x : Plane p) : Plane (p ^ 2) := (x.1.val, x.2.val)

def displace (x : Plane (p ^ 2)) (z : Plane p) : Plane (p ^ 2) :=
  (x.1 + SquareAlgebra.step p z.1, x.2 + SquareAlgebra.step p z.2)

@[simp] theorem red_displace (x : Plane (p ^ 2)) (z : Plane p) :
    red (displace x z) = red x := by
  simp [red, displace]

@[simp] theorem red_baseLift (x : Plane p) : red (baseLift x) = x := by
  simp [red, baseLift]

theorem pairing_displace (x ℓ : Plane (p ^ 2)) (z : Plane p) :
    pairing (displace x z) ℓ = pairing x ℓ + SquareAlgebra.step p (pairing z (red ℓ)) := by
  simp only [displace, pairing, red, add_mul, step_mul, map_add]
  ring

def splitPlane (p : ℕ) [Fact p.Prime] : Plane p × Plane p ≃ Plane (p ^ 2) :=
  Equiv.ofBijective (fun x => displace (baseLift x.1) x.2) (by
    constructor
    · rintro ⟨x,z⟩ ⟨y,w⟩ h
      have hxy : x = y := by simpa using congrArg red h
      subst y
      have h₁ := (step_injective p) (add_left_cancel (congrArg Prod.fst h))
      have h₂ := (step_injective p) (add_left_cancel (congrArg Prod.snd h))
      exact Prod.ext rfl (Prod.ext h₁ h₂)
    · intro x
      obtain ⟨a,ha⟩ := exists_add_step (x := x.1) (reduce_val (reduce p x.1)).symm
      obtain ⟨b,hb⟩ := exists_add_step (x := x.2) (reduce_val (reduce p x.2)).symm
      exact ⟨(red x, (a,b)), Prod.ext ha hb⟩)

def fibreChar (p : ℕ) [Fact p.Prime] : AddChar (ZMod p) ℂ where
  toFun z := ZMod.stdAddChar (SquareAlgebra.step p z)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by rw [map_add, AddChar.map_add_eq_mul]

theorem primitive_fibre (p : ℕ) [Fact p.Prime] : (fibreChar p).IsPrimitive := by
  apply AddChar.zmod_char_primitive_of_eq_one_only_at_zero
  intro a ha
  rw [← (fibreChar p).map_zero_eq_one] at ha
  exact step_injective p (ZMod.injective_stdAddChar ha)

theorem orthogonal (a b : Plane p) :
    (∑ z : Plane p, ZMod.stdAddChar (SquareAlgebra.step p (pairing z (a - b)))) =
      if a = b then (p : ℂ) ^ 2 else 0 := by
  change (∑ z : ZMod p × ZMod p, fibreChar p (pairing z (a - b))) = _
  rw [Fintype.sum_prod_type]
  simp only [pairing, Prod.fst_sub, Prod.snd_sub, AddChar.map_add_eq_mul]
  simp_rw [← mul_sum, ← sum_mul]
  rw [AddChar.sum_mulShift _ (primitive_fibre p), AddChar.sum_mulShift _ (primitive_fibre p)]
  simp only [ZMod.card, sub_eq_zero, Prod.ext_iff]
  split_ifs <;> simp_all [sq]

end BeyondBox.CubicFourier

namespace BeyondBox.CubicFourier

open SquareAlgebra

variable {p : ℕ} [Fact p.Prime] {I J : Type*}

def coeff (K : Plane (p ^ 2) → ℂ) (ℓ : Plane (p ^ 2)) : ℂ :=
  ∑ x, K x * ZMod.stdAddChar (pairing x ℓ)

/-- Data of the sheets over the reduced plane. The target is minus the phase gradient. -/
structure Packet (p : ℕ) (I : Type*) where
  roots : Plane p → Finset I
  phase : Plane p → I → ZMod (p ^ 2)
  target : Plane p → I → Plane p

namespace Packet

def points (P : Packet p I) : Finset (Σ _ : Plane p, I) := univ.sigma P.roots

def realizes (P : Packet p I) (K : Plane (p ^ 2) → ℂ) : Prop :=
  ∀ x z, K (displace (baseLift x) z) = ∑ i ∈ P.roots x,
    ZMod.stdAddChar (P.phase x i - SquareAlgebra.step p (pairing z (P.target x i)))

theorem single (x : Plane p) (ℓ : Plane (p ^ 2)) (c : ZMod (p ^ 2)) (t : Plane p) :
    (∑ z : Plane p, ZMod.stdAddChar (c - SquareAlgebra.step p (pairing z t)) *
        ZMod.stdAddChar (pairing (displace (baseLift x) z) ℓ)) =
      ZMod.stdAddChar (c + pairing (baseLift x) ℓ) *
        (if red ℓ = t then (p : ℂ) ^ 2 else 0) := by
  rw [← orthogonal, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, pairing_displace]
  congr 1
  have he : pairing z (red ℓ - t) = pairing z (red ℓ) - pairing z t := by
    simp only [pairing, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [he, map_sub]
  ring

theorem expand (P : Packet p I) {K : Plane (p ^ 2) → ℂ} (h : P.realizes K)
    (ℓ : Plane (p ^ 2)) :
    coeff K ℓ = ∑ i ∈ P.points,
      ZMod.stdAddChar (P.phase i.1 i.2 + pairing (baseLift i.1) ℓ) *
        (if red ℓ = P.target i.1 i.2 then (p : ℂ) ^ 2 else 0) := by
  unfold coeff points
  rw [← Equiv.sum_comp (splitPlane p), Fintype.sum_prod_type, sum_sigma]
  refine sum_congr rfl fun x _ => ?_
  change (∑ z : Plane p, K (displace (baseLift x) z) *
    ZMod.stdAddChar (pairing (displace (baseLift x) z) ℓ)) = _
  simp_rw [h x, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => single x ℓ _ _

theorem estimate (P : Packet p I) {K : Plane (p ^ 2) → ℂ} (h : P.realizes K)
    (ℓ : Plane (p ^ 2)) :
    ‖coeff K ℓ‖ ≤ (#(P.points.filter fun i => P.target i.1 i.2 = red ℓ) : ℝ) * p ^ 2 := by
  rw [expand P h]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_le_sum fun i _ => ?_
  by_cases he : P.target i.1 i.2 = red ℓ
  · simp [he, norm_pow, ZMod.stdAddChar_apply]
  · simp [he, Ne.symm he]

private theorem cast_fibre {X Y : Type*} (S : Finset X) (f : X → Y) (y : Y) {n : ℕ}
    (h : #(S.filter fun i => f i = y) ≤ n) [DecidableEq Y] :
    (#(S.filter fun i => f i = y) : ℝ) ≤ n := by
  rw [Nat.cast_le]
  have same (d e : DecidablePred (fun i => f i = y)) :
      #(@Finset.filter X (fun i => f i = y) d S) = #(@Finset.filter X (fun i => f i = y) e S) := by
    rw [Subsingleton.elim d e]
  exact (same _ _).trans_le h

theorem fourier (P : Packet p I) {K : Plane (p ^ 2) → ℂ} (h : P.realizes K)
    {d : ℕ} (hc : Components P.points (fun i => P.target i.1 i.2) J p d) :
    ∃ E : Finset (Plane p), #E ≤ d ∧
      (∀ ℓ, ‖coeff K ℓ‖ ≤ ((d : ℝ) + d * (d * p)) * p ^ 2) ∧
      (∀ ℓ, red ℓ ∉ E → ‖coeff K ℓ‖ ≤ (d : ℝ) * p ^ 2) := by
  obtain ⟨E, hE, h1, h2⟩ := bounded_fibres hc
  refine ⟨E, hE, fun ℓ => (estimate P h ℓ).trans ?_, fun ℓ he => (estimate P h ℓ).trans ?_⟩
  · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    simpa only [Nat.cast_add, Nat.cast_mul] using cast_fibre _ _ _ (h1 (red ℓ))
  · exact mul_le_mul_of_nonneg_right (cast_fibre _ _ _ (h2 (red ℓ) he)) (sq_nonneg _)

end Packet

end BeyondBox.CubicFourier

namespace BeyondBox.CubicFourier

open Icosahedron

variable {k : Type*} [Field k]

/-- The leading coefficient of the Hessian determinant for a weight-three sheet. -/
def detLead (f d e : k) : k := 6 * f * e - 4 * d ^ 2

theorem hessian_identity (u f d e : k) :
    (6 * f - 4 * u * d + u ^ 2 * e) * e - (2 * d - u * e) ^ 2 = detLead f d e := by
  unfold detLead
  ring

theorem ratio_obstruction (h2 : (2 : k) ≠ 0) (a b c d r s : k)
    (h : detLead a c r = 0) (i : detLead b d s = 0)
    (j : detLead (a + b) (c + d) (r + s) = 0) :
    b * c = a * d := by
  unfold detLead at h i j
  have he : (2 * (b * c - a * d)) ^ 2 = 0 := by
    linear_combination a * b * j - b * (a + b) * h - a * (a + b) * i
  exact sub_eq_zero.mp ((mul_eq_zero.mp (sq_eq_zero_iff.mp he)).resolve_left h2)

private theorem quadratic_zero (x y z A B C : k) (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (hx : A * x ^ 2 + B * x + C = 0)
    (hy : A * y ^ 2 + B * y + C = 0)
    (hz : A * z ^ 2 + B * z + C = 0) :
    A = 0 ∧ B = 0 ∧ C = 0 := by
  have h : (x - y) * (A * (x + y) + B) = 0 := by linear_combination hx - hy
  have g : (y - z) * (A * (y + z) + B) = 0 := by linear_combination hy - hz
  have h1 := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr xy)
  have h2 := (mul_eq_zero.mp g).resolve_left (sub_ne_zero.mpr yz)
  have h3 : A * (x - z) = 0 := by linear_combination h1 - h2
  have ha := (mul_eq_zero.mp h3).resolve_right (sub_ne_zero.mpr xz)
  subst A
  simp only [zero_mul, zero_add] at h1
  subst B
  simpa using hx

/-- The equation F(0,x) = 0 differentiated in the u direction. -/
def tangent (x d : k) : Prop :=
  -109600 + 36240 * x + 1386 * x ^ 2 + (-28400 + 12960 * x - 81 * x ^ 2) * d = 0

private theorem tangent_quad (x a b : k) (hx : F 0 x = 0) (hd : tangent x (a * x + b)) :
    (-6480 * a - 81 * b + 1386) * x ^ 2 + (56800 * a + 12960 * b + 36240) * x +
      (-72000 * a - 28400 * b - 109600) = 0 := by
  unfold F F₀ F₁ F₂ at hx
  unfold tangent at hd
  linear_combination hd - 3 * a * hx

/-- The three tangents do not lie on one affine line. -/
theorem no_affine_tangent (hchar : (64980000 : k) ≠ 0) (x y z a b : k)
    (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (hx : F 0 x = 0) (hy : F 0 y = 0) (hz : F 0 z = 0)
    (hd : tangent x (a * x + b)) (he : tangent y (a * y + b))
    (hf : tangent z (a * z + b)) : False := by
  obtain ⟨A,B,C⟩ := quadratic_zero x y z _ _ _ xy yz xz
    (tangent_quad x a b hx hd) (tangent_quad y a b hy he) (tangent_quad z a b hz hf)
  apply hchar
  linear_combination -34000 * A - 8910 * B - 3969 * C

/-- Any second derivatives work. At least one of the three sheet differences has
nonzero leading Hessian. No calculation at a ramified place is needed. -/
theorem hessian_test (h2 : (2 : k) ≠ 0) (hchar : (64980000 : k) ≠ 0)
    (x y z d e f r s t : k) (xy : x ≠ y) (yz : y ≠ z) (xz : x ≠ z)
    (hx : F 0 x = 0) (hy : F 0 y = 0) (hz : F 0 z = 0)
    (hd : tangent x d) (he : tangent y e) (hf : tangent z f) :
    detLead (x - y) (d - e) (r - s) ≠ 0 ∨
    detLead (y - z) (e - f) (s - t) ≠ 0 ∨ detLead (x - z) (d - f) (r - t) ≠ 0 := by
  by_contra! h
  have hratio := ratio_obstruction h2 _ _ _ _ _ _ h.1 h.2.1
    (by simpa only [sub_add_sub_cancel] using h.2.2)
  let a := (d - e) / (x - y)
  let b := e - a * y
  have ha : a * (x - y) = d - e := div_mul_cancel₀ _ (sub_ne_zero.mpr xy)
  have hz' : a * (y - z) = e - f := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr xy)
    rw [← hratio, ← ha]
    ring
  apply no_affine_tangent hchar x y z a b xy yz xz hx hy hz
  · rwa [show a * x + b = d by unfold b; linear_combination ha]
  · rwa [show a * y + b = e by unfold b; ring]
  · rwa [show a * z + b = f by unfold b; linear_combination -hz']

end BeyondBox.CubicFourier
