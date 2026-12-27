module

public import BeyondBox.NewPoints.Selection
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators

/-!
# Uniform projective box counting and the canonical pencil
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.MovingSupports
open scoped Classical

namespace BeyondBox.NewPoints

variable {P K Y : Type} {S : SupportSystem P Y} {disc : P → ℕ} {h : P → ℝ}
  {n m : ℕ} {d β b₀ : ℝ}

/-- The cardinality of the source is bounded by the size of the image
times any common bound for all its fibres. -/
theorem count_fibres [DecidableEq K] (A : Finset P) (f : P → K) {C : ℝ}
    (hf : ∀ k ∈ A.image f, ((A.filter (fun x => f x = k)).card : ℝ) ≤ C) :
    (A.card : ℝ) ≤ (A.image f).card * C := by
  calc
    _ = ∑ k ∈ A.image f, ((A.filter (fun x => f x = k)).card : ℝ) := by
      exact_mod_cast card_eq_sum_card_image f A
    _ ≤ ∑ _k ∈ A.image f, C := sum_le_sum hf
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- Coordinate representatives of a projective map with bounded fibres.
The comparison constant absorbs a bounded height error and d is the
positive scale of the chosen logarithmic height. -/
structure Pencil (P : Type) (h : P → ℝ) (m : ℕ) (d : ℝ) where
  code : P → Fin m → ℤ
  D : ℝ
  C : ℝ
  positive : 0 < d
  fibres : 0 < D
  height_const : 0 < C
  height : ∀ x i, |(code x i : ℝ)| ≤ C * Real.exp (h x / d)
  finite : ∀ A : Finset P, ∀ w, (∀ x ∈ A, code x = w) → (A.card : ℝ) ≤ D

/-- An explicit box of integer coordinates on the projective map. -/
theorem Pencil.box (p : Pencil P h m d) {A : Finset P} {R : ℝ} (hr : 1 ≤ R)
    (ha : ∀ x ∈ A, Real.exp (h x / d) ≤ R) :
    ((A.image p.code).card : ℝ) ≤ ((2 * p.C + 3) * R)^m := by
  let B := ⌈p.C * R⌉₊
  let I : Finset ℤ := Icc (-(B : ℤ)) B
  have hi : I.card = 2*B + 1 := by
    unfold I
    rw [Int.card_Icc]
    omega
  have hs : A.image p.code ⊆ Fintype.piFinset (fun _ : Fin m => I) := by
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    apply Fintype.mem_piFinset.mpr
    intro i
    have hle : |(p.code x i : ℝ)| ≤ B :=
      (p.height x i).trans ((mul_le_mul_of_nonneg_left (ha x hx) p.height_const.le).trans
        (Nat.le_ceil _))
    rw [abs_le] at hle
    exact mem_Icc.mpr (by exact_mod_cast hle)
  have hc : (B : ℝ) < p.C * R + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg p.height_const.le (by linarith))
  have he := card_le_card hs
  rw [Fintype.card_piFinset_const, hi] at he
  calc
    _ ≤ ((2*B+1 : ℕ) : ℝ)^m := by exact_mod_cast he
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith

/-- For a logarithmic height cutoff a log X the exponent is at most a m / d. -/
theorem Pencil.low (p : Pencil P h m d) (S : SupportSystem P Y)
    {a : ℝ} (ha : 0 ≤ a) (hb : a / d * m ≤ β) :
    LowBound S h (fun _ => a) β := by
  intro r B hr ε hε
  have hc := p.height_const
  have hD := p.fibres
  refine ⟨(2*p.C+3)^m * p.D, by positivity, ?_⟩
  intro X hx y hy hB A hA
  have hx1 : 1 ≤ X := by linarith
  have hx0 : 0 < X := by linarith
  have hR : 1 ≤ X ^ (a/d) := Real.one_le_rpow hx1 (div_nonneg ha p.positive.le)
  have hs : ∀ x ∈ A, Real.exp (h x / d) ≤ X^(a/d) := by
    intro x hx
    rw [Real.rpow_def_of_pos hx0]
    apply Real.exp_le_exp.mpr
    exact (div_le_div_of_nonneg_right (hA x hx).2.le p.positive.le).trans_eq (by ring)
  calc
    _ ≤ ((A.image p.code).card : ℝ) * p.D := count_fibres A p.code (fun w _ =>
      p.finite _ w (fun _ hx => (mem_filter.mp hx).2))
    _ ≤ ((2*p.C+3)*X^(a/d))^m * p.D :=
      mul_le_mul_of_nonneg_right (p.box hR hs) hD.le
    _ = (2*p.C+3)^m * p.D * X^(a/d*m) := by
      rw [mul_pow, Real.rpow_mul_natCast hx0.le]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)) (by positivity)

/-- The elementary improvement uses only the canonical pencil and
the product comparison. -/
theorem elementary_bound (hd : S.Decomposition) (hn : 0 < n) (hb : 0 ≤ b₀)
    (hp : ProductControl S disc h AllPoints n b₀ 0) (p : Pencil P h (n+1) 1) :
    PointBound disc AllPoints (b₀*n*(n+1) / (n*(n+1)+1 : ℝ)) := by
  let a := b₀*n / (n*(n+1)+1 : ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  apply count_of_low hd (fun _ _ => trivial) hp (by positivity) (α := fun _ => a)
    (fun _ _ => ha)
  · apply p.low S ha
    push_cast
    unfold a
    exact le_of_eq (by ring)
  intro r hr
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  calc
    b₀ = b₀*n*(n+1) / (n*(n+1)+1 : ℝ) + 1 / n * a := by
      unfold a
      field_simp
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hr' hn'.le) ha)

end BeyondBox.NewPoints
