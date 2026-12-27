module

public import BeyondBox.CubicFourier.Scales
public import BeyondBox.CubicFourier.Completion

/-!
# Packing all frequencies and a single exceptional frequency class
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open SquareAlgebra

def profile (B : ℝ) (n : ℕ) := B ^ 2 / (B + n) ^ 2

theorem profile_sum {B : ℝ} (hb : 0 < B) (s : Finset ℕ) : ∑ n ∈ s, profile B n ≤ 1 + B := by
  obtain ⟨k,hk⟩ := exists_nat_subset_range s
  have h₁ : ∀ n, 0 ≤ profile B n := by intro; unfold profile; positivity
  have h₂ (n : ℕ) : profile B (n + 1) ≤ B ^ 2 * decay B n := by
    unfold profile decay
    push_cast
    rw [← add_assoc, ← mul_div_assoc, mul_one, sq (B + n + 1)]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  refine (sum_le_sum_of_subset_of_nonneg (hk.trans (range_mono (Nat.le_succ _)))
    (fun i _ _ => h₁ i)).trans ?_
  rw [sum_range_succ', add_comm, show profile B 0 = 1 by
    unfold profile; simp [hb.ne']]
  apply add_le_add le_rfl
  refine (sum_le_sum (s := range k) fun n _ => h₂ n).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (decay_sum hb k) (sq_nonneg _)).trans_eq (by field_simp)

variable {p : ℕ} [Fact p.Prime] {L M : ℝ}

/-- One-dimensional order-two decay at a signed integer representative after an
invertible affine substitution. No class-sum estimate is included here. -/
structure Profile (p : ℕ) (L M : ℝ) (f : ZMod (p ^ 2) → ℝ) where
  multiplier : ZMod (p ^ 2)
  unit : IsUnit multiplier
  sign : ZMod (p ^ 2) → Bool
  index : ZMod (p ^ 2) → ℕ
  residue : ∀ x, multiplier * x =
    if sign x then (index x : ZMod (p ^ 2)) else -(index x : ZMod (p ^ 2))
  nonneg : ∀ x, 0 ≤ f x
  decay : ∀ x, f x * (1 + index x * L / (p : ℝ) ^ 2) ^ 2 ≤ M * L

namespace Profile

variable {f : ZMod (p ^ 2) → ℝ}

omit [Fact p.Prime] in
theorem same (P : Profile p L M f) {x y} (hs : P.sign x = P.sign y)
    (he : P.index x = P.index y) : x = y :=
  P.unit.mul_left_cancel (by rw [P.residue x, P.residue y, hs, he])

theorem pack (P : Profile p L M f) (hl : 0 < L) (hm : 0 ≤ M)
    (s : Finset (ZMod (p ^ 2))) (j : ZMod (p ^ 2) → ℕ) (B : ℝ) (hb : 0 < B)
    (hj : ∀ x, (j x : ℝ) ≤ B * (P.index x * L / (p : ℝ) ^ 2))
    (hinj : ∀ x ∈ s, ∀ y ∈ s, P.sign x = P.sign y → j x = j y → x = y) :
    ∑ x ∈ s, f x ≤ 2 * M * L * (1 + B) := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have cap (x) : f x ≤ M * L * profile B (j x) := by
    have ha : B + j x ≤ B * (1 + P.index x * L / (p : ℝ) ^ 2) := by
      rw [mul_add, mul_one]
      exact add_le_add le_rfl (hj x)
    unfold profile
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ha 2) (P.nonneg x)).trans ?_
    rw [mul_pow, mul_left_comm, mul_comm (B ^ 2)]
    exact mul_le_mul_of_nonneg_right (P.decay x) (sq_nonneg _)
  have aux (t : Finset (ZMod (p ^ 2))) (ht : t ⊆ s)
      (hsgn : ∀ x ∈ t, ∀ y ∈ t, P.sign x = P.sign y) :
      ∑ x ∈ t, f x ≤ M * L * (1 + B) := by
    have hi : Set.InjOn j ↑t :=
      fun x hx y hy => hinj x (ht hx) y (ht hy) (hsgn x hx y hy)
    refine (sum_le_sum (s := t) (fun x _ => cap x)).trans ?_
    rw [← mul_sum, ← sum_image hi]
    exact mul_le_mul_of_nonneg_left (profile_sum hb _) (by positivity)
  rw [← sum_filter_add_sum_filter_not s (fun x => P.sign x = true)]
  refine (add_le_add (aux _ (filter_subset _ _) ?_) (aux _ (filter_subset _ _) ?_)).trans_eq
    (by ring)
  · exact fun _ hx _ hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  · intro x hx y hy
    have h := (mem_filter.mp hx).2
    have k := (mem_filter.mp hy).2
    simp_all only [Bool.not_eq_true]

theorem total (P : Profile p L M f) (hl : 0 < L) (hm : 0 ≤ M)
    (hL : L ≤ (p : ℝ) ^ 2) : ∑ x, f x ≤ 4 * M * (p : ℝ) ^ 2 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (P.pack hl hm univ P.index ((p : ℝ) ^ 2 / L) (by positivity)
    (fun _ => le_of_eq (by field_simp)) (fun _ _ _ _ => P.same)).trans ?_
  rw [show 2 * M * L * (1 + (p : ℝ) ^ 2 / L) = 2 * M * (L + p ^ 2) by field_simp]
  nlinarith [mul_le_mul_of_nonneg_left hL hm]

theorem one_class (P : Profile p L M f) (hl : 0 < L) (hm : 0 ≤ M)
    (hL : (p : ℝ) ≤ L) (u : ZMod p) :
    ∑ x with reduce p x = u, f x ≤ 4 * M * L := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  let j := fun x => P.index x / p
  have hj (x) : (j x : ℝ) ≤ ((p : ℝ) / L) * (P.index x * L / p ^ 2) := by
    rw [show ((p : ℝ) / L) * (P.index x * L / p ^ 2) = P.index x / (p : ℝ) by field_simp]
    exact (le_div_iff₀ hp).mpr (by exact_mod_cast Nat.div_mul_le_self (P.index x) p)
  have inj (x) (hx : reduce p x = u) (y) (hy : reduce p y = u)
      (hs : P.sign x = P.sign y) (he : j x = j y) : x = y := by
    have ha : reduce p (P.multiplier * x) = reduce p (P.multiplier * y) := by
      rw [map_mul, map_mul, hx, hy]
    rw [P.residue x, P.residue y, hs] at ha
    have hmod : (P.index x : ZMod p) = P.index y := by
      split_ifs at ha <;> simpa using ha
    rw [ZMod.natCast_eq_natCast_iff'] at hmod
    apply P.same hs
    calc
      _ = P.index x % p + p * j x := (Nat.mod_add_div _ _).symm
      _ = P.index y % p + p * j y := by rw [he, hmod]
      _ = _ := Nat.mod_add_div _ _
  refine (P.pack hl hm _ j _ (by positivity) hj
    (fun x hx y hy => inj x (mem_filter.mp hx).2 y (mem_filter.mp hy).2)).trans ?_
  have hq : (p : ℝ) / L ≤ 1 := (div_le_one hl).mpr hL
  exact (mul_le_mul_of_nonneg_left (add_le_add le_rfl hq) (by positivity)).trans_eq (by ring)

end Profile

theorem smooth_mass {X : Type*} {S : Finset X} {w : X → ℂ} {r : X → Plane (p ^ 2)}
    (hl : 0 < L) (hm : 0 ≤ M) (hp : (p : ℝ) ≤ L) (hu : L ≤ (p : ℝ) ^ 2)
    {f g : ZMod (p ^ 2) → ℝ} (F : Profile p L M f) (G : Profile p L M g)
    (h : ∀ ℓ, ‖wt S w r ℓ‖ = f ℓ.1 * g ℓ.2) :
    SmoothMass S w r (L ^ 2) (16 * M ^ 2) := by
  constructor
  · simp_rw [h]
    rw [Fintype.sum_prod_type, ← sum_mul_sum]
    exact (mul_le_mul (F.total hl hm hu) (G.total hl hm hu)
      (sum_nonneg fun _ _ => G.nonneg _) (by positivity)).trans_eq (by ring)
  · intro y
    have he : (univ.filter fun ℓ : Plane (p ^ 2) => red ℓ = y) =
        (univ.filter fun x => reduce p x = y.1) ×ˢ (univ.filter fun x => reduce p x = y.2) := by
      ext
      simp [red, Prod.ext_iff]
    simp_rw [h]
    rw [he, sum_product, ← sum_mul_sum]
    exact (mul_le_mul (F.one_class hl hm hp _) (G.one_class hl hm hp _)
      (sum_nonneg fun _ _ => G.nonneg _) (by positivity)).trans_eq (by ring)

end BeyondBox.CubicFourier
