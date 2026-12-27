module

public import BeyondBox.FieldProducts.Orbit
public import BeyondBox.FieldProducts.Index
public import BeyondBox.FieldProducts.PolynomialBox

/-!
# The varying-orbit construction and its discriminant bound
-/

@[expose] public section

noncomputable section

open Finset Real Function Equiv SemidirectProduct
open scoped Classical

namespace BeyondBox.FieldProducts

/-- A weighted sample with a fixed quotient and Frobenius tests.
The arithmetic hypotheses concern individual polynomials, the tensor
of their root representations and local inertia, with no assumption on
the number of resulting fields. -/
structure OrbitData (n k : ℕ) (A E L Ω J : Type*)
    [Fintype Ω] [DecidableEq Ω] [Group J] [MulAction J Ω] where
  hn : 2 ≤ n
  hk : 0 < k
  m : ℝ
  hm : 0 < m
  degree : m = Nat.card (Permuted Ω (Perm (Fin n)) J)
  orbit : Fin k ↪ Ω
  reps : Finset Ω
  cover : ∀ i, ∃ j ∈ reps, ∃ q : J, q • j = i
  T₀ : ℝ
  C : ℝ
  hC : 0 < C
  coeff : ℝ → Fin n → Finset A
  lattice : ∀ T, T₀ ≤ T → ∀ i : Fin n,
    C * T ^ ((i.val + 1 : ℝ) * k) ≤ ((coeff T i).card : ℝ)
  image : (Fin n → A) → Subgroup (Permuted Ω (Perm (Fin n)) J)
  quotient : ∀ T, T₀ ≤ T → ∀ x ∈ Fintype.piFinset (coeff T),
    ∀ q : J, ∃ u ∈ image x, u.right = q
  tests : ∀ T, T₀ ≤ T → ∀ x ∈ Fintype.piFinset (coeff T), ∀ j ∈ reps,
    ∀ s : Perm (Fin n), ∃ t : Perm (Fin n),
      inl (Pi.mulSingle j (t⁻¹ * s * t)) ∈ image x
  Eof : (Fin n → A) → E
  Lof : (Fin n → A) → L
  roots : (Fin n → A) → Fin k → Fin n → ℂ
  box : ∀ T, T₀ ≤ T → ∀ x ∈ Fintype.piFinset (coeff T),
    ∀ j i, BoxRoot n T (roots x j i)
  subfields : E → Finset L
  M : ℕ
  hM : 0 < M
  bounded : ∀ e, (subfields e).card ≤ M
  contains : ∀ x, image x = ⊤ → Lof x ∈ subfields (Eof x)
  vec : (Fin n → A) → Fin (k * n) → ℝ
  arch : ∀ x, image x = ⊤ → ∀ i, ∃ j a, |vec x i| ≤ ‖roots x j a‖
  embedded : (Fin n → A) → Fin (k * n) → ℂ
  norm : ∀ x y, image x = ⊤ → image y = ⊤ → Lof x = Lof y → x ≠ y →
    1 ≤ ∏ j, ‖embedded x j - embedded y j‖
  coords : ∀ x y, Lof x = Lof y → ∀ j, ∃ i i',
    ‖embedded x j - embedded y j‖ ≤ |vec x i - vec y i| + |vec x i' - vec y i'|
  disc : E → ℝ
  rootDisc : L → ℝ
  fixedE : ℝ
  fixedL : ℝ
  posE : 0 < fixedE
  posL : 0 < fixedL
  tower : ∀ x, image x = ⊤ → rootDisc (Lof x) ≤ fixedL * diffProduct (roots x)
  tame : ∀ x, image x = ⊤ → ∃ (s : Finset ℕ) (τ : ℕ → Fin k → Perm (Fin n)),
    (∀ p ∈ s, 1 ≤ p) ∧
    (∏ p ∈ s, (p : ℝ) ^ permIndex (blockAction _ _ (τ p))) ≤ rootDisc (Lof x) ∧
    disc (Eof x) ≤ fixedE * ∏ p ∈ s, (p : ℝ) ^ (m * (1 - 1 / (orderOf (τ p) : ℝ)))
  fields : ℝ → Finset E
  record : ∀ x X, image x = ⊤ → disc (Eof x) ≤ X → Eof x ∈ fields X

namespace OrbitData

variable {n k : ℕ} {A E L Ω J : Type*}
    [Fintype Ω] [DecidableEq Ω] [Group J] [MulAction J Ω]
    (d : OrbitData n k A E L Ω J)

theorem full {T : ℝ} (hT : d.T₀ ≤ T) {x} (hx : x ∈ Fintype.piFinset (d.coeff T)) :
    d.image x = ⊤ :=
  full_orbit_tests d.reps d.cover (d.image x) (d.quotient T hT x hx) (d.tests T hT x hx)

/-- Integrality gives a nonzero difference norm of absolute value at least
one. At least one real or imaginary coordinate separates the two roots. -/
theorem separated {x y} (hx : d.image x = ⊤) (hy : d.image y = ⊤)
    (hl : d.Lof x = d.Lof y) (hne : x ≠ y) :
    ∃ i, 1 / 2 ≤ |d.vec x i - d.vec y i| := by
  by_contra! h
  have hlt (j) : ‖d.embedded x j - d.embedded y j‖ < 1 := by
    obtain ⟨i, i', hi⟩ := d.coords x y hl j
    linarith [h i, h i']
  have hn := d.hn
  have hk := d.hk
  let i : Fin (k * n) := ⟨0, Nat.mul_pos hk (by omega)⟩
  let f (j) := ‖d.embedded x j - d.embedded y j‖
  have hprod : (∏ j ∈ univ.erase i, f j) ≤ 1 := by
    simpa only [prod_const_one] using
      (prod_le_prod₀ (s := univ.erase i) (f := f) (g := fun _ ↦ (1 : ℝ))
        (fun _ _ ↦ norm_nonneg _) fun j _ ↦ (hlt j).le)
  have hb : (∏ j, f j) < 1 := by
    rw [← mul_prod_erase _ _ (mem_univ i)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hprod) (hlt i)
  exact (not_lt.mpr (d.norm x y hx hy hl hne)) hb

/-- Outside a fixed finite set, tame inertia lives in the varying orbit,
acting through its disjoint symmetric blocks. -/
theorem closure_disc (x) (hx : d.image x = ⊤) :
    d.disc (d.Eof x) ≤ d.fixedE * (d.rootDisc (d.Lof x)) ^ (d.m / 2) := by
  obtain ⟨s, τ, hp, hL, hE⟩ := d.tame x hx
  let σ := fun p ↦ blockAction _ _ (τ p)
  have horder (p) : orderOf (σ p) = orderOf (τ p) :=
    orderOf_injective (blockAction _ _) (blockAction_injective _ _) _
  have hreg := regular_product d.hm.le s hp σ
  simp_rw [horder] at hreg
  refine hE.trans (mul_le_mul_of_nonneg_left (hreg.trans ?_) d.posE.le)
  exact rpow_le_rpow (by positivity) hL (div_nonneg d.hm.le zero_le_two)

end OrbitData

end BeyondBox.FieldProducts
