module

public import BeyondBox.FieldParameters.Region
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import BeyondBox.FieldParameters.Euler

/-!
# Finite independent models of the local primitive rows
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open Filter

/-- The natural number n indexes the resolution of each finite row. In a
residue model the only indeterminate vectors are those deep in the branch
locus. Their row can be capped, then the resolution can tend to infinity. -/
structure Local (X : Type*) where
  rows : Nat.Primes → ℕ → Finset X
  wt : Nat.Primes → ℕ → X → ℝ
  K : Nat.Primes → ℕ → X → ℕ
  R : Nat.Primes → ℕ → X → ℝ
  nonneg : ∀ p n x, x ∈ rows p n → 0 ≤ wt p n x
  pos : ∀ p n x, x ∈ rows p n → 0 < K p n x ∧ 0 < R p n x
  prime : ∀ p n x, x ∈ rows p n → K p n x ≠ 1 → p.val ∣ K p n x

namespace Local
variable {X : Type*} (F : Local X) (S : Finset Nat.Primes) (n : ℕ)

def sample : Finset (S → X) := Fintype.piFinset (fun p : S ↦ F.rows p.val n)
def weight (x : S → X) : ℝ := ∏ p : S, F.wt p.val n (x p)
def excess (x : S → X) : ℕ := ∏ p : S, F.K p.val n (x p)
def correction (x : S → X) : ℝ := ∏ p : S, F.R p.val n (x p)
def partialR (B : ℕ) (x : S → X) (k : ℕ) : ℝ :=
  ∏ p : S, if p.val.val ∣ B*k then F.R p.val n (x p) else 1

def mean (p : Nat.Primes) (n : ℕ) (f : X → ℝ) : ℝ :=
  ∑ x ∈ F.rows p n, F.wt p n x * f x

def moment (b : ℝ) (p : Nat.Primes) (n : ℕ) : ℝ :=
  F.mean p n (fun x ↦ (F.K p n x : ℝ) ^ b)

def integral (p : Nat.Primes) (n : ℕ) : ℝ := F.mean p n (F.R p n)

theorem sample_mem {x : S → X} (hx : x ∈ F.sample S n) (p : S) :
    x p ∈ F.rows p.val n := Fintype.mem_piFinset.mp hx p

theorem weight_nonneg {x : S → X} (hx : x ∈ F.sample S n) :
    0 ≤ F.weight S n x :=
  prod_nonneg fun p _ ↦ F.nonneg _ _ _ (F.sample_mem S n hx p)

theorem excess_pos {x : S → X} (hx : x ∈ F.sample S n) :
    0 < F.excess S n x :=
  prod_pos fun p _ ↦ (F.pos _ _ _ (F.sample_mem S n hx p)).1

theorem independent (f : Nat.Primes → X → ℝ) :
    (∑ x ∈ F.sample S n, F.weight S n x * ∏ p : S, f p.val (x p)) =
    ∏ p ∈ S, F.mean p n (f p) := by
  simp only [weight, ← prod_mul_distrib, sample]
  rw [← prod_coe_sort S]
  exact (prod_univ_sum (fun p : S ↦ F.rows p.val n)
    (fun p x ↦ F.wt p.val n x * f p.val x)).symm

theorem cast_product {ι : Type*} (s : Finset ι) (f : ι → ℕ) (b : ℝ) :
    ((∏ i ∈ s, f i : ℕ) : ℝ) ^ b = ∏ i ∈ s, (f i : ℝ) ^ b := by
  rw [Nat.cast_prod, Real.finsetProd_rpow s (fun i ↦ (f i : ℝ)) (fun _ _ ↦ Nat.cast_nonneg _) b]

theorem moment_product (b : ℝ) :
    (∑ x ∈ F.sample S n, F.weight S n x * (F.excess S n x : ℝ) ^ b) =
    ∏ p ∈ S, F.moment b p n := by
  simp only [excess, cast_product]
  exact F.independent S n (fun p x ↦ (F.K p n x : ℝ) ^ b)

theorem integral_product :
    (∑ x ∈ F.sample S n, F.weight S n x * F.correction S n x) =
    ∏ p ∈ S, F.integral p n := F.independent S n (fun p ↦ F.R p n)

variable {F S n} {θ : ℝ} {B : ℕ} {G : Region θ}

/-- Good primes have c = 1. The factors c absorb the bounded loss at bad primes. -/
structure Bounds (F : Local X) (B : ℕ) (G : Region θ) where
  c : Nat.Primes → ℝ
  one : ∀ p, 1 ≤ c p
  total : ∀ S : Finset Nat.Primes, ∏ p ∈ S, c p ≤ G.C
  trivial : ∀ p n x, x ∈ F.rows p n → ¬p.val ∣ B → F.K p n x = 1 → F.R p n x = 1
  bound : ∀ p n x, x ∈ F.rows p n → F.R p n x ≤ c p * (F.K p n x : ℝ) ^ θ

theorem partial_eq (H : Bounds F B G) {x : S → X} (hx : x ∈ F.sample S n) :
    F.partialR S n B x (F.excess S n x) = F.correction S n x := by
  refine prod_congr rfl fun p _ ↦ ?_
  have h := F.sample_mem S n hx p
  split
  · rfl
  · rename_i hn
    symm
    apply H.trivial _ _ _ h (fun hb ↦ hn (dvd_mul_of_dvd_left hb _))
    by_contra hk
    exact hn (dvd_mul_of_dvd_right ((F.prime _ _ _ h hk).trans
      (dvd_prod_of_mem (fun pp : S ↦ F.K pp.val n (x pp)) (mem_univ p))) B)

theorem partial_bound (H : Bounds F B G) (hθ : 0 ≤ θ)
    {x : S → X} (hx : x ∈ F.sample S n) (k : ℕ) :
    0 < F.partialR S n B x k ∧ F.partialR S n B x k ≤ G.C * (F.excess S n x : ℝ) ^ θ := by
  have hp (p : S) : 0 < (if p.val.val ∣ B*k then F.R p.val n (x p) else 1) := by
    split
    · exact (F.pos _ _ _ (F.sample_mem S n hx p)).2
    · exact one_pos
  refine ⟨prod_pos fun p _ ↦ hp p, ?_⟩
  refine (prod_le_prod₀ (fun p _ ↦ (hp p).le) (g := fun p : S ↦
    H.c p.val * (F.K p.val n (x p) : ℝ) ^ θ) ?_).trans ?_
  · intro p _
    have hr := F.sample_mem S n hx p
    split
    · exact H.bound _ _ _ hr
    · exact one_le_mul_of_one_le_of_one_le (H.one _) <|
        Real.one_le_rpow (by exact_mod_cast (F.pos _ _ _ hr).1) hθ
  · rw [prod_mul_distrib, prod_coe_sort S H.c, excess, cast_product]
    exact mul_le_mul_of_nonneg_right (H.total S) (prod_nonneg fun _ _ ↦ by positivity)

end Local

end BeyondBox.FieldParameters

/-! ## Exact area contribution of an accepted congruence class -/

namespace BeyondBox.FieldParameters

open Filter

/-- A list of accepted primitive classes modulo q and their real regions.
The finite code in J can be any injective numbering of these classes. -/
structure Classes (τ : Type*) where
  q : ℕ
  pos : 0 < q
  J : Finset ℕ
  card : J.card ≤ q ^ 2
  vectors : ℕ → Finset τ
  area : ℕ → ℝ

namespace Classes
variable {τ X : Type*} (U : Classes τ)

/-- Uncorrected total area per unit cell of the progression. -/
def volume : ℝ := ∑ i ∈ U.J, U.area i / (U.q : ℝ) ^ 2

/-- A class fixes one pair of digits at each prime dividing the modulus.
Other local rows are unrestricted except for the primitive condition. -/
def mass (q : ℕ) (p : Nat.Primes) : ℝ :=
  factor q p / (((p.val ^ q.factorization p.val : ℕ) : ℝ) ^ 2)

theorem eventually_modulus {q : ℕ} (hq : 0 < q) :
    ∀ᶠ S : Finset Nat.Primes in atTop, (∏ p ∈ S, p.val ^ q.factorization p.val) = q := by
  have he : ∀ᶠ S : Finset Nat.Primes in atTop,
      ∀ p ∈ q.primeFactors, p ∈ S.image (fun p : Nat.Primes ↦ p.val) := by
    refine (eventually_all_finset _).mpr fun p hp ↦ ?_
    let u : Nat.Primes := ⟨p, Nat.prime_of_mem_primeFactors hp⟩
    filter_upwards [eventually_ge_atTop ({u} : Finset Nat.Primes)] with S hS
    exact mem_image.mpr ⟨u, hS (mem_singleton_self _), rfl⟩
  filter_upwards [he] with S hs
  have eq : (∏ p ∈ S, p.val ^ q.factorization p.val) =
      ∏ p ∈ S.image (fun p : Nat.Primes ↦ p.val), p ^ q.factorization p := by
    exact (Finset.prod_image (f := fun p : ℕ ↦ p ^ q.factorization p)
      (g := fun p : Nat.Primes ↦ p.val) (s := S) (fun _ _ _ _ h ↦ Subtype.ext h)).symm
  rw [eq]
  refine Eq.trans (prod_subset (f := fun p : ℕ ↦ p ^ q.factorization p)
    (s₁ := q.primeFactors) (fun p hp ↦ hs p hp) ?_).symm
    (Nat.prod_primeFactors_pow_factorization hq.ne').symm
  intro p hp hn
  obtain ⟨p, _, rfl⟩ := mem_image.mp hp
  have hd : ¬ p.val ∣ q := fun h ↦ hn (Nat.mem_primeFactors.mpr ⟨p.property, h, hq.ne'⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hd, pow_zero]

theorem mass_identity {S : Finset Nat.Primes}
    (he : (∏ p ∈ S, p.val ^ U.q.factorization p.val) = U.q) :
    (∏ p ∈ S, mass U.q p) = (∏ p ∈ S, factor U.q p) / (U.q : ℝ) ^ 2 := by
  simp only [mass, prod_div_distrib, prod_pow, ← Nat.cast_prod, he]

/-- Deterministic residue tests, stated pointwise. Only one-prime
masses occur in the hypothesis. -/
structure Cylinder (F : Local X) (S : Finset Nat.Primes) (n : ℕ)
    (A : (S → X) → ℝ) where
  digit : ℕ → Nat.Primes → X → Prop
  one_prime : ∀ i ∈ U.J, ∀ p ∈ S,
    F.mean p n (fun x ↦ if digit i p x then 1 else 0) = mass U.q p
  partition : ∀ x ∈ F.sample S n, A x =
    ∑ i ∈ U.J, U.area i * ∏ p : S, (if digit i p.val (x p) then (1:ℝ) else 0)

theorem area_identity {F : Local X} {S : Finset Nat.Primes} {n : ℕ}
    {A : (S → X) → ℝ} (H : U.Cylinder F S n A)
    (he : (∏ p ∈ S, p.val ^ U.q.factorization p.val) = U.q) :
    (∑ x ∈ F.sample S n, F.weight S n x * A x) = U.volume * ∏ p ∈ S, factor U.q p := by
  rw [sum_congr rfl (fun x hx ↦ congrArg (F.weight S n x * ·) (H.partition x hx))]
  simp_rw [mul_sum]
  rw [sum_comm, volume, sum_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  let f := fun p x ↦ if H.digit i p x then (1:ℝ) else 0
  have h : (∏ p ∈ S, F.mean p n (f p)) = ∏ p ∈ S, mass U.q p :=
    prod_congr rfl (H.one_prime i hi)
  simp_rw [mul_left_comm _ (U.area i), ← mul_sum]
  rw [F.independent S n f, h, U.mass_identity he]
  ring

end Classes

end BeyondBox.FieldParameters
