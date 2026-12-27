module

public import BeyondBox.FieldProducts.Induce
public import BeyondBox.FieldProducts.Product
public import BeyondBox.FieldProducts.OrbitCosts
public import BeyondBox.FieldProducts.AlgebraicBox
public import BeyondBox.QuotientLift.Base

/-!
# Permuted symmetric groups over a fixed quotient field
-/

@[expose] public section

noncomputable section

open Function Finset Equiv NumberField IntermediateField
open scoped Classical

namespace BeyondBox.FieldProducts


abbrev SymmetricProduct (Ω J : Type*) [Group J] [MulAction J Ω] (n : ℕ) :=
  Permuted Ω (Perm (Fin n)) J

variable {n k : ℕ} {K : Inside} {Ω J : Type*}
  [Fintype Ω] [DecidableEq Ω] [Group J] [MulAction J Ω]

/-- A stabilizer field, one varying polynomial and the fixed polynomials
in the other orbits. The actual Galois homomorphism is constructed by
`Chart.induce`. -/
structure OrbitModel (n k : ℕ) (K : Inside) (Ω : Type*) {J : Type*}
    [Group J] [MulAction J Ω] (q : Absolute →* J) where
  field : NumberField K
  chart : Chart Ω q
  orbit : Fin k ↪ Ω
  place : ∃ i : Ω, K = fixedField (Chart.stab (q := q) i)
  σ : Fin k ≃ (K →+* ℂ)
  B : Module.Basis (Fin k) ℤ (𝓞 K)
  a : Fin n → 𝓞 K
  modulus : ℕ
  pos : 0 < modulus
  action : (Fin n → 𝓞 K) → Chart.Actions Ω (Perm (Fin n)) q
  L : (Fin n → 𝓞 K) → Inside
  z : ∀ x, 𝓞 (L x)
  roots : (Fin n → 𝓞 K) → Fin k → Fin n → ℂ

namespace OrbitModel

variable {q : Absolute →* J} (D : OrbitModel n k K Ω q)

def ρ (x) := D.chart.induce (D.action x)
def E (x : Fin n → 𝓞 K) : Inside := fixedField (D.ρ x).ker
def full (x : Fin n → 𝓞 K) : Prop := (D.ρ x).range = ⊤
def b (j : Fin k) : 𝓞 K := D.modulus • D.B j

/-- Local splitting tests, elementary properties of a full root action,
the tower discriminant inequality and the tame inertia index formula
outside the fixed primes. All discriminants are actual field discriminants. -/
structure Arithmetic where
  opened : ∀ x i, ∃ U : Set Absolute, IsOpen U ∧ 1 ∈ U ∧
    ∀ γ ∈ U, Chart.entry (D.action x) i γ = 1
  tests : ∀ x, InClass D.a D.modulus x → D.chart.Tests (D.action x)
  equation : ∀ x, InClass D.a D.modulus x → ∀ j i,
    D.roots x j i ^ n + ∑ t, D.σ j (x t : K) * D.roots x j i ^ (n - (t.val + 1)) = 0
  contained : ∀ x, D.full x → D.L x ≤ D.E x
  rank : ∀ x, D.full x → Ranked (k * n) (D.L x)
  minimal : ∀ x, D.full x → minpoly K (((D.z x : D.L x) : Closure)) = monicForm x
  conjugates : ∀ x, D.full x → ∀ τ : D.L x →+* ℂ,
    ∃ j i, τ (D.z x : D.L x) = D.roots x j i
  fixedE : ℝ
  fixedL : ℝ
  posE : 0 < fixedE
  posL : 0 < fixedL
  tower : ∀ x, D.full x →
    (QuotientLift.absDisc (D.L x) : ℝ) ≤ fixedL * diffProduct (D.roots x)
  tame : ∀ x, D.full x → ∃ (s : Finset ℕ) (τ : ℕ → Fin k → Perm (Fin n)),
    (∀ p ∈ s, 1 ≤ p) ∧
    (∏ p ∈ s, (p : ℝ) ^ permIndex (blockAction _ _ (τ p))) ≤
      (QuotientLift.absDisc (D.L x) : ℝ) ∧
    (QuotientLift.absDisc (D.E x) : ℝ) ≤ fixedE *
      ∏ p ∈ s, (p : ℝ) ^ (degree (SymmetricProduct Ω J n) *
        (1 - 1 / (orderOf (τ p) : ℝ)))

variable (H : D.Arithmetic)

include H

theorem galois_field (hq : IsOpen (q.ker : Set Absolute)) (x) (hx : D.full x) :
    FiniteDimensional ℚ (D.E x) ∧ QuotientLift.HasGroup (SymmetricProduct Ω J n) (D.E x) :=
  field_of_quotient (D.ρ x) (D.chart.induced_open (D.action x) hq (H.opened x))
    (MonoidHom.range_eq_top.mp hx)

theorem roots_bound {A T : ℝ} (hA : 0 < A) (hT : max 1 (2 * A) ≤ T)
    (hσ : ∀ σ : K →+* ℂ, ∀ i, ‖σ (D.a i : K)‖ + ∑ j, ‖σ (D.b j : K)‖ ≤ A)
    {x} (hx : x ∈ Fintype.piFinset (coefficientSlice D.a D.b A T)) (j : Fin k) (i : Fin n) :
    BoxRoot n T (D.roots x j i) := by
  refine ⟨fun t ↦ D.σ j (x t : K), fun t ↦ ?_,
    H.equation x (slice_class D.a D.modulus D.B hx) j i⟩
  exact coefficient_size D.a D.b
    ((D.σ j).comp (algebraMap (𝓞 K) K)).toAddMonoidHom hA hT t (hσ _ t)
    (Fintype.mem_piFinset.mp hx t)

variable [Finite J]

local instance : Finite (SymmetricProduct Ω J n) :=
  Finite.of_equiv _ SemidirectProduct.equivProd.symm

/-- Assemble the lattice, root, Galois and inertia inputs to the counting lemma. -/
def sample (hn : 2 ≤ n) (hk : 0 < k) (hq : IsOpen (q.ker : Set Absolute))
    (hs : Surjective q) (A : ℝ) (hA : 0 < A)
    (hσ : ∀ σ : K →+* ℂ, ∀ i, ‖σ (D.a i : K)‖ + ∑ j, ‖σ (D.b j : K)‖ ≤ A) :
    OrbitData n k (𝓞 K) Inside Inside Ω J where
  hn := hn
  hk := hk
  m := degree (SymmetricProduct Ω J n)
  hm := degree_pos _
  degree := rfl
  orbit := D.orbit
  reps := D.chart.reps
  cover := D.chart.cover
  T₀ := max 1 (2 * A)
  C := (1 / (2 * A)) ^ k
  hC := by positivity
  coeff := coefficientSlice D.a D.b A
  lattice _ hT := lattice_supply D.a D.b (integral_lattice D.B D.pos) hA
    ((le_max_left _ _).trans hT)
  image x := (D.ρ x).range
  quotient _ _ x _ g := by
    obtain ⟨γ, hγ⟩ := hs g
    exact ⟨D.ρ x γ, ⟨γ, rfl⟩, hγ⟩
  tests _ _ x hx := D.chart.single_tests (D.action x)
    (H.tests x (slice_class D.a D.modulus D.B hx))
  Eof := D.E
  Lof := D.L
  roots := D.roots
  box _ hT _ hx := D.roots_bound H hA hT hσ hx
  subfields := subfields (SymmetricProduct Ω J n)
  M := Nat.card (Subgroup (SymmetricProduct Ω J n))
  hM := Nat.card_pos
  bounded := subfields_card _
  contains x hx := mem_subfields _ (D.galois_field H hq x hx).2 (H.contained x hx)
  vec x := coordinate (k * n) (D.z x)
  arch x hx i := by
    obtain ⟨j, a, he⟩ := H.conjugates x hx ((H.rank x hx).enumeration i)
    exact ⟨j, a, he ▸ coordinate_bound (H.rank x hx) (D.z x) i⟩
  embedded x := imageAt (k * n) (D.z x)
  norm x y hx hy he hne := embedded_difference he (H.rank x hx) _ _
    (fun h ↦ hne (root_identifies (H.minimal x hx) (H.minimal y hy) h))
  coords x y he := coordinate_control _ he (D.z x) (D.z y)
  disc E := QuotientLift.absDisc E
  rootDisc L := QuotientLift.absDisc L
  fixedE := H.fixedE
  fixedL := H.fixedL
  posE := H.posE
  posL := H.posL
  tower := H.tower
  tame := H.tame
  fields := QuotientLift.fields (QuotientLift.HasGroup (SymmetricProduct Ω J n))
  record x _ hx hd := by
    have hf := D.galois_field H hq x hx
    exact QuotientLift.mem_fields.mpr ⟨hf.1, hf.2, hd⟩

end OrbitModel

/-- Combined paper, lines 2466–2468. The orbit construction uses no
Diophantine height conjecture. -/
theorem wreath_lower [Finite J] (M : Inside) [IsGalois ℚ M] [FiniteDimensional ℚ M]
    (e : Gal(M/ℚ) ≃* J) (hn : 2 ≤ n) (hk : 0 < k)
    (D : OrbitModel n k K Ω (QuotientLift.restrict M e)) (H : D.Arithmetic) :
    FieldLower (number (SymmetricProduct Ω J n)) (1 / degree (SymmetricProduct Ω J n)) 0 := by
  have : NumberField K := D.field
  obtain ⟨A, hA, hσ⟩ := lattice_constant D.a D.b
  exact (D.sample H hn hk (QuotientLift.kernel_open (QuotientLift.restrict_open M e))
    (QuotientLift.restrict_surjective M e) A hA hσ).lower

end BeyondBox.FieldProducts
