module

public import BeyondBox.CubicHessian.Approx

/-!
# Specialization from a smooth point at infinity by finite Taylor lifts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicHessian

open Icosahedron SquareAlgebra MvPolynomial

abbrev Slots := Option (Fin 4)

def line {A : Type*} (t : A) (y : Fin 4 → A) : Slots → A
  | none => t
  | some i => y i

variable {K : Type*} [Field K]

private theorem eval_const {x : Fin 4 → K} {y : Fin 4 → Polynomial K}
    (hy : ∀ i, (y i).eval 0 = x i) (P : MvPolynomial Slots K) :
    (aeval (line Polynomial.X y) P).eval 0 = aeval (line 0 x) P := by
  have h : (Polynomial.evalRingHom (0:K)).comp (algebraMap K (Polynomial K)) =
      algebraMap K K := by ext; simp
  have he : (fun i => Polynomial.evalRingHom (0:K) (line Polynomial.X y i)) = line 0 x := by
    funext i
    cases i <;> simp [line,hy]
  change Polynomial.evalRingHom (0:K) (aeval (line Polynomial.X y) P) = _
  rw [map_aeval, h, he, ← aeval_eq_eval₂Hom]

/-- A polynomial nonvanishing at one smooth point over t = 0 cannot vanish
at every point over nonzero t. The finite Taylor order is chosen only after
the Nullstellensatz supplies an exponent. -/
theorem deform [IsAlgClosed K] (b : Fin 4 → K × K) (x : Fin 4 → K)
    (hx : ∀ i, R 1 0 (x i) = 0) (hs : ∀ i, Rv 1 0 (x i) ≠ 0)
    (P : MvPolynomial Slots K) (hp : aeval (line 0 x) P ≠ 0) :
    ∃ (t : K) (y : Fin 4 → K), t ≠ 0 ∧
      (∀ i, R (1+t*(b i).1) (t*(b i).2) (y i) = 0) ∧ aeval (line t y) P ≠ 0 := by
  let f (i : Fin 4) : MvPolynomial Slots K :=
    R (1+X none*C (b i).1) (X none*C (b i).2) (X (some i))
  let I := Ideal.span (Set.range f)
  by_contra h
  have hrad : X none * P ∈ I.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), mem_vanishingIdeal_iff]
    intro z hz
    rw [map_mul, aeval_X]
    by_cases ht : z none = 0
    · rw [ht,zero_mul]
    have he : line (z none) (z ∘ some) = z := by funext i; cases i <;> rfl
    apply Classical.byContradiction
    intro h'
    apply h
    refine ⟨z none, z ∘ some, ht, fun i => ?_, ?_⟩
    · have hfi := hz (f i) (Ideal.subset_span (Set.mem_range_self i))
      simpa [f, R, map_ofNat] using hfi
    · rw [he]
      exact (mul_ne_zero_iff.mp h').2
  obtain ⟨n, hn⟩ := hrad
  let d (i : Fin 4) := 1 + Polynomial.X * Polynomial.C (b i).1
  let u (i : Fin 4) := Polynomial.X * Polynomial.C (b i).2
  choose y hy hi using fun i => approx_root (d i) (u i) (x i)
    (by simpa [d,u] using hx i) (by simpa [d,u] using hs i) n
  let φ : MvPolynomial Slots K →ₐ[K] Polynomial K := aeval (line Polynomial.X y)
  have hc : I ≤ Ideal.comap φ.toRingHom (Ideal.span {Polynomial.X ^ (n+1)}) := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton]
    change Polynomial.X ^ (n+1) ∣ φ (f i)
    simpa [φ,f,d,u,R,line,map_ofNat] using hi i
  have hc' := hc hn
  rw [Ideal.mem_comap, Ideal.mem_span_singleton] at hc'
  change Polynomial.X ^ (n+1) ∣ φ ((X none * P)^n) at hc'
  rw [map_pow, map_mul] at hc'
  have ht : φ (X none) = Polynomial.X := by simp [φ,line]
  rw [ht, mul_pow, pow_succ Polynomial.X n,
    mul_dvd_mul_iff_left (pow_ne_zero n Polynomial.X_ne_zero), mod_X, Polynomial.eval_pow] at hc'
  apply (pow_ne_zero n hp)
  rw [← eval_const hy]
  exact hc'

end BeyondBox.CubicHessian
