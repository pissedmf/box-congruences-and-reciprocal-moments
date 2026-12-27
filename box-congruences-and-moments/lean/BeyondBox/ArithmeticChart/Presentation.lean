module

public import BeyondBox.ArithmeticChart.Height
public import BeyondBox.ArithmeticChart.Bounds
public import BeyondBox.Specialization.Avoidance

/-!
# From one algebraic solution to all the chart conditions
-/

@[expose] public section

noncomputable section

open Finset Module BeyondBox.Sparse BeyondBox.Specialization BeyondBox.Specialization.Chart
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {σ : Type*} {L : Type*} [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L]
  {M n b d N : ℕ}

/-- Only the exponent for a single open condition depends on the test budget d. -/
def valueExp (n b d : ℕ) := ((b+1)*d+1)*n

open Polynomial in
theorem Sized.value {y : σ → L} (h : Sized y M n b N) (hM : 2 ≤ M)
    {P : Form σ} (hc : Cost M d P) (hne : evaluate y P ≠ 0) :
    BoundedValue M (valueExp n b d) (evaluate y P) := by
  let := characteristic L
  let u : L := (N:L)^d * evaluate y P
  have hu : u ≠ 0 := mul_ne_zero (pow_ne_zero d (Nat.cast_ne_zero.mpr h.pos.ne')) hne
  have hh := h.cleared hM hc
  let f := minpoly ℤ u
  let g : ℤ[X] := C ((N:ℤ)^d)*X
  refine ⟨f.comp g,?_,?_⟩
  · rw [eval₂_comp]
    have hg : eval₂ (Int.castRingHom L) (evaluate y P) g = (N:L)^d * evaluate y P := by
      unfold g
      rw [eval₂_mul,eval₂_C,eval₂_X,Int.coe_castRingHom,Int.cast_pow,Int.cast_natCast]
    rw [hg]
    exact minpoly.aeval ℤ u
  · have he : (f.comp g).coeff 0 = f.coeff 0 := by
      rw [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero,eval_comp]
      unfold g
      rw [eval_mul,eval_X,mul_zero]
    rw [he]
    exact ⟨integral_constant hh.integral hu,integer_bound hM h.degree hh.integral hh.size 0⟩

theorem Controlled.value {x : σ → Omega} (h : Controlled x M n b) (hM : 2 ≤ M)
    {P : Form σ} (hc : Cost M d P) (hne : evaluate x P ≠ 0) :
    BoundedValue M (valueExp n b d) (evaluate x P) := by
  obtain ⟨K,hK,y,N,hy,rfl⟩ := h
  have he : evaluate (algebraMap K Omega ∘ y) P = algebraMap K Omega (evaluate y P) := by
    rw [evaluate,evaluate,MvPolynomial.map_eval₂Hom,
      RingHom.ext_int ((algebraMap K Omega).comp (Int.castRingHom K)) (Int.castRingHom Omega)]
    rfl
  rw [he] at hne ⊢
  obtain ⟨g,hg,hp,hb⟩ := hy.value hM hc (fun hz => hne (by rw [hz,map_zero]))
  refine ⟨g,?_,hp,hb⟩
  rw [← RingHom.ext_int ((algebraMap K Omega).comp (Int.castRingHom K)) (Int.castRingHom Omega),
    ← Polynomial.hom_eval₂,hg,map_zero]

variable {ι : Type*} {D K : ι → Type*}
  {G : Chart K} {A B : Type*} [CommRing A] [CommRing B]

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  [∀ i, Fintype (K i)] [Fintype G.Param]
  {p k : ℕ} {s : ∀ i, Widths (D i)} {a : Maps D K p} {E : Finset (Digits D)}

omit [DecidableEq ι] [∀ i, DecidableEq (D i)] in
theorem coordinates {x : Vars G D → Omega} (h : Controlled x M n b)
    (hM : 2 ≤ M) (hn : n^2 < M) (hs : Fintype.card (Vars G D) ≤ M) :
    (point x).Coordinates M n (orderExp b n) := by
  obtain ⟨L,hL,y,N,hy,rfl⟩ := h
  obtain ⟨f,T,hT,hT',hf,hf₁,hf₂,hf₃,w,g,hg,rfl⟩ := hy.order hM hn hs
  refine ⟨f,T,hT,hT',hf,hf₁,hf₂,hf₃,point w,(algebraMap L Omega).comp g,
    (algebraMap L Omega).injective.comp hg,?_⟩
  rw [point_post]
  rfl

def conditions (J : G.Selection s a E k) : Finset (Form (Vars G D)) :=
  univ.image (J.atSlot (universal G D))

theorem presented (J : G.Selection s a E k) (hm : 2 ≤ (productGrid s).card)
    (hn : n^2 < (productGrid s).card) (hs : Fintype.card (Vars G D) ≤ (productGrid s).card)
    {x : Vars G D → Omega} (h : Controlled x (productGrid s).card n b)
    (hx : x ∈ locus (equations G E) Omega)
    (hc : ∀ P ∈ conditions J, Cost (productGrid s).card d P)
    (hu : ∀ P ∈ conditions J, evaluate x P ≠ 0) :
    J.Presented n (orderExp b n) (valueExp n b d) := by
  refine Projection.descend ((mem_locus x).mp hx) (coordinates h hm hn hs) ?_ rfl
  intro j
  have hj := mem_image_of_mem (J.atSlot (universal G D)) (mem_univ j)
  rw [← at_slot J x j]
  exact h.value hm (hc _ hj) (hu _ hj)

end BeyondBox.ArithmeticChart
