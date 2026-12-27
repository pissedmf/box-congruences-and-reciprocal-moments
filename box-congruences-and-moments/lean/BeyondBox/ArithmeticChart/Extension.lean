module

public import BeyondBox.ArithmeticChart.Tower
public import BeyondBox.ArithmeticChart.Univariate

/-!
# Adjoining the recovered coordinate with a uniform height exponent
-/

@[expose] public section

noncomputable section

open Finset Module Polynomial
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {σ F L : Type*} [Field F] [Field L]
  {m M n N d b a : ℕ}

theorem change_field (u : F →+* L) (x : σ → F) (P : OneVar σ) :
    fibre (u ∘ x) P = (fibre x P).map u := by
  have he : u.comp (evaluate x) = evaluate (u ∘ x) := by
    apply RingHom.ext
    intro p
    rw [RingHom.comp_apply,evaluate,evaluate,MvPolynomial.map_eval₂Hom,
      RingHom.ext_int (u.comp (Int.castRingHom F)) (Int.castRingHom L)]
    rfl
  rw [fibre,fibre,Polynomial.map_map,he]

variable {v : Fin m → AlgebraicClosure ℚ} {w : AlgebraicClosure ℚ}
  {H : OneVar (Fin m)}

/-- For the last-coordinate relation, clear the same power of the old
denominator in every coefficient. This preserves its specialized degree. -/
theorem clear_relation {K : IntermediateField ℚ (AlgebraicClosure ℚ)} [FiniteDimensional ℚ K]
    {y : Fin m → K} (hy : Sized y M n b N) (hM : 2 ≤ M) (hs : Short M a H)
    (hz : (fibre (algebraMap K (AlgebraicClosure ℚ) ∘ y) H).eval w = 0) :
    ∃ P : K[X], P.natDegree = (fibre (algebraMap K (AlgebraicClosure ℚ) ∘ y) H).natDegree ∧
      aeval w P = 0 ∧ ∀ j, Limited M ((b+1)*a) (P.coeff j) := by
  let g := algebraMap K (AlgebraicClosure ℚ)
  have hn : (N:K)^a ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hy.pos.ne')
  refine ⟨C ((N:K)^a) * fibre y H,?_,?_,?_⟩
  · rw [natDegree_C_mul hn,change_field,natDegree_map_eq_of_injective g.injective]
  · rw [map_mul,← eval_map_algebraMap (fibre y H),← change_field,hz,mul_zero]
  · intro j
    rw [coeff_C_mul,fibre_coeff]
    exact hy.cleared hM (hs j)

theorem Controlled.adjoin (h : Controlled v M n b) (hM : 2 ≤ M) (hs : Short M a H)
    (hp : 0 < (fibre v H).natDegree) (hd : (fibre v H).natDegree ≤ d)
    (hw : (fibre v H).eval w = 0) :
    Controlled (Fin.cons w v) M (n*d) (towerExp n b d a) := by
  obtain ⟨K,hK,y,N,hy,rfl⟩ := h
  obtain ⟨P,he,hz,hc⟩ := clear_relation hy hM hs hw
  rw [← he] at hp hd
  have hn : P ≠ 0 := by rintro rfl; simp at hp
  have hi : IsIntegral K w := IsAlgebraic.isIntegral ⟨P,hn,hz⟩
  let : FiniteDimensional K (Adj K w) := IntermediateField.adjoin.finiteDimensional hi
  let hL : FiniteDimensional ℚ (Adj K w) := FiniteDimensional.trans ℚ K (Adj K w)
  have ht : finrank ℚ (Adj K w) ≤ n*d := by
    rw [← finrank_mul_finrank ℚ K (Adj K w)]
    apply Nat.mul_le_mul hy.degree
    rw [Adj,IntermediateField.adjoin.finrank hi]
    exact (natDegree_le_of_dvd (minpoly.dvd K w hz) hn).trans hd
  obtain ⟨D,hD⟩ := hy.insert hM ht (separate_adjoin K w hy) hp hd hc (adjoin_eval K w hz)
  refine ⟨(Adj K w).restrictScalars ℚ,hL,prepend (generator K w) y,D,hD,?_⟩
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp only [prepend,Function.comp_apply,Fin.cons_succ];rfl

theorem Controlled.reindex {τ : Type*} {x : σ → AlgebraicClosure ℚ}
    (h : Controlled x M n b) (e : τ ≃ σ) : Controlled (x ∘ e) M n b := by
  obtain ⟨K,hK,y,N,hy,rfl⟩ := h
  refine ⟨K,hK,y ∘ e,N,⟨hy.degree,?_,hy.pos,hy.bound,fun j => hy.entry _⟩,rfl⟩
  intro μ ν he
  apply hy.separates
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  exact he i

end BeyondBox.ArithmeticChart
