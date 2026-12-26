module

public import BeyondBox.Eliminant.Harmonic

/-!
# Transporting the relative invariant to the original differential field
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BeyondBox.Taylor
open scoped Classical

namespace BeyondBox.Eliminant

variable {F E : Type} [Field F] [Field E] {m J N : ℕ}

variable [CharZero E] [IsAlgClosed E]
variable (f : Fin 2 → E[X]) {v : E[X]}

open Jet

variable [CharZero F] (φ : F →+* E) (G : Direction F)

def pair (J : ℕ) (D : Derivation ℤ F F) (z : Fin 2 → F) : Fin 2 → F[X] :=
  expansion D J ∘ z

def basePair (J : ℕ) : Fin 2 → E[X] :=
  fun i => (pair J G.delta G.XY i).map φ

def data (J : ℕ) (B : Derivation ℤ F F) := readPair J (pair J B G.XY)

omit [IsAlgClosed E] [CharZero F] [CharZero E] in
theorem change_cases (hJ : 0 < J) (B : Derivation ℤ F F) :
    let v := (changeOf G B J).map φ
    v.eval 0 = 0 ∧ v.coeff 1 = φ (B G.X) ∧ (v.coeff 1 ≠ 0 ∨ v = 0) := by
  dsimp only
  rw [coeff_map,first _ _ hJ,← coeff_zero_eq_eval_zero,coeff_map,
    coeff_zero_eq_eval_zero,pointed,map_zero]
  refine ⟨rfl,rfl,?_⟩
  by_cases h : B G.X = 0
  · right
    rw [changeOf,fixed h,sub_self,Polynomial.map_zero]
  exact Or.inl (fun he => h (φ.injective (he.trans (map_zero φ).symm)))

omit [IsAlgClosed E] [CharZero E] in
theorem transport {B : Derivation ℤ F F} (hB : B ∈ G.allowed) :
    φ ∘ data G J B =
      readPair J (compose (basePair φ G J) ((changeOf G B J).map φ)) := by
  funext i
  have ht : G.Tangent (G.XY i.1) := by
    unfold Direction.XY
    split
    · exact G.horizontal
    exact G.vertical
  have he := (chain G hB ht (le_refl J)).map φ
  rw [map_comp] at he
  have hc := same_iff.mp he i.2.val (Nat.le_of_lt_succ i.2.isLt)
  rw [coeff_map] at hc
  exact hc

omit [IsAlgClosed E] in
theorem reflect (P : MvPolynomial (Params J) ℚ) (x : Params J → F) :
    φ (value P x) = value P (φ ∘ x) := by
  rw [value,MvPolynomial.map_eval₂Hom,value]
  exact MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) rfl rfl

omit [IsAlgClosed E] [CharZero F] [CharZero E] in
theorem base_data : φ ∘ data G J G.delta = readPair J (basePair φ G J) := by
  funext i
  rw [readPair,basePair,coeff_map]
  rfl

theorem descend (hr : Family.Projection E)
    (hJ : 0 < J) (hp : 0 < N) (hN : ∀ j, 0 < j → j ≤ J → j ∣ N) :
    lowPair (basePair φ G J) m J ∨
    ∃ P : MvPolynomial (Params J) ℚ, P.totalDegree ≤ cost J m N ∧
      value P (data G J G.delta) ≠ 0 ∧
      ∀ B ∈ G.allowed, value P (data G J B) =
        value P (data G J G.delta) * (B G.X) ^ weight J N := by
  rcases alternative (m := m) (basePair φ G J) hr hJ hp hN with h|⟨P,hP,hx,he⟩
  · exact Or.inl h
  right
  refine ⟨P,hP,?_,?_⟩
  · intro hz
    apply hx
    rw [← base_data,← reflect,hz,map_zero]
  intro B hB
  obtain ⟨h₀,h₁,ha⟩ := change_cases φ G hJ B
  apply φ.injective
  rw [map_mul,map_pow,reflect,reflect,base_data,transport _ _ hB,he _ h₀ ha,h₁]

end BeyondBox.Eliminant
