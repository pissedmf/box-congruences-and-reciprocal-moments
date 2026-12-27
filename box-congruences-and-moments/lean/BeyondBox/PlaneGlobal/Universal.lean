module

public import BeyondBox.PlaneGlobal.Original

/-!
# Universal displacement series in the unscaled table entries
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.FibreFamily
open scoped Classical

namespace BeyondBox.PlaneGlobal

variable {k R S : Type} [Field k] [CommRing R] [CommRing S]
  {d E b m : ℕ}

def move (x : Slot m → R) (j : Fin 2) : PowerSeries R :=
  ∑ a : Fin (2*m+1), PowerSeries.C (x (j,a)) * PowerSeries.X^a.val

theorem move_at (x : Slot m → R) (j : Fin 2) (a : Fin (2*m+1)) :
    PowerSeries.coeff a.val (move x j) = x (j,a) := by
  rw [move,map_sum,sum_eq_single_of_mem a (mem_univ _)]
  · rw [PowerSeries.coeff_C_mul_X_pow,ite_eq_left rfl]
  intro i _ hi
  rw [PowerSeries.coeff_C_mul_X_pow,ite_eq_right (fun h => hi (Fin.ext h.symm))]

theorem move_after (x : Slot m → R) (j : Fin 2) {i : ℕ} (hi : 2*m < i) :
    PowerSeries.coeff i (move x j) = 0 := by
  rw [move,map_sum]
  apply sum_eq_zero
  intro a _
  rw [PowerSeries.coeff_C_mul_X_pow,ite_eq_right (by omega)]

theorem move_map (ψ : R →+* S) (x : Slot m → R) (j : Fin 2) :
    PowerSeries.map ψ (move x j) = move (ψ ∘ x) j := by
  simp only [move,map_sum,map_mul,map_pow,PowerSeries.map_C,PowerSeries.map_X,
    Function.comp_apply]

namespace LocalData

variable (G : LocalData k d E b)

def adjusted (φ : k →+* R) (y : Fin 2 → PowerSeries R) (i : Fin 2) :=
  PowerSeries.map φ (G.base i) + PowerSeries.X^b * y i

def response (φ : k →+* R) (y : Fin 2 → PowerSeries R) :=
  MvPolynomial.eval₂Hom (PowerSeries.map φ) (G.adjusted φ y) (Laurent.clear d b G.polynomial)

def universal (m : ℕ) :=
  G.response (MvPolynomial.C : k →+* MvPolynomial (Slot m) k) (move MvPolynomial.X)

def system (m : ℕ) : Set (MvPolynomial (Slot m) k) :=
  {P | ∃ i < m+(d+1)*b, P = PowerSeries.coeff i (G.universal m)}

theorem universal_map (φ : k →+* R) (x : Slot m → R) :
    PowerSeries.map (MvPolynomial.eval₂Hom φ x) (G.universal m) = G.response φ (move x) := by
  rw [universal,response,response,MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr _ _ rfl
  · ext z n
    simp only [RingHom.comp_apply,PowerSeries.coeff_map,MvPolynomial.eval₂Hom_C]
  funext j
  rw [adjusted,adjusted,map_add,map_mul,map_pow,PowerSeries.map_X,move_map,
    show MvPolynomial.eval₂Hom φ x ∘ MvPolynomial.X = x from
      funext (fun _ => MvPolynomial.eval₂Hom_X' _ _ _)]
  congr 1
  ext n
  rw [PowerSeries.coeff_map,PowerSeries.coeff_map,PowerSeries.coeff_map,
    MvPolynomial.eval₂Hom_C]

theorem systems (φ : k →+* R) (x : Slot m → R) :
    (∀ P ∈ G.system m, MvPolynomial.eval₂Hom φ x P = 0) ↔
    PowerSeries.X^(m+(d+1)*b) ∣ G.response φ (move x) := by
  rw [← G.universal_map φ x,PowerSeries.X_pow_dvd_iff]
  simp only [system,Set.mem_ofPred_eq,PowerSeries.coeff_map]
  constructor
  · exact fun h n hn => h _ ⟨n,hn,rfl⟩
  rintro h _ ⟨n,hn,rfl⟩
  exact h n hn

end LocalData

end BeyondBox.PlaneGlobal
