module

public import BeyondBox.PlaneGlobal.Universal
public import BeyondBox.PlaneGlobal.Coordinates

/-!
# Terms above twice the contact length do not affect the frozen relations
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.PlaneDeformation BeyondBox.FibreFamily
open scoped Classical

namespace BeyondBox.PlaneGlobal

open FibreFamily.Laurent FibreFamily.Precision

variable {k : Type} [Field k] {γ : Fin 2 → ℝ} {δ ζ : ℝ} {d E L b m : ℕ}

namespace LocalData

variable (G : LocalData k d E b)

theorem original (y : Fin 2 → PowerSeries k) (hy : G.meets m y) :
    PowerSeries.X^(m+(d+1)*b) ∣ G.response (RingHom.id k) y := by
  apply (contact_iff _ G.total _).mpr
  have he : divided b (G.adjusted (RingHom.id k) y) =
      divided b G.base + (includeSeries k ∘ y) := by
    funext i
    rw [divided,adjusted,PowerSeries.map_id,map_add,map_mul,map_pow,mul_add,
      show includeSeries k PowerSeries.X = t k from rfl,
      inv_mul_cancel_left₀ (pow_ne_zero _ (t_ne_zero (K := k)))]
    rfl
  rw [he]
  exact hy

theorem truncate (x : Slot m → k) (hd : d*b ≤ m)
    (y : Fin 2 → PowerSeries k) (hy : G.meets m y)
    (hc : ∀ j, ∀ a : Fin (2*m+1), PowerSeries.coeff a.val (y j) = x (j,a)) :
    ∀ P ∈ G.system m, MvPolynomial.eval x P = 0 := by
  apply (G.systems (RingHom.id k) x).mpr
  let n := m+(d+1)*b
  have h (j) : series k n (G.adjusted (RingHom.id k) (move x) j) =
      series k n (G.adjusted (RingHom.id k) y j) := by
    have hp : PowerSeries.X^(2*m+1) ∣ move x j - y j := by
      rw [PowerSeries.X_pow_dvd_iff]
      intro i hi
      rw [map_sub,move_at x j ⟨i,hi⟩,hc j ⟨i,hi⟩,sub_self]
    rw [← sub_eq_zero,← map_sub,series_zero,adjusted,adjusted,add_sub_add_left_eq_sub,
      ← mul_sub]
    apply dvd_trans (b := PowerSeries.X^b * PowerSeries.X^(2*m+1)) _
      (mul_dvd_mul_left _ hp)
    rw [← pow_add]
    apply pow_dvd_pow
    unfold n
    rw [add_mul,one_mul]
    omega
  have hv := G.original y hy
  rw [← series_zero,response,MvPolynomial.map_eval₂Hom] at hv ⊢
  exact (MvPolynomial.eval₂Hom_congr rfl (funext h) rfl).trans hv

end LocalData

variable {T : Frozen k (Fin 2) γ δ}

theorem Original.relations (U : PlaneGlobal.Original T d E L ζ) (c : T.C)
    (z : Fin T.A.vars → k) (hz : z ∈ T.A.locus) :
    ∀ P ∈ (U.data c).system (T.m c), MvPolynomial.eval (entry T z c) P = 0 := by
  obtain ⟨y,hy,hc⟩ := U.contact z hz c
  exact (U.data c).truncate _ ((U.frozen c).le.trans (T.start c)) y hy
    (fun j i => hc j i (by omega))

end BeyondBox.PlaneGlobal
