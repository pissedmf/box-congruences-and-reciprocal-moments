module

public import BeyondBox.PlaneGlobal.Universal

/-!
# The coefficient equations have total degree at most the plane degree
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.FibreFamily
open scoped Classical

namespace BeyondBox.PlaneGlobal

variable {ι k : Type} [Field k] {m d b E : ℕ}

def Bounded (f : PowerSeries (MvPolynomial ι k)) (d : ℕ) :=
  ∀ a, (PowerSeries.coeff a f).totalDegree ≤ d

namespace Bounded

variable {p q : PowerSeries (MvPolynomial ι k)} {e : ℕ}

theorem add (hp : Bounded p d) (hq : Bounded q e) : Bounded (p+q) (max d e) := by
  intro i
  rw [map_add]
  exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max (hp i) (hq i))

theorem mul (hp : Bounded p d) (hq : Bounded q e) : Bounded (p*q) (d+e) := by
  intro i
  rw [PowerSeries.coeff_mul]
  apply MvPolynomial.totalDegree_finsetSum_le
  exact fun a _ => (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (hp a.1) (hq a.2))

theorem constant (p : PowerSeries k) :
    Bounded (PowerSeries.map (MvPolynomial.C : k →+* MvPolynomial ι k) p) 0 := by
  intro i
  rw [PowerSeries.coeff_map,MvPolynomial.totalDegree_C]

theorem pow (hp : Bounded p d) (n : ℕ) : Bounded (p^n) (n*d) := by
  induction n with
  | zero =>
    rw [pow_zero,zero_mul]
    simpa only [map_one] using constant (ι := ι) (1 : PowerSeries k)
  | succ n ih =>
    rw [pow_succ,Nat.succ_mul]
    exact ih.mul hp

end Bounded

namespace LocalData

variable (G : LocalData k d E b)

theorem linear_series (m : ℕ) (j : Fin 2) :
    Bounded (G.adjusted (MvPolynomial.C : k →+* MvPolynomial (Slot m) k)
      (move MvPolynomial.X) j) 1 := by
  have hm : Bounded (move (MvPolynomial.X : Slot m → MvPolynomial (Slot m) k) j) 1 := by
    intro i
    by_cases hi : i < 2*m+1
    · rw [move_at _ j ⟨i,hi⟩,MvPolynomial.totalDegree_X]
    rw [move_after _ j (show 2*m < i by omega),MvPolynomial.totalDegree_zero]
    exact zero_le_one
  have hx : Bounded ((PowerSeries.X : PowerSeries (MvPolynomial (Slot m) k))^b) 0 := by
    simpa only [map_pow,PowerSeries.map_X] using
      Bounded.constant (ι := Slot m) ((PowerSeries.X : PowerSeries k)^b)
  exact (Bounded.constant _).add (hx.mul hm)

theorem degree (m : ℕ) : Bounded (G.universal m) d := by
  intro i
  rw [universal,response,MvPolynomial.coe_eval₂Hom,MvPolynomial.eval₂_eq',
    map_sum]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro e he
  rw [Fin.prod_univ_two]
  have hd := (MvPolynomial.le_totalDegree he).trans
    ((Laurent.degree _).trans G.total)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at hd
  have hm := ((G.linear_series m 0).pow (e 0)).mul ((G.linear_series m 1).pow (e 1))
  exact ((Bounded.mul (Bounded.constant _) hm) i).trans (by simpa using hd)

theorem system_degree (m : ℕ) : ∀ P ∈ G.system m, P.totalDegree ≤ d := by
  rintro _ ⟨i,_,rfl⟩
  exact G.degree m i

end LocalData

end BeyondBox.PlaneGlobal
