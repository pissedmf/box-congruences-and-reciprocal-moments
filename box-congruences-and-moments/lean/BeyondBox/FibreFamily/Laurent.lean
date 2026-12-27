module

public import BeyondBox.FibreFamily.Weighted
public import Mathlib.RingTheory.LaurentSeries

/-!
# Order on Laurent series and clearing a common pole of a plane equation
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {K k : Type} [Field K] [Field k] {a b n d : ℕ}

namespace Laurent

abbrev includeSeries (K : Type) [Field K] : PowerSeries K →+* LaurentSeries K :=
  HahnSeries.ofPowerSeries ℤ K

def t (K : Type) [Field K] : LaurentSeries K := includeSeries K PowerSeries.X

theorem t_ne_zero : t K ≠ 0 :=
  (map_ne_zero_iff (includeSeries K) HahnSeries.ofPowerSeries_injective).mpr PowerSeries.X_ne_zero

def order (f : LaurentSeries K) (n : ℕ) : Prop :=
  ∀ i : ℤ, i < n → f.coeff i = 0

theorem shift {q : PowerSeries K} {f : LaurentSeries K}
    (he : includeSeries K q = t K ^ a * f) :
    PowerSeries.X^(a+n) ∣ q ↔ order f n := by
  have hc (i : ℤ) : (includeSeries K q).coeff (i+a) = f.coeff i := by
    rw [he,t,← map_pow,HahnSeries.ofPowerSeries_X_pow,HahnSeries.coeff_single_mul_add,one_mul]
  rw [PowerSeries.X_pow_dvd_iff]
  constructor
  · intro h i hi
    rw [← hc i]
    by_cases ha : 0 ≤ i+(a:ℤ)
    · obtain ⟨j,hj⟩ : ∃ j : ℕ, i+(a:ℤ) = j := ⟨(i+a).toNat,by omega⟩
      rw [hj,HahnSeries.ofPowerSeries_apply_coeff]
      exact h j (by omega)
    rw [includeSeries,HahnSeries.ofPowerSeries_apply,HahnSeries.embDomain_of_notMem_range]
    rintro ⟨j,hj⟩
    rw [Nat.castOrderEmbedding_apply] at hj
    omega
  intro h j hj
  have hl := hc ((j:ℤ)-a)
  rw [sub_add_cancel,HahnSeries.ofPowerSeries_apply_coeff] at hl
  exact hl.trans (h _ (by omega))

def clear (d b : ℕ) (P : Plane (PowerSeries k)) : Plane (PowerSeries k) :=
  ∑ e ∈ P.support, MvPolynomial.monomial e
    (P.coeff e * PowerSeries.X^((d-(e 0+e 1))*b))

theorem coeff (P : Plane (PowerSeries k)) (e : Fin 2 →₀ ℕ) :
    (clear d b P).coeff e = P.coeff e * PowerSeries.X^((d-(e 0+e 1))*b) := by
  rw [clear,MvPolynomial.coeff_sum,sum_eq_single e]
  · rw [MvPolynomial.coeff_monomial,ite_eq_left rfl]
  · intro e' _ hn
    rw [MvPolynomial.coeff_monomial,ite_eq_right hn.symm]
  intro he
  rw [MvPolynomial.coeff_monomial,ite_eq_left rfl,MvPolynomial.notMem_support_iff.mp he,zero_mul]

theorem degree (P : Plane (PowerSeries k)) :
    (clear d b P).totalDegree ≤ P.totalDegree := by
  apply MvPolynomial.totalDegree_le_of_support_subset
  intro e he
  apply MvPolynomial.mem_support_iff.mpr
  intro hz
  exact MvPolynomial.mem_support_iff.mp he (by rw [coeff,hz,zero_mul])

def embed (φ : k →+* K) := (includeSeries K).comp (PowerSeries.map φ)

theorem map_X (φ : k →+* K) : embed φ PowerSeries.X = t K := by
  rw [embed,RingHom.comp_apply,PowerSeries.map_X]
  rfl

def equation (φ : k →+* K) (b : ℕ) (P : Plane (PowerSeries k)) : Plane (LaurentSeries K) :=
  MvPolynomial.C (t K^b)⁻¹ * P.map (embed φ)

theorem expansion (φ : k →+* K) {P : Plane (PowerSeries k)} (h : P.totalDegree ≤ d) :
    (clear d b P).map (embed φ) = MvPolynomial.C (t K^((d+1)*b)) *
      weighted (RingHom.id _) (t K^b)⁻¹ (equation φ b P) := by
  apply MvPolynomial.ext
  intro e
  rw [MvPolynomial.coeff_map,coeff,MvPolynomial.coeff_C_mul,weighted.coefficient,
    RingHom.id_apply,equation,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map,
    map_mul,map_pow,map_X]
  by_cases he : e ∈ P.support
  · have hd := (MvPolynomial.le_totalDegree he).trans h
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl),Fin.sum_univ_two] at hd
    have hn : (d+1)*b = (d-(e 0+e 1))*b + b + b*(e 0+e 1) := by
      calc
        _ = (d-(e 0+e 1)+(e 0+e 1)+1)*b := by rw [Nat.sub_add_cancel hd]
        _ = _ := by ring
    rw [hn,pow_add,pow_add,pow_mul (t K) b]
    have ht := t_ne_zero (K := K)
    field_simp
    rw [one_div,mul_assoc,← mul_pow,mul_inv_cancel₀ (pow_ne_zero b ht),one_pow,mul_one]
  rw [MvPolynomial.notMem_support_iff.mp he,map_zero]
  ring

end Laurent

end BeyondBox.FibreFamily
