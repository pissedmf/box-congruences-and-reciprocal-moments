module

public import BeyondBox.Taylor.Equation
public import Mathlib.RingTheory.PowerSeries.Basic
public import BeyondBox.CurveValuation.Transport
public import BeyondBox.Eliminant.Solution

@[expose] public section

noncomputable section

section

/-!
# The full Taylor homomorphism of the varying derivation
-/

open PowerSeries Finset BeyondBox.Jet
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F : Type} [Field F] (D : Derivation ℤ F F)

def expSeries (x : F) : F⟦X⟧ := mk fun n => jet D n x / (n.factorial : F)

theorem expCoeff (x : F) (n : ℕ) :
    coeff n (expSeries D x) = jet D n x / (n.factorial : F) := by
  rw [expSeries,coeff_mk]

theorem read (x : F) {n k : ℕ} (hn : n ≤ k) :
    coeff n (expSeries D x) = (Taylor.expansion D k x).coeff n :=
  (expCoeff D x n).trans (Taylor.coeff _ _ hn).symm

theorem fixed (x : F) (h : D x = 0) : expSeries D x = C x := by
  ext n
  rw [read D x (le_refl n),Taylor.fixed h,Polynomial.coeff_C,coeff_C]

theorem at_origin (x : F) : constantCoeff (expSeries D x) = x := by
  rw [← coeff_zero_eq_constantCoeff,read D x (le_refl 0),Polynomial.coeff_zero_eq_eval_zero,
    Taylor.zero]

theorem velocity (x : F) : coeff 1 (expSeries D x) = D x := by
  rw [expCoeff]
  simp [step]

variable [CharZero F]

def exponential : F →+* F⟦X⟧ where
  toFun := expSeries D
  map_zero' := by rw [fixed D _ (map_zero _),map_zero]
  map_one' := by rw [fixed D _ (Derivation.map_one_eq_zero _),map_one]
  map_add' x y := by
    ext n
    rw [read D _ (le_refl n),Taylor.plus,Polynomial.coeff_add,map_add,
      read D _ (le_refl n),read D _ (le_refl n)]
  map_mul' x y := by
    ext n
    rw [read D _ (le_refl n),Taylor.same_iff.mp (Taylor.product D x y (le_refl n)) n le_rfl,
      Polynomial.coeff_mul,coeff_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_antidiagonal] at hi
    rw [read D x (show i.1 ≤ n by omega),read D y (show i.2 ≤ n by omega)]

theorem exact_relation {σ : Type} (x : σ → F) (H : MvPolynomial σ F)
    (hc : ∀ e, D (H.coeff e) = 0) :
    MvPolynomial.aeval (expSeries D ∘ x) H = exponential D (MvPolynomial.eval x H) := by
  rw [MvPolynomial.eval_eq,map_sum]
  simp only [map_mul,map_prod,map_pow]
  rw [MvPolynomial.aeval_def,MvPolynomial.eval₂_eq]
  refine sum_congr rfl fun e _ => ?_
  rw [show exponential D (H.coeff e) = C (H.coeff e) from fixed D _ (hc e)]
  rfl

end BeyondBox.CurveValuation

end

section

/-!
# Selecting a relation smooth at the moving point
-/

open MvPolynomial BeyondBox.Jet BeyondBox.Eliminant
open scoped Classical

namespace BeyondBox.CurveValuation

variable {F : Type} [Field F] [CharZero F]

omit [CharZero F] in
theorem linear_part {x : Fin 2 → F} {z : Fin 2 → PowerSeries F}
    (hz : ∀ i, PowerSeries.constantCoeff (z i) = x i) (P : Plane F) :
    PowerSeries.coeff 1 (aeval z P) =
      eval x (pderiv 0 P) * PowerSeries.coeff 1 (z 0) +
      eval x (pderiv 1 P) * PowerSeries.coeff 1 (z 1) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C,pderiv_C,pderiv_C,map_zero,zero_mul,zero_mul,zero_add]
    exact PowerSeries.coeff_C_of_ne_zero one_ne_zero
  | add p q h g =>
    simp only [map_add,h,g]
    ring
  | mul_X p i h =>
    rw [map_mul,aeval_X,PowerSeries.coeff_one_mul,atConstant hz,h,hz,pderiv_mul,pderiv_mul]
    have hcase : i = 0 ∨ i = 1 := by omega
    rcases hcase with rfl|rfl <;> simp <;> ring

theorem nonconstant (P : Plane F) (hP : P ≠ 0) (x : Fin 2 → F) (hx : eval x P = 0) :
    0 < P.totalDegree ∧ ∃ i, pderiv i P ≠ 0 := by
  have hp : 0 < P.totalDegree := by
    by_contra! h
    have he := totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero h)
    rw [he,eval_C] at hx
    exact hP (he.trans (by rw [hx,map_zero]))
  refine ⟨hp,?_⟩
  by_contra! hd
  apply hp.ne'
  rw [totalDegree_eq_zero_iff_eq_C]
  ext m
  rw [coeff_C]
  split
  · next h => rw [h]
  next h =>
    obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr h
    have hm : Finsupp.single i 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    let n := m - Finsupp.single i 1
    have he := coeff_pderiv (i := i) P n
    rw [hd,show n + Finsupp.single i 1 = m from tsub_add_cancel_of_le hm] at he
    change (0 : F) = _ at he
    exact (mul_eq_zero.mp he.symm).resolve_right (by exact_mod_cast Nat.succ_ne_zero (n i))

variable (G : Direction F)

def motion (i : Fin 2) := expSeries G.main (G.XY i)

omit [CharZero F] in
theorem initial (i : Fin 2) : PowerSeries.constantCoeff (motion G i) = G.XY i :=
  at_origin _ _

omit [CharZero F] in
theorem moves : PowerSeries.coeff 1 (motion G 0) ≠ 0 := (velocity G.main G.X).symm ▸ G.active

theorem lies {P : Plane F} {d : ℕ} (h : relations G d P) :
    aeval (motion G) P = 0 := by
  have hc (e) : G.main (P.coeff e) = 0 := by rw [← G.normalize,h.2.1,mul_zero]
  change aeval (expSeries G.main ∘ G.XY) P = 0
  rw [exact_relation _ _ _ hc,h.2.2,map_zero]

def Small (d : ℕ) (P : Plane F) :=
    P ≠ 0 ∧ relations G d P ∧ ∀ e, P.coeff e ∈ G.coeffs

omit [CharZero F] in
theorem derivative_relation {P : Plane F} {d : ℕ}
    (hp : Small G d P) (i : Fin 2) (hi : pderiv i P ≠ 0)
    (he : eval G.XY (pderiv i P) = 0) : Small G (d-1) (pderiv i P) := by
  refine ⟨hi,⟨Smooth.diff_le hp.2.1.1 i,?_,he⟩,?_⟩
  · intro e
    rw [coeff_pderiv,Derivation.leibniz,hp.2.1.2.1,map_add G.delta,
      Derivation.map_one_eq_zero,Derivation.map_natCast]
    simp
  intro e
  rw [coeff_pderiv]
  exact G.coeffs.mul_mem (hp.2.2 _) (G.coeffs.add_mem (natCast_mem G.coeffs _) G.coeffs.one_mem)

theorem smooth {d : ℕ} (h : ∃ P, Small G d P) :
    ∃ P, Small G d P ∧ eval G.XY (pderiv 1 P) ≠ 0 := by
  have hex : ∃ n, ∃ P, Small G n P := ⟨d,h⟩
  obtain ⟨P,hP⟩ := Nat.find_spec hex
  obtain ⟨hd,i,hi⟩ := nonconstant P hP.1 _ hP.2.1.2.2
  refine ⟨P,⟨hP.1,⟨hP.2.1.1.trans (Nat.find_min' hex h),hP.2.1.2⟩,hP.2.2⟩,?_⟩
  intro hz
  have he : eval G.XY (pderiv i P) = 0 := by
    have hh := linear_part (initial G) P
    rw [lies G hP.2.1,map_zero,hz,zero_mul,add_zero] at hh
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · exact (mul_eq_zero.mp hh.symm).resolve_right (moves G)
    exact hz
  have hn := hd.trans_le hP.2.1.1
  exact Nat.find_min hex (Nat.sub_lt hn one_pos) ⟨_,derivative_relation G hP i hi he⟩

end BeyondBox.CurveValuation

end
