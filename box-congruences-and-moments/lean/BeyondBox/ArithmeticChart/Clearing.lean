module

public import BeyondBox.ArithmeticChart.Height

/-!
# A bounded integral multiple of the inverse leading coefficient
-/

@[expose] public section

noncomputable section

open Finset Polynomial Module
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {K L : Type*} [Field K] [Algebra ℚ K] [Field L] [Algebra ℚ L]
  {M n b d : ℕ} {x : K}

theorem Limited.map [Algebra K L] [IsScalarTower ℚ K L] (hx : Limited M b x) :
    Limited M b (algebraMap K L x) :=
  ⟨hx.integral.map (IsScalarTower.toAlgHom ℤ K L),fun τ => hx.size (τ.comp (IsScalarTower.toAlgHom ℚ K L))⟩

theorem Limited.neg (hx : Limited M b x) : Limited M b (-x) := by
  refine ⟨hx.integral.neg,fun τ => ?_⟩
  rw [map_neg,norm_neg]
  exact hx.size τ

theorem Limited.sum {ι : Type*} (hM : 2 ≤ M) (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, Limited M b (f i)) : Limited M (b+s.card) (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty]
    simpa using (Limited.nat (L := K) (M := M) (b := b) (a := 0) (Nat.zero_le _))
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,← Nat.add_assoc]
    exact Limited.add hM ((hf i (mem_insert_self _ _)).mono hM (Nat.le_add_right _ _))
      (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem Limited.eval_int (hx : Limited M b x) (hM : 2 ≤ M)
    {P : ℤ[X]} (hn : P.natDegree ≤ n) (hc : ∀ i, (P.coeff i).natAbs ≤ M^d) :
    Limited M (d+b*n+(n+1)) (P.eval₂ (Int.castRingHom K) x) := by
  rw [eval₂_eq_sum_range' _ (Nat.lt_succ_of_le hn)]
  have hu := Limited.sum (b := d+b*n) hM (range (n+1))
    (fun j => (P.coeff j : K) * x^j) (fun j hj =>
      (Limited.int (hc j)).mul ((hx.pow j).mono hM
        (Nat.mul_le_mul_left b (Nat.le_of_lt_succ (mem_range.mp hj)))))
  rw [card_range] at hu
  exact hu

def reciprocalExp (n b : ℕ) := (b+1)*n + b*n + (n+1)

/-- Evaluating the minimal polynomial with its constant term deleted
and divided by X gives the multiplier explicitly. -/
theorem Limited.inverse [FiniteDimensional ℚ K] (hx : Limited M b x) (hM : 2 ≤ M)
    (hn : finrank ℚ K ≤ n) (hne : x ≠ 0) :
    ∃ D : ℕ, 0 < D ∧ D ≤ M^((b+1)*n) ∧
      ∃ t : K, Limited M (reciprocalExp n b) t ∧ (D:K) = t*x := by
  let P := minpoly ℤ x
  let g := Int.castRingHom K
  let t := P.divX.eval₂ g x
  have hh := integer_bound hM hn hx.integral hx.size
  have hd : P.divX.natDegree ≤ n :=
    (natDegree_divX_le (p := P)).trans ((integral_degree hx.integral).trans hn)
  have ht : Limited M (reciprocalExp n b) t :=
    hx.eval_int hM hd (fun i => by rw [coeff_divX];exact hh _)
  have he : t*x+(P.coeff 0:K) = 0 := by
    have hv : P.eval₂ g x = 0 := minpoly.aeval ℤ x
    have h := congrArg (fun Q : ℤ[X] => Q.eval₂ g x) (divX_mul_X_add P)
    change (P.divX * X + C (P.coeff 0)).eval₂ g x = _ at h
    rw [eval₂_add,eval₂_mul,eval₂_X,eval₂_C,hv] at h
    exact h
  refine ⟨(P.coeff 0).natAbs,integral_constant hx.integral hne,hh 0,?_⟩
  rcases le_total 0 (P.coeff 0) with h|h
  · refine ⟨-t,ht.neg,?_⟩
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h,neg_mul]
    rw [eq_neg_iff_add_eq_zero,add_comm]; exact he
  · refine ⟨t,ht,?_⟩
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos h,Int.cast_neg]
    symm
    rw [eq_neg_iff_add_eq_zero]; exact he

end BeyondBox.ArithmeticChart
