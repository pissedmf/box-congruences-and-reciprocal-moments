module

public import BeyondBox.CommonFrequency.Uniform
public import BeyondBox.CommonFrequency.Integer

/-!
# Translating the bounds to literal integer congruence counts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

open BeyondBox.MultiplierMoment

theorem translated_sum {β : Type*} [AddCommMonoid β] (z : ℤ) (n : ℕ) (f : ℤ → β) :
    ∑ i ∈ Ioc z (z+n), f i = ∑ i ∈ segmentN n, f (z+i) := by
  rw [← initial_sum n (fun i => f (z+i))]
  symm
  refine sum_bij' (fun i _ => z+i) (fun j _ => j-z) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    have := mem_initial.mp hi
    exact mem_Ioc.mpr (by omega)
  · intro j hj
    have := mem_Ioc.mp hj
    exact mem_initial.mpr (by omega)
  · intro i _
    omega
  · intro j _
    omega

variable {q u H K r : ℕ} [NeZero q] {z : ℤ} {C E : ℝ}

omit [NeZero q] in
theorem count_translated (hu : (u : ZMod q) = z) (y : ℤ) (a n L R : ℕ) :
    (F q a (Ioc z (z+n)) (Ioc y (y+L)) (initial R) : ℝ)/R =
      window (row (Ioc u (u+n)) R a) L (y : ZMod q) := by
  rw [F,← sum_boole,sum_product,window]
  simp only [translated_sum,initial_sum,sum_product,row,raw,← sum_boole,interval_sum,← sum_div]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm (s := segmentN R)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [← ZMod.intCast_eq_intCast_iff,Int.cast_mul,Int.cast_add,Int.cast_natCast,
    Nat.cast_add,hu]

theorem variance_translated (z : ℤ) (a : ℕ) (x : Choice) :
    V q (z : ZMod q).val a x =
      (∑ y : ZMod q, ((F q a (Ioc (z+x.i) (z+x.i+x.n))
         (Ioc (y.val:ℤ) ((y.val:ℤ)+x.L)) (initial x.R) : ℝ)/x.R -
        (x.n:ℝ)*x.L/q)^2)/q := by
  have h : (↑((z : ZMod q).val+x.i) : ZMod q) = ((z+x.i:ℤ) : ZMod q) := by
    rw [Nat.cast_add,ZMod.natCast_zmod_val,Int.cast_add,Int.cast_natCast]
  unfold V variance
  congr 1
  refine sum_congr rfl fun y _ => ?_
  rw [count_translated h,Int.cast_natCast,ZMod.natCast_zmod_val,div_mul_eq_mul_div]

theorem TwoTranslations.integer (h : TwoTranslations q H K r C E) :
    ∃ bad : Finset ℕ, (bad.card : ℝ) ≤ C ∧
      ∀ a < q, a.Coprime q → a ∉ bad →
      ∀ (z y : ℤ) (n L R : ℕ), n ≤ H → L ≤ H → r ≤ R → R ≤ K →
        |(F q a (Ioc z (z+n)) (Ioc y (y+L)) (initial R) : ℝ)/R -
          (n:ℝ)*L/q| < E * (H:ℝ)^2/q := by
  obtain ⟨bad,hbad,hg⟩ := h
  refine ⟨bad,hbad,?_⟩
  intro a ha hc hh z y n L R hn hL hr hK
  rw [count_translated (ZMod.natCast_zmod_val (z : ZMod q)),← div_mul_eq_mul_div]
  exact hg a ha hc hh _ n L R hn hL hr hK _


end BeyondBox.CommonFrequency
