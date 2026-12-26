module

public import BeyondBox.Jet.Relation
public import BeyondBox.Osculation.Order

/-!
# Jets as polynomial congruences
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.Jet
open scoped Classical

namespace BeyondBox.Taylor

variable {F : Type*} [Field F] {n m J : ℕ} {p q x y : F[X]}

abbrev cut (n : ℕ) (F : Type*) [Field F] :=
  Ideal.Quotient.mk (Ideal.span ({(X:F[X])^(n+1)} : Set F[X]))

def Same (n : ℕ) (p q : F[X]) : Prop := cut n F p = cut n F q

theorem same : Same n p q ↔ X^(n+1) ∣ p-q := by
  rw [Same,cut,Ideal.Quotient.eq,Ideal.mem_span_singleton]

theorem same_iff : Same n p q ↔ ∀ i ≤ n, p.coeff i = q.coeff i := by
  simp only [same,X_pow_dvd_iff,Nat.lt_succ_iff,coeff_sub,sub_eq_zero]

namespace Same

@[refl] theorem refl (p : F[X]) : Same n p p := rfl
@[symm] theorem symm (h : Same n p q) : Same n q p := Eq.symm h
theorem trans (h : Same n p q) (g : Same n q x) : Same n p x := Eq.trans h g

theorem mono (h : Same n p q) (hn : m ≤ n) : Same m p q :=
  same_iff.mpr fun i hi => same_iff.mp h i (hi.trans hn)

theorem add (h : Same n p q) (g : Same n x y) : Same n (p+x) (q+y) := by
  unfold Same at *
  rw [map_add,map_add,h,g]

theorem sub (h : Same n p q) (g : Same n x y) : Same n (p-x) (q-y) := by
  unfold Same at *
  rw [map_sub,map_sub,h,g]

theorem mul (h : Same n p q) (g : Same n x y) : Same n (p*x) (q*y) := by
  unfold Same at *
  rw [map_mul,map_mul,h,g]

theorem comp (h : Same n p q) (hx : x.eval 0 = 0) : Same n (p.comp x) (q.comp x) := by
  obtain ⟨r,hr⟩ := same.mp h
  rw [same,← sub_comp,hr,mul_comp,pow_comp,X_comp]
  apply dvd_mul_of_dvd_left
  apply pow_dvd_pow_of_dvd
  rwa [X_dvd_iff,coeff_zero_eq_eval_zero]

theorem map {E : Type*} [Field E] (h : Same n p q) (f : F →+* E) :
    Same n (p.map f) (q.map f) := by
  rw [same_iff]
  intro i hi
  rw [coeff_map,coeff_map,same_iff.mp h i hi]

theorem exact_of_degree (h : Same n p 0) (hd : p.natDegree ≤ n) : p = 0 := by
  ext i
  by_cases hi : i ≤ n
  · exact same_iff.mp h i hi
  rw [coeff_zero,coeff_eq_zero_of_natDegree_lt (by omega)]

theorem integrate [CharZero F] (hz : p.eval 0 = q.eval 0)
    (h : Same n (derivative p) (derivative q)) : Same (n+1) p q := by
  rw [same_iff]
  rintro (_|i) hi
  · rwa [coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]
  have he := same_iff.mp h i (by omega)
  rw [coeff_derivative,coeff_derivative] at he
  exact mul_right_cancel₀ (by exact_mod_cast Nat.succ_ne_zero i) he

theorem origin (hz : p.eval 0 = q.eval 0) : Same 0 p q := by
  rw [same_iff]
  simpa only [Nat.le_zero,forall_eq,coeff_zero_eq_eval_zero] using hz

end Same

end BeyondBox.Taylor
