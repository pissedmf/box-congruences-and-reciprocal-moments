module

public import BeyondBox.Series.Polynomial

/-!
# Normalization of a bounded power series

If a coefficient has negative order it bounds the required radius
strictly away from one. Only finitely many coefficients then matter.
-/

@[expose] public section

noncomputable section

open Finset PowerSeries BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Series

variable {F : Type*} [Field F] {D : Scale F} {x y B : F⟦X⟧} {a b c q r : ℝ}

variable [IsAlgClosed F]

def Disc (D : Scale F) (x : F⟦X⟧) (t : F) : Prop :=
  D.high t 0 ∧ High D (rescale t x) 0 ∧ ∃ i, D.Exact (coeff i (rescale t x)) 0

omit [IsAlgClosed F] in
theorem exact_one (D : Scale F) : D.Exact 1 0 :=
  ⟨one_ne_zero,D.one,by rw [inv_one,neg_zero]; exact D.one⟩

theorem radius (hD : RealOrders D) (hx : Bdd D x)
    (hz : constantCoeff x = 0) (ho : coeff 1 x = 1) :
    ∃ t, Disc D x t := by
  by_cases hg : High D x 0
  · refine ⟨1,D.one,?_,1,?_⟩
    · intro i
      rw [coeff_rescale,one_pow,one_mul]
      exact hg i
    rw [coeff_rescale,ho,one_pow,one_mul]
    exact exact_one D
  obtain ⟨a,ha⟩ := hx
  obtain ⟨n,hn⟩ := not_forall.mp (show ¬∀ i, D.high (coeff i x) 0 from hg)
  have h₀ : coeff n x ≠ 0 := fun h => hn (by rw [h]; exact D.zero _)
  obtain ⟨v,hv⟩ := hD _ h₀
  have hv' := lt_of_not_ge (fun h => hn (hv.iff.mpr h))
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff,hz] at h₀
    contradiction
  | succ n =>
    let q := -v / ((n:ℝ)+1)
    have hq : 0 < q := div_pos (neg_pos.mpr hv') (by positivity)
    obtain ⟨N,hN⟩ := exists_nat_gt (-a/q)
    let K := N+n+1
    let u (j : Unit × Fin K) := coeff (j.2.val+1) x
    let j : Unit × Fin K := ((),⟨n,by unfold K; omega⟩)
    obtain ⟨t,ht,k,hk⟩ := Systems.scale D.ring u ⟨j,h₀⟩
    obtain ⟨r,hr⟩ := hD t (by
      intro he
      rw [he,zero_pow (Nat.succ_ne_zero _),mul_zero] at hk
      exact zero_ne_one hk)
    have hb : q ≤ r := by
      have h₁ : D.high (coeff (n+1) x * t^(n+1)) 0 := (D.integral _).mpr (ht j)
      have h₂ := (hv.mul (hr.pow (n+1))).bound h₁
      rw [Nat.cast_succ] at h₂
      exact (div_le_iff₀ (by positivity)).mpr (by linarith)
    refine ⟨t,hr.iff.mpr (hq.le.trans hb),?_,k.2.val+1,?_⟩
    · intro i
      rw [coeff_rescale,mul_comm]
      cases i with
      | zero => rw [coeff_zero_eq_constantCoeff,hz,zero_mul]; exact D.zero _
      | succ i =>
        by_cases hi : i < K
        · exact (D.integral _).mpr (ht ((),⟨i,hi⟩))
        have h₁ := (div_lt_iff₀ hq).mp hN
        have h₂ : (N:ℝ) ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast (by unfold K at hi; omega : N ≤ i+1)
        have h₃ := mul_le_mul h₂ hb hq.le (by positivity)
        exact D.lower (D.mul (ha _) (hr.pow _).high) (by linarith)
    rw [coeff_rescale,mul_comm,show coeff (k.2.val+1) x * t^(k.2.val+1) = 1 from hk]
    exact exact_one D

end BeyondBox.Series
