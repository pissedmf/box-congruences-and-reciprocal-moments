module

public import BeyondBox.MomentGeometry.Charts

/-!
# A logarithmic top form forbids a moving determinant
-/

@[expose] public section

noncomputable section

open Finset Polynomial Matrix BeyondBox.Jacobian
open scoped Classical

namespace BeyondBox.MomentGeometry

variable {ι L : Type} [Fintype ι] [DecidableEq ι] [Field L]

def diff (D : ι → Derivation ℤ L L) (r : ι) (j : ι) : Derivation ℤ L[X] L[X] :=
  if j = r then Derivation.restrictScalars ℤ derivative' else vary (D j)

omit [Fintype ι] in
theorem diff_self (D : ι → Derivation ℤ L L) (r : ι) (f : L[X]) :
    diff D r r f = f.derivative := by
  rw [diff,ite_eq_left rfl]
  rfl

omit [Fintype ι] in
theorem diff_bound (D : ι → Derivation ℤ L L) (r j : ι) (f : L[X]) :
    (diff D r j f).natDegree ≤ f.natDegree := by
  by_cases hj : j = r
  · rw [hj,diff_self]
    exact (natDegree_derivative_le _).trans (Nat.sub_le _ _)
  rw [diff,ite_eq_right hj]
  exact degree_vary _ _

omit [Fintype ι] in
theorem entry_bound (D : ι → Derivation ℤ L L) (r j : ι) (u v : L[X]) :
    (logNum (diff D r j) u v).natDegree ≤ u.natDegree + v.natDegree := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · rw [add_comm]
    exact natDegree_mul_le.trans (Nat.add_le_add_left (diff_bound D r j u) _)
  exact natDegree_mul_le.trans (Nat.add_le_add_left (diff_bound D r j v) _)

theorem differentiated (u v : L[X]) (h : u * v.derivative ≠ 0) :
    (u * v.derivative).natDegree < u.natDegree + v.natDegree := by
  have hv : v.natDegree ≠ 0 := by
    intro hv
    have hc := eq_C_of_natDegree_eq_zero hv
    apply h
    rw [hc,derivative_C,mul_zero]
  exact natDegree_mul_le.trans_lt (Nat.add_lt_add_left (natDegree_derivative_lt hv) _)

omit [Fintype ι] in
theorem short_entry (D : ι → Derivation ℤ L L) (r : ι) (u v : L[X])
    (h : logNum (diff D r r) u v ≠ 0) :
    (logNum (diff D r r) u v).natDegree < u.natDegree + v.natDegree := by
  rw [logNum,diff_self,diff_self] at h ⊢
  by_cases hl : v * u.derivative = 0
  · rw [hl,zero_sub,natDegree_neg]
    exact differentiated u v fun hr => h (by rw [hl,hr,sub_zero])
  have hh := differentiated v u hl
  rw [add_comm] at hh
  by_cases hr : u * v.derivative = 0
  · rwa [hr,sub_zero]
  exact (natDegree_sub_le _ _).trans_lt (max_lt hh (differentiated u v hr))

theorem log_loss (D : ι → Derivation ℤ L L) (r : ι) (u v : ι → L[X])
    (h : (logarithmic (diff D r) u v).det ≠ 0) :
    (logarithmic (diff D r) u v).det.natDegree < ∑ i, ((u i).natDegree + (v i).natDegree) := by
  let W := logarithmic (diff D r) u v
  let g (σ : Equiv.Perm ι) : L[X] := (Equiv.Perm.sign σ : ℤ) * ∏ j, W (σ j) j
  have hg : W.det = ∑ σ, g σ := Matrix.det_apply' _
  obtain ⟨σ,_,hm⟩ := exists_max_image univ (fun σ => (g σ).natDegree)
    ⟨1,mem_univ _⟩
  have h' : ∃ σ, g σ ≠ 0 ∧ W.det.natDegree ≤ (g σ).natDegree := by
    have hb : W.det.natDegree ≤ (g σ).natDegree := by
      rw [hg]
      exact natDegree_sum_le_of_forall_le _ _ hm
    by_cases hz : g σ = 0
    · obtain ⟨τ,_,ht⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ τ, g τ ≠ 0 by rwa [← hg])
      rw [hz,natDegree_zero] at hb
      exact ⟨τ,ht,hb.trans (Nat.zero_le _)⟩
    exact ⟨σ,hz,hb⟩
  obtain ⟨τ,ht,hb⟩ := h'
  have hn : ∏ j, W (τ j) j ≠ 0 := (mul_ne_zero_iff.mp ht).2
  refine hb.trans_lt (natDegree_mul_le.trans_lt ?_)
  rw [natDegree_intCast,zero_add,← Equiv.sum_comp τ]
  refine (natDegree_prod_le _ _).trans_lt (sum_lt_sum
    (fun j _ => entry_bound D r j _ _) ⟨r,mem_univ _,?_⟩)
  exact short_entry D r _ _ (prod_ne_zero_iff.mp hn r (mem_univ _))

theorem LogChart.vanish {f : ι → L[X]} {H : L[X]} (hc : LogChart f H)
    (hh : H.natDegree = 0) (D : ι → Derivation ℤ L L) (r : ι) :
    (ordinary (diff D r) f).det = 0 := by
  obtain ⟨A,B,u,v,hB,hab,huv,he⟩ := hc
  by_contra hn
  have hp := prod_ne_zero_iff.mpr (fun i (_ : i ∈ univ) => huv i)
  have ht := mul_ne_zero (mul_ne_zero hB hp) hn
  have hz := he (diff D r)
  rw [hz] at ht
  have hl := log_loss D r u v (mul_ne_zero_iff.mp ht).2
  have he' := congrArg natDegree hz
  rw [natDegree_mul (mul_ne_zero hB hp) hn,natDegree_mul hB hp,
    natDegree_prod _ _ (fun i _ => huv i)] at he'
  simp only [fun i => natDegree_mul (mul_ne_zero_iff.mp (huv i)).1
    (mul_ne_zero_iff.mp (huv i)).2] at he'
  have hr := he'.le.trans (natDegree_mul_le.trans
    (Nat.add_le_add_right (natDegree_mul_le (p := A) (q := H)) _))
  omega

end BeyondBox.MomentGeometry
