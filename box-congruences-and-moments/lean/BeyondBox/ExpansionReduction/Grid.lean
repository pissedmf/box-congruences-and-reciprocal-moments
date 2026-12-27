module

public import BeyondBox.ExpansionReduction.Degree

/-!
# Propagation on a finite Cartesian grid
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ExpansionReduction

open Polynomial
open scoped Polynomial.Bivariate

open Function

variable {ι K : Type*} [DecidableEq ι] [Field K]
variable {S : ι → Finset K} {x z : ι → K}

/-- Membership in the entire product. -/
def InGrid (S : ι → Finset K) (x : ι → K) := ∀ i, x i ∈ S i

omit [Field K] in
lemma InGrid.change (hx : InGrid S x) (i : ι) {t : K} (ht : t ∈ S i) :
    InGrid S (update x i t) := by
  intro j
  by_cases hj : j = i
  · subst j
    simpa using ht
  · rw [update_of_ne hj]
    exact hx j

omit [Field K] in
lemma grid_walk [Fintype ι] {P : (ι → K) → Prop} (hx : InGrid S x) (hz : InGrid S z)
    (h0 : P x)
    (step : ∀ v, InGrid S v → P v → ∀ i, ∀ t ∈ S i, P (update v i t)) :
    P z := by
  let v := fun (L : Finset ι) (i : ι) => if i ∈ L then z i else x i
  have hv (L : Finset ι) : InGrid S (v L) := by
    intro i
    unfold v
    split
    · exact hz i
    · exact hx i
  have hh (L : Finset ι) : P (v L) := by
    induction L using Finset.induction_on with
    | empty => simpa [v] using h0
    | insert j L _ ih =>
      have he : v (insert j L) = update (v L) j (z j) := by
        funext i
        by_cases h : i = j <;> simp [v, h]
      rw [he]
      exact step _ (hv L) ih j _ (hz j)
  simpa [v] using hh univ

private lemma fixed_power {e : ℕ} {T : Finset K} {a b c : K}
    (he : 0 < e) (hs : e < T.card) (h : ∀ t ∈ T, (a*t+b)^e = c) : a = 0 := by
  by_contra ha
  have hd : (X^e-C c).natDegree = e := by
    rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_C, natDegree_X_pow]; exact he),
      natDegree_X_pow]
  apply hs.not_ge
  refine (card_root_bound (ne_zero_of_natDegree_gt (he.trans_eq hd.symm))
    (f := fun t => a*t+b) ?_ ?_).trans hd.le
  · exact fun _ _ _ _ hh => mul_left_cancel₀ ha (add_right_cancel hh)
  · intro t ht
    rw [eval_sub, eval_pow, eval_X, eval_C, sub_eq_zero]
    exact h t ht

/-- A separately affine scalar function with constant e-th powers of its slopes
has constant slopes on the grid. -/
lemma slopes_constant [Fintype ι] {e : ℕ} (R : (ι → K) → K) (a : (ι → K) → ι → K)
    (he : 0 < e) (hs : ∀ i, e < (S i).card)
    (hr : ∀ v, InGrid S v → ∀ i t, R (update v i t) = R v + a v i * (t - v i))
    (hp : ∀ v, InGrid S v → ∀ w, InGrid S w → ∀ i, (a v i)^e = (a w i)^e)
    (hx : InGrid S x) (hz : InGrid S z) (i : ι) : a z i = a x i := by
  refine grid_walk (P := fun v => a v i = a x i) hx hz rfl ?_
  intro v hv ih j t ht
  obtain ⟨s, hs', u, hu', hsu⟩ := one_lt_card.mp (lt_of_le_of_lt he (hs i))
  have hdiff (w : ι → K) (hw : InGrid S w) :
      a w i = (R (update w i s) - R (update w i u)) / (s-u) := by
    rw [hr _ hw, hr _ hw, eq_div_iff (sub_ne_zero.mpr hsu)]
    ring
  by_cases hij : j = i
  · subst j
    rw [hdiff _ (hv.change i ht), ← ih, hdiff v hv, update_idem, update_idem]
  let c := (a (update v i s) j - a (update v i u) j)/(s-u)
  have hedge (q : K) (hq : q ∈ S j) :
      a (update v j q) i = c*q + (a v i - c*v j) := by
    rw [hdiff _ (hv.change j hq), update_comm (β := fun _ => K) hij q s, update_comm (β := fun _ => K) hij q u,
      hr _ (hv.change i hs'), hr _ (hv.change i hu'), update_of_ne hij, update_of_ne hij,
      hdiff v hv]
    unfold c
    ring
  have hc : c = 0 := fixed_power he (hs j) (c := (a v i)^e) (b := a v i - c*v j)
    (fun q hq => by rw [← hedge q hq, hp _ (hv.change j hq) v hv])
  rw [hedge _ ht, hc, zero_mul, zero_mul, sub_zero, zero_add, ih]

end BeyondBox.ExpansionReduction
