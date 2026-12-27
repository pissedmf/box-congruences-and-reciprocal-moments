module

public import BeyondBox.MomentGeometry.Rows

/-!
# Detecting a nonconstant jet after rescaling the first substitution
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Expansion BoxMoments.Scaling BoxMoments.Systems
open scoped Classical

namespace BeyondBox.MomentGeometry.Contact

variable {ι : Type*} [Fintype ι] {Λ : Finset (ι → ℕ)} {L : Type} [Field L]
  {D : Scale L} {x p : ι → L[X]} {c : Entries Λ → L[X]} {a m K N : ℕ}
  {d : Λ → ℕ} {θ r v : ℝ} {t : L}

omit [Fintype ι] in
/-- The new slope need only be at least two thirds. The corrected contact
excludes a pole of order more than half the contact multiplicity. -/
theorem tail (hr : Rates θ r v) (ha : 2*a < m)
    (ht : D.Exact t (r/m)) (hp : ∀ i n, D.high ((p i).coeff n) (-1))
    {g : ℝ} (hg : 0 < g) (i : ι) (n : ℕ) (hn : 2*m < n) :
    ¬ D.Exact ((zoom t a (p i)).coeff n) (-g) := by
  intro he
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hw := he.bound (zoom_high ht a (hp i n))
  have hl : 3*(m:ℝ) ≤ 2*((n:ℝ)-a) := by
    rw [mul_sub,le_sub_iff_add_le]
    exact_mod_cast (show 3*m + 2*a ≤ 2*n by omega)
  have hh := mul_le_mul_of_nonneg_right hl (div_pos hr.rpos hm).le
  rw [mul_assoc,mul_div_cancel₀ _ hm.ne',mul_assoc 2] at hh
  linarith [hr.step]

theorem peak (hr : Rates θ r v) (ha : 2*a < m) (hk : 0 < K)
    (ht : D.Exact t (r/m)) (hp : ∀ i n, D.high ((p i).coeff n) (-1))
    {i : ι} {n l : ℕ} (hl : D.Exact ((p i).coeff n) (-1)) (hn : n ≤ a+l)
    (hu : (l:ℝ) ≤ v*m)
    {z : Fin (Cluster.count K m) → D.ring} (hz : Function.Injective (D.red ∘ z))
    (he : ∀ j, D.Exact (z j:L) 0) (hv : ∀ j s, (p s).eval (t*(z j:L)) = 0) :
    ∃ g, 1-r*v ≤ g ∧ ∃ j, ∃ w : PowerSeries L, D.series.high w 0 ∧ shift (z j:L) X * w = 1 ∧
      Cluster.Jet D.toGauge K (fun i => interpret w (z j:L) t a (p i)) g := by
  have hm : 0 < m := by omega
  have hp' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hs := div_pos hr.rpos hp'
  have hb (j k) : D.high ((zoom t a (p j)).coeff k) (-(1+a*(r/m))) := by
    refine D.lower (zoom_high ht a (hp j k)) ?_
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hs.le]
  have hh : (n:ℝ) - a ≤ l := by
    rw [sub_le_iff_le_add']
    exact_mod_cast hn
  have hh' := mul_le_mul_of_nonneg_right (hh.trans hu) hs.le
  rw [mul_assoc (v:ℝ),mul_div_cancel₀ _ hp'.ne'] at hh'
  have hg' := sub_pos.mpr hr.gap
  obtain ⟨g,hg,hb',hl'⟩ := polynomial_peak (p := fun j => zoom t a (p j)) (by positivity) hb (le_refl 0)
    ⟨i,n,_,zoom_exact ht a hl,by linarith⟩
  have hu' := (zoom_exact ht a hl).bound (hb' i n)
  refine ⟨g,by linarith,jet hk hm hg a _ hb' (tail hr ha ht hp hg) hl' hz he ?_⟩
  intro j s
  rw [zoom_eval,hv,mul_zero]

theorem frozen (H : Detected D K a c x) (hr : 0 < r) (hm : 0 < m)
    {w : PowerSeries L} {z : L} (ht : D.Exact t (r/m)) (hz : D.Exact z 0)
    (he : shift z X * w = 1) :
    ∃ B ∈ Witness.tests Λ K, ∀ b, r / m * a < b →
      ¬D.high (Cluster.origin (interpret w z t a ∘ c) (interpret w z t a ∘ x) B) b := by
  obtain ⟨B,hB,d,Q,hq,hp,hh⟩ := H
  have hf : Cluster.origin (interpret w z t a ∘ c) (interpret w z t a ∘ x) =
      atVars (Expansion.freeze w z t a ∘ Sum.elim c x) := by
    unfold Cluster.origin Cluster.params atVars
    congr 1
    funext j
    cases j <;> rfl
  rw [hf]
  exact ⟨B,hB,survives hq he ht (div_pos hr (Nat.cast_pos.mpr hm)) hz _ hp hh⟩

/-- The finite test for short paths now contradicts the extra-contact
inequalities. The order of each cleared difference was used separately. -/
theorem contradiction [IsAlgClosed L] (hr : Rates θ r v) (P : Buffer Λ K N θ r v)
    (ha : N*a < m) (ht : D.Exact t (r/m))
    (H : Rows D a m θ d c x p) (H₀ : Detected D K a c x)
    {z : Fin (Cluster.count K m) → D.ring} (hz : Function.Injective (D.red ∘ z))
    (he : ∀ j, D.Exact (z j:L) 0) (hv : ∀ j s, (p s).eval (t*(z j:L)) = 0)
    {i : ι} {n l : ℕ} (hl : D.Exact ((p i).coeff n) (-1)) (hn : n ≤ a+l)
    (hu : (l:ℝ) ≤ v*m) : False := by
  have ha' := (Nat.mul_le_mul_right a P.large).trans_lt ha
  obtain ⟨g,hg,j,w,hw,hwe,hjet⟩ := peak hr ha' P.length ht H.move hl hn hu hz he hv
  have hm : 0 < m := by omega
  exact (P.gap hr ha hg).not_ge
    (Cluster.obstruction P.estimate (H.expansion hr hm ht (he j).high hw hwe) hjet
      (frozen H₀ hr.rpos hm ht (he j) hwe))

end BeyondBox.MomentGeometry.Contact
