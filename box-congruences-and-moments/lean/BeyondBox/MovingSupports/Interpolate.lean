module

public import BeyondBox.MovingSupports.Barthe
public import BeyondBox.MovingSupports.Average
public import BeyondBox.MovingSupports.Evaluation

/-!
# From escape and light reductions to interpolation on a fibre
-/

@[expose] public section


noncomputable section

open Finset
open scoped Classical BigOperators

namespace BeyondBox.MovingSupports

variable {P : Type}

theorem subtype_count (A : Finset P) (Q : P → Prop)
    [DecidablePred Q] [DecidablePred (fun x : A ↦ Q x)] :
    (univ.filter (fun x : A ↦ Q x)).card = (A.filter Q).card := by
  have h : (((univ.filter (fun x : A ↦ Q x)).card : ℝ)) = (A.filter Q).card := by
    rw [← bit_sum, ← bit_sum, ← attach_eq_univ, sum_attach _ (fun x ↦ bit (Q x))]
  exact_mod_cast h

variable {F : Set P} {degree : (P → ℚ) → Prop} {H : ℕ}
    {A T : Finset P} {N p : ℕ}

theorem Restrictions.sparse (B : Restrictions F degree H)
    (hA : ∀ x ∈ A, x ∈ F) (ht : T ⊆ A) (hm : A.card ≤ 2*T.card)
    (he : ∀ f, degree f → (∃ x ∈ F, f x ≠ 0) →
      (((A.filter (fun x ↦ f x = 0)).card : ℝ)) < 1/(2*(H:ℝ)) * A.card)
    (L : (Fin B.k → ℚ) →ₗ[ℚ] ℚ) (hL : L ≠ 0) :
    B.k * (univ.filter (fun x : T ↦ L (B.row x) = 0)).card < Fintype.card T := by
  obtain ⟨f,hf,hn,hf'⟩ := B.test L hL
  have hs : T.filter (fun x ↦ L (B.row x) = 0) ⊆ A.filter (fun x ↦ f x = 0) := by
    intro x hx
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨ht hx,(hf' x (hA _ (ht hx))).trans hh⟩
  have hH : 0 < (H : ℝ) := by exact_mod_cast B.pos.trans_le B.le
  have he' := he f hf hn
  rw [one_div, inv_mul_eq_div] at he'
  have hh := (lt_div_iff₀' (by positivity)).mp he'
  have hlt : 2*H*(A.filter (fun x ↦ f x = 0)).card < A.card := by exact_mod_cast hh
  rw [Fintype.card_coe, subtype_count T (fun x ↦ L (B.row x) = 0)]
  have hbound := Nat.mul_le_mul B.le (card_le_card hs)
  rw [mul_assoc] at hlt
  omega

theorem Restrictions.light (B : Restrictions F degree H) [Fact p.Prime] (hb : Barthe)
    (hA : ∀ x ∈ A, x ∈ F) (ht : T ⊆ A) (hm : A.card ≤ 2*T.card) (ht' : T.Nonempty)
    (he : ∀ f, degree f → (∃ x ∈ F, f x ≠ 0) →
      (((A.filter (fun x ↦ f x = 0)).card : ℝ)) < 1/(2*(H:ℝ)) * A.card)
    (hp : 8*(H:ℝ) ≤ p) (r v : P → Fin N → ZMod p)
    (hv : ∀ x ∈ T, v x ≠ 0)
    (hclass : ∀ x ∈ T, ((T.filter (fun y ↦ r x = r y)).card : ℝ) ≤
      2*(T.card:ℝ)/(32*(H:ℝ)^2*p)) :
    ∃ w : Coeff N p, w ≠ 0 ∧ ∃ U ⊆ T, (∀ x ∈ U, onPlane r w x ∧ crosses v w x) ∧
      Interpolates U F degree := by
  have : Nonempty T := ht'.to_subtype
  obtain ⟨w,hw,hs⟩ := affine_select (A := T) hb B.pos (Nat.cast_le.mpr B.le) hp
    (fun x ↦ r x) (fun x ↦ v x) (fun x ↦ hv x x.property)
    (fun x ↦ by
      rw [subtype_count T (fun y ↦ r x = r y),Fintype.card_coe]
      exact hclass _ x.property)
    (fun x ↦ B.row x) (fun x ↦ B.nonzero x (hA _ (ht x.property))) (B.sparse hA ht hm he)
  refine ⟨w,hw,T.filter (fun x ↦ onPlane r w x ∧ crosses v w x),filter_subset _ _,
    fun _ h ↦ (mem_filter.mp h).2,?_⟩
  intro f hf hz x hx
  obtain ⟨L,hL⟩ := B.represent f hf
  rw [hL x hx]
  by_cases hl : L = 0
  · simp [hl]
  obtain ⟨y,hy,hv',hy'⟩ := hs L hl
  exact (hy' ((hL y (hA _ (ht y.property))).symm.trans
    (hz _ (mem_filter.mpr ⟨y.property,hy,hv'⟩)))).elim

end BeyondBox.MovingSupports

end

/-!
## Curves by a common good class and one transverse direction
-/


noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MovingSupports

variable {P : Type} {A T : Finset P} {N p : ℕ} [Fact p.Prime]

/-- A smooth rational residue point and a nonzero tangent vector
determine an affine equation cutting the fibre transversely. -/
theorem through_point (x d : Fin N → ZMod p) (hd : d ≠ 0) :
    ∃ w : Coeff N p, w ≠ 0 ∧ value x w = 0 ∧ slope d w ≠ 0 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hd
  have hv : slope d (simple i (-(x i)) 1) ≠ 0 := by
    rw [slope_simple,mul_one]
    exact hi
  exact ⟨simple i (-(x i)) 1,fun h ↦ hv (by rw [h,map_zero]),by simp,hv⟩

theorem curve_select (ht : T ⊆ A) (ht' : T.Nonempty) {D C : ℕ}
    (F : Set P) (degree : (P → ℚ) → Prop)
    (hz : ∀ f, degree f → (∃ x ∈ F, f x ≠ 0) →
      (A.filter (fun x ↦ f x = 0)).card ≤ D)
    (r v : P → Fin N → ZMod p) (hv : ∀ x ∈ T, v x ≠ 0)
    (hv' : ∀ x ∈ T, ∀ y ∈ T, r x = r y → v x = v y)
    (hr : (T.image r).card ≤ C*p) (hm : C*p*(D+1) ≤ T.card) :
    ∃ w : Coeff N p, w ≠ 0 ∧ ∃ U ⊆ T, (∀ x ∈ U, onPlane r w x ∧ crosses v w x) ∧
      Interpolates U F degree := by
  obtain ⟨b,hb,hu⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (f := r) (fun x hx ↦ mem_image_of_mem _ hx) (ht'.image r)
    ((Nat.mul_le_mul_right (D+1) hr).trans hm)
  obtain ⟨x,hx,hx'⟩ := mem_image.mp hb
  obtain ⟨w,hw,hw',hw''⟩ := through_point b (v x) (hv x hx)
  refine ⟨w,hw,T.filter (fun y ↦ r y = b),filter_subset _ _,?_,?_⟩
  · intro y hy
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    unfold onPlane crosses
    rw [hy',← hv' x hx y hy (hx'.trans hy'.symm)]
    exact ⟨hw',hw''⟩
  intro f hf hu' z hz'
  by_contra he
  have hsub : T.filter (fun y ↦ r y = b) ⊆ A.filter (fun y ↦ f y = 0) :=
    fun _ hy ↦ mem_filter.mpr ⟨ht (mem_filter.mp hy).1, hu' _ hy⟩
  exact (Nat.not_succ_le_self D) (hu.trans ((card_le_card hsub).trans (hz f hf ⟨z,hz',he⟩)))

end BeyondBox.MovingSupports

end
