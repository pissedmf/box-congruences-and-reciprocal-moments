module

public import BeyondBox.CommonFrequency.Boxes
public import BoxMoments.Counting.Products
public import BeyondBox.CommonFrequency.Loss

/-!
# Obtaining the unit rectangle hypothesis from the existing product theorem
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

variable {ε C D : ℝ} {q T A X : ℕ}

theorem rectangle_product (h : BoxMoments.ProductBound (fun _ : Fin 2 => 1) ε C)
    (hT : 1 < T) (hA : 0 < A) (hX : 0 < X) (z : ℕ) {t : ZMod T} (ht : IsUnit t) :
    ((rectangle z A X t).card : ℝ) ≤ C * ((A:ℝ)*X)^ε * max 1 ((A:ℝ)*X/T) := by
  let H (i : Fin 2) := if i=0 then A else X
  let a (i : Fin 2) : ℤ := if i=0 then z else 0
  let f (p : ℕ × ℕ) (i : Fin 2) : ℤ := if i=0 then (z+p.2 : ℕ) else p.1
  have hh : ∀ i, 0 < H i := by intro i; unfold H; split <;> assumption
  have hv : BoxMoments.volume H = (A:ℝ)*X := by
    simp [BoxMoments.volume,BoxMoments.vol,BoxMoments.sides,Fin.prod_univ_two,H]
  have hb := BoxMoments.modular_hyperbola h hT ht a hh
  rw [hv] at hb
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn f ?_ ?_)) hb
  · intro p hp
    obtain ⟨hs,he⟩ := mem_filter.mp hp
    obtain ⟨hj,hu⟩ := mem_product.mp hs
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hj
    obtain ⟨h₃,h₄⟩ := mem_Icc.mp hu
    refine mem_filter.mpr ⟨BoxMoments.mem_sites.mpr ?_, ?_⟩
    · intro i
      rw [BoxMoments.mem_interval]
      by_cases hi : i = 0 <;> simp [a,f,H,hi] <;> omega
    simpa [BoxMoments.residueProduct,Fin.prod_univ_two,f] using he
  intro p _ p' _ he
  have h₁ := congrFun he 1
  have h₂ := congrFun he 0
  simp only [f,one_ne_zero,ite_false,ite_true] at h₁ h₂
  exact Prod.ext (by omega) (by omega)

theorem products_box [NeZero q] (h : BoxMoments.ProductBound (fun _ : Fin 2 => 1) ε C)
    (hc : 0 ≤ C) (he : 0 ≤ ε) (hd : C * ((q:ℝ)^2)^ε ≤ D) :
    BoxBound q D := by
  have hn : 0 ≤ D := le_trans (by positivity) hd
  intro T hT hT' t ht z A X hA hX
  rcases em (A = 0) with h₁|h₁
  · simp [rectangle,segmentN,h₁,hn]
  rcases em (X = 0) with h₂|h₂
  · simp [rectangle,segmentN,h₂,hn]
  have hq := Nat.le_of_dvd (NeZero.pos q) hT
  have hu : (A:ℝ)*X ≤ (q:ℝ)^2 := by
    rw [sq]
    exact_mod_cast Nat.mul_le_mul (hA.trans hq) (hX.trans hq)
  have hk := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hu he) hc).trans hd
  refine (rectangle_product h hT' (Nat.pos_of_ne_zero h₁) (Nat.pos_of_ne_zero h₂) z ht).trans ?_
  exact mul_le_mul hk (max_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_left zero_le_one)) (by positivity) hn


open Filter

theorem products_eventually (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ C : ℝ,
    0 ≤ C ∧ BoxMoments.ProductBound (fun _ : Fin 2 => 1) δ C) (he : 0 < ε) :
    ∀ᶠ q : ℕ in atTop, BoxBound q ((q:ℝ)^ε) := by
  let δ := min (ε/4) 1
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hc,hp⟩ := h δ hδ (min_le_right _ _)
  have h' : 2*δ < ε := by linarith [show δ ≤ ε/4 from min_le_left _ _]
  filter_upwards [gap h' C,eventually_gt_atTop 0] with q hq hq'
  have : NeZero q := ⟨hq'.ne'⟩
  rw [Real.rpow_mul (Nat.cast_nonneg _),Real.rpow_two] at hq
  exact products_box hp hc hδ.le hq.le

end BeyondBox.CommonFrequency
