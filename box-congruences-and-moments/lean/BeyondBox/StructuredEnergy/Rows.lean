module

public import BeyondBox.StructuredEnergy.Collision
public import BeyondBox.StructuredEnergy.Line

/-!
# Summing regular and exceptional rows
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

variable {K : Type*} [DecidableEq K] {A B U : Finset K}
  {n d e b : ℕ} {f : K → K → K} {R : ℝ}

omit [DecidableEq K] in
theorem sum_card_bound {S : Finset K} {g : K → ℝ}
    (hs : S.card ≤ n) (hR : 0 ≤ R) (h : ∀ x ∈ S, g x ≤ R) :
    ∑ x ∈ S, g x ≤ n * R := by
  apply (sum_le_sum h).trans
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hR

theorem row_bound (hr : Regular A B U f d e) (ha : A.card ≤ n)
    {y : K} (hy : y ∈ U) (z : K) :
    ((row A f y z).card : ℝ) ≤ (e:ℝ) * n := by
  suffices (row A f y z).card ≤ e * n by exact_mod_cast this
  apply le_trans _ (Nat.mul_le_mul_left e ha)
  apply card_le_mul_card_image_of_maps_to (f := Prod.snd)
  · exact fun _ hw => (mem_product.mp (mem_filter.mp hw).1).2
  · intro t _
    apply le_trans _ (hr.fibres y hy (f t z))
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro w hw
      obtain ⟨hw,he⟩ := mem_filter.mp hw
      exact mem_fibre.mpr ⟨(mem_product.mp (mem_filter.mp hw).1).1,
        (mem_filter.mp hw).2.trans (congrArg (fun x => f x z) he)⟩
    · intro x hx v hv he
      exact Prod.ext he ((mem_filter.mp hx).2.trans (mem_filter.mp hv).2.symm)

theorem row_symm (A : Finset K) (f : K → K → K) (y z : K) :
    (row A f y z).card = (row A f z y).card := by
  exact card_equiv (Equiv.prodComm K K) (by simp [row, and_comm, eq_comm])

theorem regular_rows (hr : Regular A B U f d e) (ha : A.card ≤ n) (hb : B.card ≤ n) :
    ((outputs A B f).card : ℝ) ≤ ((d:ℝ)^2 + 2*d*e)*n^2 +
      ∑ y ∈ U, ∑ z ∈ U, ((row A f y z).card : ℝ) := by
  have hu := (card_le_card hr.sub).trans hb
  let r := fun y z => ((row A f y z).card : ℝ)
  have hb₁ : ∀ y, (∑ z ∈ B, r y z) ≤ d * (n:ℝ)^2 + n * ((e:ℝ)*n) := by
    intro y
    rw [← sum_sdiff hr.sub]
    apply add_le_add
    · apply sum_card_bound hr.bad (by positivity)
      intro z _
      have h := (card_le_card (filter_subset _ _ : row A f y z ⊆ A ×ˢ A)).trans
        ((card_product A A).le.trans (Nat.mul_le_mul ha ha))
      unfold r
      rw [sq]
      exact_mod_cast h
    · apply sum_card_bound hu (by positivity)
      intro z hz
      unfold r
      rw [row_symm]
      exact row_bound hr ha hz y
  have hg₁ : ∀ y ∈ U, (∑ z ∈ B, r y z) ≤ d * ((e:ℝ) * n) + ∑ z ∈ U, r y z := by
    intro y hy
    rw [← sum_sdiff hr.sub]
    exact add_le_add (sum_card_bound hr.bad (by positivity)
      (fun z _ => row_bound hr ha hy z)) le_rfl
  unfold outputs
  rw [collision_rows]
  push_cast
  change (∑ y ∈ B, ∑ z ∈ B, r y z) ≤ _
  rw [← sum_sdiff hr.sub]
  have h := sum_card_bound hr.bad (by positivity) (fun y _ => hb₁ y)
  have h' := sum_le_sum hg₁
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h'
  have hu' : (U.card : ℝ) ≤ n := by exact_mod_cast hu
  have h'' := mul_le_mul_of_nonneg_right hu' (show 0 ≤ d * ((e:ℝ)*n) by positivity)
  change _ ≤ _ + ∑ y ∈ U, ∑ z ∈ U, r y z
  linarith

theorem constant_rows (hr : Regular A B U f d e) (ha : A.card ≤ n) (hb : B.card ≤ n)
    (hR : 0 ≤ R) (hc : RareLines A U f (b * n) R) :
    ((outputs A B f).card : ℝ) ≤ ((d:ℝ)^2 + 2*d*e + b*e + R)*n^2 := by
  obtain ⟨V,hV,hc⟩ := hc
  have hu := (card_le_card hr.sub).trans hb
  apply (regular_rows hr ha hb).trans
  let r := fun w : K × K => ((row A f w.1 w.2).card : ℝ)
  have hs : ∀ w ∈ U ×ˢ U, r w ≤ R + if w ∈ V then (e:ℝ) * n else 0 := by
    intro w hw
    obtain ⟨hy,hz⟩ := mem_product.mp hw
    split
    · exact (row_bound hr ha hy w.2).trans (le_add_of_nonneg_left hR)
    · rename_i h
      rw [add_zero]
      exact hc _ hy _ hz h
  have h := sum_le_sum hs
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
    nsmul_eq_mul] at h
  have hU : ((U ×ˢ U).card : ℝ) ≤ (n:ℝ)^2 := by
    rw [card_product, sq]
    exact_mod_cast Nat.mul_le_mul hu hu
  have hW : (((U ×ˢ U).filter fun w => w ∈ V).card : ℝ) ≤ (b:ℝ)*n := by
    exact_mod_cast (card_le_card (show (U ×ˢ U).filter (· ∈ V) ⊆ V from
      fun _ hw => (mem_filter.mp hw).2)).trans hV
  have h' := h.trans (add_le_add (mul_le_mul_of_nonneg_right hU hR)
    (mul_le_mul_of_nonneg_right hW (by positivity)))
  rw [sum_product] at h'
  unfold r at h'
  linarith

theorem variable_rows [Field K] {L : K → K} (hr : Regular A B U f d e)
    (ha : A.card ≤ n) (hb : B.card ≤ n) (hR : 0 ≤ R)
    (hc : ∀ y ∈ U, ∀ z ∈ U, Cover (row A f y z) e (L y) (L z) R) :
    ((outputs A B f).card : ℝ) ≤ ((d:ℝ)^2 + 2*d*e + e + R)*n^2 +
      e * (aux e L (diff A) U : ℝ) := by
  apply (regular_rows hr ha hb).trans
  have hs := sum_le_sum (s := U) fun y hy =>
    sum_le_sum (s := U) fun z hz => cover_card (filter_subset _ _) (hc y hy z hz)
  have he : aux e L (diff A) U = ∑ y ∈ U, ∑ z ∈ U, charge A e (L y) (L z) :=
    collision_rows (diff A) U (fun x y => x ^ e * L y)
  rw [he]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum] at hs
  have hu : (U.card : ℝ) ≤ n := by exact_mod_cast (card_le_card hr.sub).trans hb
  have h' : U.card * ((U.card:ℝ) * (R + e)) ≤ n * ((n:ℝ) * (R + e)) := by gcongr
  push_cast
  unfold row
  linarith

end BeyondBox.StructuredEnergy
