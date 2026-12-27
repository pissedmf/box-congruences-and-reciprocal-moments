module

public import BeyondBox.SquareTail.Local
public import BeyondBox.SquareTail.Tree

/-!
# Erasing and restoring the chosen square divisor
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareTail

open Real

variable {H κ δ σ C : ℝ} {q : ℕ} {x : Site}

def options (H σ : ℝ) (x : Site) :=
  (places (boundary x)).filter (fun p : ℕ => H^σ ≤ (p:ℝ))

theorem option_card (hH : 1 < H) (hC : C ≤ H) (hσ : 0 < σ)
    (h : Conditions H κ δ σ C q x) :
    ((options H σ x).card : ℝ) ≤ 11/σ := by
  have ht : 0 < H := by linarith
  have hlog := log_pos hH
  have hsize : ((boundary x).natAbs:ℝ) ≤ H^11 := by
    rw [pow_succ']
    exact h.size.trans (mul_le_mul_of_nonneg_right hC (by positivity))
  have hm : log (boundary x).natAbs ≤ 11 * log H := by
    have h' := log_le_log (Nat.cast_pos.mpr (Int.natAbs_pos.mpr h.nonzero)) hsize
    rw [log_pow] at h'
    simpa using h'
  have hs : ((options H σ x).card : ℝ) * log (H^σ) ≤ 11 * log H := by
    refine (large_factors h.nonzero (filter_subset _ _) ?_).trans hm
    exact fun _ hp => log_le_log (by positivity) (mem_filter.mp hp).2
  rw [log_rpow ht, ← mul_assoc] at hs
  exact (le_div_iff₀ hσ).mpr (le_of_mul_le_mul_right hs hlog)

def products (S : Finset ℕ) :=
  (S ×ˢ S ×ˢ S).image (fun y => y.1*y.2.1*y.2.2)

theorem option_mem (h : Conditions H κ δ σ C q x) :
    q ∈ products (options H σ x) := by
  obtain ⟨a,b,c,he,ha,hb,hc,_,_,_,la,lb,lc⟩ := h.factors.product
  have hq : q ≠ 0 := h.squarefree.ne_zero
  have hm (p : ℕ) (hp : p.Prime) (hd : p ∣ q) (hsize : H^σ ≤ p) :
      p ∈ options H σ x :=
    mem_filter.mpr ⟨h.toImposed.primes (Nat.mem_primeFactors.mpr ⟨hp,hd,hq⟩),hsize⟩
  have ma := hm a ha (by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _) la
  have mb := hm b hb (by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _) lb
  have mc := hm c hc (by rw [he]; exact dvd_mul_left _ _) lc
  exact mem_image.mpr ⟨(a,b,c),mem_product.mpr ⟨ma,mem_product.mpr ⟨mb,mc⟩⟩,he.symm⟩

theorem restore (hH : 1 < H) (hC : C ≤ H) (hσ : 0 < σ)
    (E : Finset (ℕ × Site)) (h : ∀ w ∈ E, Conditions H κ δ σ C w.1 w.2) :
    (E.card:ℝ) ≤ (E.image Prod.snd).card * (11/σ)^3 := by
  refine count_by_images E Prod.snd ?_
  intro x hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
  let S := options H σ w.2
  have hm : (S.card:ℝ) ≤ 11/σ := option_card hH hC hσ (h _ hw)
  have he : (E.filter fun y => y.2 = w.2).card ≤ (products S).card := by
    refine card_le_card_of_injOn Prod.fst ?_ ?_
    · intro y hy
      obtain ⟨hy',he⟩ := mem_filter.mp hy
      unfold S
      rw [← he]
      exact option_mem (h _ hy')
    · intro y hy z hz he
      exact Prod.ext he ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm)
  refine (Nat.cast_le.mpr (he.trans card_image_le)).trans ?_
  rw [card_product,card_product,show S.card*(S.card*S.card) = S.card^3 by ring, Nat.cast_pow]
  exact pow_le_pow_left₀ (by positivity) hm _

end BeyondBox.SquareTail
