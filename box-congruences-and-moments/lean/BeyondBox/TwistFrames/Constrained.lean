module

public import BeyondBox.TwistFrames.CRT

/-!
# The Euler law for projective roots with prescribed assignments
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistFrames

open BeyondBox.TwistAsymptotic BeyondBox.TwistDirections

def restricted (A B : ℤ) (f : ℕ → Root → Prop) (u : ℕ) :=
  (rootSet A B u).filter fun r => ∀ p ∈ u.primeFactors, f p (down p r)

variable {A B : ℤ} {u m n : ℕ} {r : Root} {f : ℕ → Root → Prop}

theorem restricted_mem :
    r ∈ restricted A B f u ↔ IsRoot A B u r ∧ ∀ p ∈ u.primeFactors, f p (down p r) := by
  rw [restricted,mem_filter,root_mem]

theorem restricted_down (hm : m ∣ u) (hr : r ∈ restricted A B f u) :
    down m r ∈ restricted A B f m := by
  obtain ⟨hr,hf⟩ := restricted_mem.mp hr
  refine restricted_mem.mpr ⟨down_root hm hr,fun p hp => ?_⟩
  obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
  rw [down_trans h2 hm hr]
  exact hf _ (Nat.mem_primeFactors.mpr ⟨h1,h2.trans hm,hr.1.ne'⟩)

theorem restrict_recover (hr : IsRoot A B (m*n) r)
    (hm : down m r ∈ restricted A B f m) (hn : down n r ∈ restricted A B f n) :
    r ∈ restricted A B f (m*n) := by
  refine restricted_mem.mpr ⟨hr,fun p hp => ?_⟩
  obtain ⟨h1,h2,_⟩ := Nat.mem_primeFactors.mp hp
  rcases h1.dvd_mul.mp h2 with hd|hd
  · obtain ⟨ht,hf⟩ := restricted_mem.mp hm
    rw [← down_trans hd (dvd_mul_right ..) hr]
    exact hf _ (Nat.mem_primeFactors.mpr ⟨h1,hd,ht.1.ne'⟩)
  · obtain ⟨ht,hf⟩ := restricted_mem.mp hn
    rw [← down_trans hd (dvd_mul_left ..) hr]
    exact hf _ (Nat.mem_primeFactors.mpr ⟨h1,hd,ht.1.ne'⟩)

theorem restricted_mul (A B : ℤ) (f : ℕ → Root → Prop) (m n : ℕ) (hc : m.Coprime n) :
    (restricted A B f (m*n)).card = (restricted A B f m).card * (restricted A B f n).card := by
  rw [← card_product]
  refine card_bij (fun r _ => (down m r,down n r)) ?_ ?_ ?_
  · exact fun _ hr => mem_product.mpr ⟨restricted_down (dvd_mul_right ..) hr,
      restricted_down (dvd_mul_left ..) hr⟩
  · exact fun _ hr _ hs e => down_injective hc (restricted_mem.mp hr).1
      (restricted_mem.mp hs).1 (congrArg Prod.fst e) (congrArg Prod.snd e)
  · rintro ⟨r,s⟩ ht
    obtain ⟨h1,h2⟩ := mem_product.mp ht
    obtain ⟨t,ht,he,hf⟩ := down_surjective hc (restricted_mem.mp h1).1 (restricted_mem.mp h2).1
    exact ⟨t,restrict_recover ht (he.symm ▸ h1) (hf.symm ▸ h2),Prod.ext he hf⟩

theorem restricted_one (A B : ℤ) (f : ℕ → Root → Prop) :
    (restricted A B f 1).card = 1 := by
  have he : restricted A B f 1 = {(1,0)} := by
    ext r
    rw [restricted_mem,mem_singleton]
    constructor
    · intro h
      have hd := Nat.eq_one_of_dvd_one h.1.2.1
      have ht := h.1.2.2.2.1
      rw [hd] at ht
      exact Prod.ext hd (by norm_num at ht; exact ht)
    · rintro rfl
      simp [IsRoot]
  rw [he,card_singleton]

theorem restricted_factorization (A B : ℤ) (f : ℕ → Root → Prop) {u} (hu : 0 < u) :
    (restricted A B f u).card =
      ∏ p ∈ u.primeFactors, (restricted A B f (p ^ u.factorization p)).card :=
  Nat.multiplicative_factorization (fun t => (restricted A B f t).card)
    (restricted_mul A B f) (restricted_one A B f) hu.ne'

theorem roots_product (A B : ℤ) (u : ℕ) (hu : 0 < u) :
    (rootSet A B u).card = ∏ p ∈ u.primeFactors,
      (rootSet A B (p ^ u.factorization p)).card := by
  simpa [restricted] using restricted_factorization A B (fun _ _ => True) hu

end BeyondBox.TwistFrames
