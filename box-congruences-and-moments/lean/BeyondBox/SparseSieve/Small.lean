module

public import BeyondBox.SparseSieve.LargeSquare

/-!
# Costs of common divisors and small squares
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

variable {T z B : ℝ} {s : Finset Point} {q₀ q₁ : ℕ}

theorem natural_cover {ι : Type} {s : Finset ι} (f : ℕ → Finset ι)
    {X A : ℝ} (hX : 0 ≤ X) (hA : 0 ≤ A)
    (h : ∀ x ∈ s, ∃ d ∈ Icc 1 ⌊X⌋₊, x ∈ f d)
    (hb : ∀ d ∈ Icc 1 ⌊X⌋₊, ((f d).card : ℝ) ≤ A) :
    (s.card:ℝ) ≤ X * A := by
  have hc := cover_bound f h hb
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (Nat.floor_le hX) hA)

theorem common_coordinates (hT : 0 ≤ T) (hz : 0 < z) (hs : s ⊆ grid T)
    (h : ∀ x ∈ s, ∃ d : ℕ, z ≤ d ∧ d ∣ x.1 ∧ d ∣ x.2) :
    (s.card:ℝ) ≤ 2*T * (2*T/z)^2 := by
  let I := Icc 1 ⌊2*T/z⌋₊
  let f (d : ℕ) := (I ×ˢ I).image fun x => (d*x.1,d*x.2)
  refine natural_cover f (by positivity) (by positivity) ?_ ?_
  · intro x hx
    obtain ⟨d,hd,hd₁,hd₂⟩ := h x hx
    have hd' : 0 < d := Nat.cast_pos.mp (hz.trans_le hd)
    have h₁ := (grid_pos hT (hs hx)).1
    have h₂ := (grid_pos hT (hs hx)).2
    obtain ⟨⟨_,hu⟩,⟨_,hv⟩⟩ := (mem_grid hT).mp (hs hx)
    have hle : (d:ℝ) ≤ 2*T := (Nat.cast_le.mpr (Nat.le_of_dvd h₁ hd₁)).trans hu
    refine ⟨d,mem_Icc.mpr ⟨hd',Nat.le_floor hle⟩,?_⟩
    have hin {a : ℕ} (ha : 0 < a) (hb : (a:ℝ) ≤ 2*T) (hda : d ∣ a) : a/d ∈ I := by
      have he := Nat.div_mul_cancel hda
      refine mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha hda) hd', Nat.le_floor ?_⟩
      rw [le_div_iff₀ hz]
      refine le_trans (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg _)) ?_
      rwa [← Nat.cast_mul,he]
    exact mem_image.mpr ⟨(x.1/d,x.2/d),mem_product.mpr ⟨hin h₁ hu hd₁,hin h₂ hv hd₂⟩,
      Prod.ext (Nat.mul_div_cancel' hd₁) (Nat.mul_div_cancel' hd₂)⟩
  · intro d _
    refine le_trans (Nat.cast_le.mpr (card_image_le (s:=I ×ˢ I))) ?_
    rw [card_product,Nat.cast_mul,← sq]
    unfold I
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity)) _

theorem common_primes (hT : 0 ≤ T) (hz : 0 < z) (hq : q₀.Coprime q₁)
    (hs : s ⊆ grid T) (hp : ∀ x ∈ s, x.1.Coprime x.2)
    (hr : ∀ x ∈ s, rough z (form q₀ q₁ x))
    (hpos : ∀ x ∈ s, 0 < form q₀ q₁ x)
    (hn : ∀ x ∈ s, ¬ (form q₀ q₁ x).Coprime (q₀*q₁))
    (hb : ((q₀*q₁).primeFactors.card:ℝ) ≤ B)
    (hq' : 0 < q₀ * q₁) :
    (s.card:ℝ) ≤ B * (1+8*T^2/z) := by
  let P := (q₀*q₁).primeFactors.filter fun p : ℕ => z ≤ (p:ℝ)
  have hP : (P.card:ℝ) ≤ B := (Nat.cast_le.mpr (card_filter_le _ _)).trans hb
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hP (by positivity : 0 ≤ 1+8*T^2/z))
  refine cover_bound (fun p => s.filter fun x => p ∣ form q₀ q₁ x) ?_ ?_
  · intro x hx
    obtain ⟨p,hpr,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hn _ hx)
    exact ⟨p,mem_filter.mpr ⟨hpr.mem_primeFactors h₂ hq'.ne',
      hr x hx p (hpr.mem_primeFactors h₁ (hpos x hx).ne')⟩,mem_filter.mpr ⟨hx,h₁⟩⟩
  · intro p h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    refine le_trans (primitive_count hT hq (Nat.pos_of_mem_primeFactors h₁)
      ((filter_subset _ _).trans hs) (fun _ hx => hp _ (mem_filter.mp hx).1)
      (fun _ hx => (mem_filter.mp hx).2)) ?_
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hz h₂)

theorem medium_squares (hT : 0 ≤ T) (hz : 0 < z) (hq : q₀.Coprime q₁)
    (hs : s ⊆ grid T) (hp : ∀ x ∈ s, x.1.Coprime x.2)
    {W : ℝ} (hW : 0 ≤ W)
    (hn : ∀ x ∈ s, ∃ p : ℕ, z ≤ p ∧ (p:ℝ) ≤ W ∧ p*p ∣ form q₀ q₁ x) :
    (s.card:ℝ) ≤ W * (1+8*T^2/z^2) := by
  let P := (Icc 1 ⌊W⌋₊).filter fun p : ℕ => z ≤ (p:ℝ)
  have hP : (P.card:ℝ) ≤ W := by
    refine le_trans (Nat.cast_le.mpr (card_filter_le _ _)) ?_
    rw [Nat.card_Icc,Nat.add_sub_cancel]
    exact Nat.floor_le hW
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hP (by positivity : 0 ≤ 1+8*T^2/z^2))
  refine cover_bound (fun p => s.filter fun x => p*p ∣ form q₀ q₁ x) ?_ ?_
  · intro x hx
    obtain ⟨p,hp₁,hp₂,hd⟩ := hn _ hx
    exact ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.cast_pos.mp (hz.trans_le hp₁),
      Nat.le_floor hp₂⟩,hp₁⟩,mem_filter.mpr ⟨hx,hd⟩⟩
  · intro p h
    obtain ⟨h₁,h₂⟩ := mem_filter.mp h
    have hp' := (mem_Icc.mp h₁).1
    refine le_trans (primitive_count hT hq (Nat.mul_pos hp' hp')
      ((filter_subset _ _).trans hs) (fun _ hx => hp _ (mem_filter.mp hx).1)
      (fun _ hx => (mem_filter.mp hx).2)) ?_
    rw [Nat.cast_mul,←sq]
    exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hz.le h₂ _))

end BeyondBox.SparseSieve
