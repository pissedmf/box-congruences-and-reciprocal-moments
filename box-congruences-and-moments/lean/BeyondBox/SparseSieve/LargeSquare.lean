module

public import BeyondBox.SparseSieve.Primitive
public import Mathlib.NumberTheory.Divisors

/-!
# Large square factors via the finite difference set
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

variable {T X B : ℝ} {q₀ q₁ r : ℕ} {s : Finset Point}

def difference (u : Point × Point) : ℤ × ℤ :=
  ((u.1.1:ℤ)-u.2.1,(u.1.2:ℤ)-u.2.2)

def signedForm (q₀ q₁ : ℕ) (d : ℤ × ℤ) : ℤ := d.1*q₀+d.2*q₁

theorem signed_diff (u : Point × Point) :
    signedForm q₀ q₁ (difference u) = (form q₀ q₁ u.1:ℤ) - form q₀ q₁ u.2 := by
  simp only [signedForm,difference,form,Nat.cast_add,Nat.cast_mul]
  ring

theorem difference_count (hT : 0 ≤ T) (hs : s ⊆ grid T) :
    ((s.offDiag.image difference).card : ℝ) ≤ (2*T+1)^2 := by
  have hsub : s.offDiag.image difference ⊆ window T ×ˢ window T := by
    intro d hd
    obtain ⟨⟨x,y⟩,hu,rfl⟩ := mem_image.mp hd
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hu
    have h₁ := (mem_grid hT).mp (hs hx)
    have h₂ := (mem_grid hT).mp (hs hy)
    rw [mem_product,mem_window hT,mem_window hT]
    simp only [difference,Int.cast_sub,Int.cast_natCast,abs_le]
    constructor <;> constructor <;> linarith
  refine le_trans (Nat.cast_le.mpr (card_le_card hsub)) ?_
  rw [card_product,Nat.cast_mul,← sq]
  exact pow_le_pow_left₀ (by positivity) (card_window hT) _

/-- A finite uniform divisor estimate, supplied later by the library bound. -/
def DivBound (X B : ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → (n:ℝ) ≤ X → (n.divisors.card:ℝ) ≤ B

/-- Fixing the difference vector and the positive divisor `k+k'` recovers
the two roots, hence the points themselves. No equidistribution is used. -/
theorem square_fibre (hinj : Set.InjOn (form q₀ q₁) s)
    (k : Point → ℕ) (hk : ∀ x ∈ s, form q₀ q₁ x = r * k x ^ 2)
    (d : ℤ × ℤ) :
    (s.offDiag.filter (fun u => difference u = d)).card ≤
      (signedForm q₀ q₁ d).natAbs.divisors.card := by
  let t := s.offDiag.filter (fun u => difference u = d)
  let b (u : Point × Point) := k u.1 + k u.2
  have rep (u : Point × Point) (hu : u ∈ t) :
      signedForm q₀ q₁ d ≠ 0 ∧
      signedForm q₀ q₁ d = (r:ℤ) * b u * ((k u.1:ℤ) - k u.2) := by
    obtain ⟨hu',hev⟩ := mem_filter.mp hu
    obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hu'
    rw [← hev,signed_diff]
    constructor
    · exact sub_ne_zero.mpr (by exact_mod_cast (fun h => hxy (hinj hx hy h) :
        form q₀ q₁ u.1 ≠ form q₀ q₁ u.2))
    · rw [hk _ hx,hk _ hy]
      unfold b
      push_cast
      ring
  refine card_le_card_of_injOn b ?_ ?_
  · intro u hu
    obtain ⟨hn,he⟩ := rep u hu
    refine Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp ?_,by omega⟩
    rw [he]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · intro u hu v hv h
    obtain ⟨hn,he⟩ := rep u hu
    have hv' := (rep v hv).2
    rw [← h] at hv'
    have hn' : (r:ℤ) * b u ≠ 0 := by
      intro hz
      rw [hz,zero_mul] at he
      exact hn he
    have hh := mul_left_cancel₀ hn' (he.symm.trans hv')
    unfold b at h
    have h₁ : k u.1 = k v.1 := by omega
    have h₂ : k u.2 = k v.2 := by omega
    obtain ⟨hu₁,hu₂,_⟩ := mem_offDiag.mp (mem_filter.mp hu).1
    obtain ⟨hv₁,hv₂,_⟩ := mem_offDiag.mp (mem_filter.mp hv).1
    exact Prod.ext (hinj hu₁ hv₁ (by rw [hk _ hu₁,hk _ hv₁,h₁]))
      (hinj hu₂ hv₂ (by rw [hk _ hu₂,hk _ hv₂,h₂]))

theorem square_slice (hT : 0 ≤ T) (hs : s ⊆ grid T)
    (hinj : Set.InjOn (form q₀ q₁) s) (hX : ∀ x ∈ s, (form q₀ q₁ x:ℝ) ≤ X)
    (hB : 1 ≤ B) (hb : DivBound X B) (hr : ∀ x ∈ s, ∃ k, form q₀ q₁ x = r*k^2) :
    (s.card:ℝ) ≤ 1 + (2*T+1) * B := by
  choose! k hk using hr
  have h : (s.offDiag.card : ℝ) ≤ ((s.offDiag.image difference).card : ℝ) * B := by
    refine cover_bound (fun d => s.offDiag.filter (fun u => difference u = d)) ?_ ?_
    · exact fun u hu => ⟨_,mem_image_of_mem _ hu,mem_filter.mpr ⟨hu,rfl⟩⟩
    · intro d hd
      refine le_trans (Nat.cast_le.mpr (square_fibre hinj k hk d)) (hb _ ?_ ?_)
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
        obtain ⟨hx,hy,hxy⟩ := mem_offDiag.mp hu
        rw [signed_diff,Int.natAbs_pos]
        exact sub_ne_zero.mpr (by exact_mod_cast (fun h => hxy (hinj hx hy h) :
          form q₀ q₁ u.1 ≠ form q₀ q₁ u.2))
      · obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
        obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hu
        rw [signed_diff]
        simp only [Nat.cast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_natCast,abs_le]
        constructor <;> linarith [hX _ hx,hX _ hy,Nat.cast_nonneg (α:=ℝ) (form q₀ q₁ u.1),
          Nat.cast_nonneg (α:=ℝ) (form q₀ q₁ u.2)]
  have hcard : s.card ≤ s.card * s.card := by
    rcases Nat.eq_zero_or_pos s.card with he | hp
    · simp [he]
    exact Nat.le_mul_of_pos_right s.card hp
  rw [offDiag_card,Nat.cast_sub hcard,Nat.cast_mul] at h
  have hc := h.trans (mul_le_mul_of_nonneg_right (difference_count hT hs) (by linarith))
  have h₂ : (s.card:ℝ)^2 - s.card ≤ ((2*T+1)*B)^2 := by
    rw [mul_pow]
    exact le_trans (by simpa [sq] using hc)
      (mul_le_mul_of_nonneg_left (by nlinarith : B ≤ B^2) (sq_nonneg _))
  have hp : 0 ≤ (2*T+1)*B := mul_nonneg (by positivity) (by linarith)
  by_contra! hc'
  nlinarith [sq_nonneg ((s.card:ℝ) - 1 - (2*T+1)*B),
    mul_pos (show 0 < (s.card:ℝ) - 1 - (2*T+1)*B by linarith)
      (show 0 < (s.card:ℝ) + (2*T+1)*B by linarith)]

/-- The norm of the cofactor is small. Grouping by that cofactor costs
one square slice per integer, uniformly even for composite square bases. -/
theorem large_squares (hT : 0 ≤ T) (hs : s ⊆ grid T)
    (hinj : Set.InjOn (form q₀ q₁) s) (hpos : ∀ x ∈ s, 0 < form q₀ q₁ x)
    (hX : ∀ x ∈ s, (form q₀ q₁ x:ℝ) ≤ X)
    (hB : 1 ≤ B) (hb : DivBound X B) {R W : ℝ} (hR : 0 ≤ R) (hW : 0 < W)
    (hXR : X ≤ R * W^2)
    (hlarge : ∀ x ∈ s, ∃ p : ℕ, W < p ∧ p*p ∣ form q₀ q₁ x) :
    (s.card:ℝ) ≤ R * (1 + (2*T+1) * B) := by
  let f (u : ℕ) := s.filter fun x => ∃ k, form q₀ q₁ x = u*k^2
  have hcover (x) (hx : x ∈ s) : ∃ u ∈ Icc 1 ⌊R⌋₊, x ∈ f u := by
    obtain ⟨p,hp,u,he⟩ := hlarge x hx
    have hu : 0 < u := Nat.pos_of_ne_zero (by
      intro hz; have hh := hpos x hx; rw [he,hz,mul_zero] at hh; omega)
    have hf : form q₀ q₁ x = u*p^2 := he.trans (by ring)
    refine ⟨u,mem_Icc.mpr ⟨hu,Nat.le_floor ?_⟩,mem_filter.mpr ⟨hx,p,hf⟩⟩
    apply le_of_mul_le_mul_right _ (show 0 < W^2 by positivity)
    calc
      _ ≤ (u:ℝ)*p^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW.le hp.le _) (by positivity)
      _ = (form q₀ q₁ x:ℝ) := by exact_mod_cast hf.symm
      _ ≤ _ := (hX x hx).trans hXR
  have hcost (u : ℕ) (_ : u ∈ Icc 1 ⌊R⌋₊) :
      ((f u).card:ℝ) ≤ 1 + (2*T+1) * B := by
    have hu : f u ⊆ s := filter_subset _ _
    exact square_slice (r:=u) hT (hu.trans hs) (hinj.mono hu)
      (fun _ hx => hX _ (hu hx)) hB hb (fun _ hx => (mem_filter.mp hx).2)
  have hc := cover_bound f hcover hcost
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact hc.trans (mul_le_mul_of_nonneg_right (Nat.floor_le hR)
    (by
      have : 0 < B := by linarith
      positivity))

end BeyondBox.SparseSieve
