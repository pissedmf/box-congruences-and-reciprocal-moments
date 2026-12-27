module

public import BeyondBox.SparseSieve.Small

/-!
# Uniform elimination of imprimitive pairs and square divisors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

/-- Separate estimates for common coordinates, primes of the two coefficients,
small square factors, intermediate square factors and the large-square tail. -/
def deletionLoss (T z B W R : ℝ) : ℝ :=
  2*T * (2*T/z)^2 + B * (1+8*T^2/z) + T * (1+8*T^2/z^2) +
  9*W + R * (1 + (2*T+1) * B)

private theorem discard (s : Finset Point) (P : Point → Prop) [DecidablePred P] {A : ℝ}
    (h : ∀ t ⊆ s, (∀ x ∈ t, ¬ P x) → (t.card:ℝ) ≤ A) :
    (s.card:ℝ) ≤ ((s.filter P).card:ℝ) + A := by
  have hc := h (s.filter fun x => ¬ P x) (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2)
  refine le_trans ?_ (add_le_add le_rfl hc)
  exact le_of_eq (by exact_mod_cast (card_filter_add_card_filter_not (s:=s) P).symm)

theorem clear_candidates {T z X B W R : ℝ} {q₀ q₁ : ℕ} {s : Finset Point}
    (hT : 0 < T) (hz : 0 < z) (hW : 0 < W) (hR : 0 ≤ R) (hXR : X ≤ R * W^2)
    (hq : q₀.Coprime q₁) (hq₁ : 0 < q₁) (hbig : 2*T < (q₀:ℝ))
    (hX : ∀ x ∈ grid T, (form q₀ q₁ x:ℝ) ≤ X)
    (hB : 1 ≤ B) (hb : DivBound X B) (hcoef : ((q₀*q₁).primeFactors.card:ℝ) ≤ B)
    (hs : s ⊆ grid T) (hrough : ∀ x ∈ s, rough z (form q₀ q₁ x))
    (hfew : ∀ x ∈ s, (form q₀ q₁ x).primeFactors.card ≤ 3) :
    (s.card:ℝ) ≤ ((family q₀ q₁ T z).card:ℝ) + deletionLoss T z B W R := by
  have hq₀ : 0 < q₀ := Nat.cast_pos.mp (lt_trans (by positivity : 0 < 2*T) hbig)
  have hpos (x) (hx : x ∈ s) := form_pos (q₁:=q₁) hT.le (hs hx) hq₀
  have he₁ := discard s (fun x => x.1.Coprime x.2) (A:=2*T*(2*T/z)^2) (by
    intro t ht hn
    refine common_coordinates hT.le hz (ht.trans hs) ?_
    intro x hx
    obtain ⟨p,hp,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp (hn _ hx)
    have hd : p ∣ form q₀ q₁ x :=
      dvd_add (dvd_mul_of_dvd_left h₁ _) (dvd_mul_of_dvd_left h₂ _)
    exact ⟨p,hrough x (ht hx) p (hp.mem_primeFactors hd (hpos x (ht hx)).ne'),h₁,h₂⟩)
  let s₁ := s.filter fun x => x.1.Coprime x.2
  have hs₁ : s₁ ⊆ s := filter_subset _ _
  have hc₁ (x) (h : x ∈ s₁) : x.1.Coprime x.2 := (mem_filter.mp h).2
  have he₂ := discard s₁ (fun x => (form q₀ q₁ x).Coprime (q₀*q₁))
    (A:=B*(1+8*T^2/z)) (by
      intro t ht hn
      exact common_primes hT.le hz hq ((ht.trans hs₁).trans hs)
        (fun _ hx => hc₁ _ (ht hx)) (fun _ hx => hrough _ (hs₁ (ht hx)))
        (fun _ hx => hpos _ (hs₁ (ht hx))) hn hcoef (Nat.mul_pos hq₀ hq₁))
  let s₂ := s₁.filter fun x => (form q₀ q₁ x).Coprime (q₀*q₁)
  have hs₂ : s₂ ⊆ s₁ := filter_subset _ _
  let avoid (Y : ℝ) (x : Point) := ∀ p : ℕ, p.Prime → p*p ∣ form q₀ q₁ x → Y < p
  have he₃ := discard s₂ (avoid T) (A:=T*(1+8*T^2/z^2)) (by
    intro t ht hn
    have hu := ht.trans hs₂
    refine medium_squares hT.le hz hq ((hu.trans hs₁).trans hs)
      (fun _ hx => hc₁ _ (hu hx)) hT.le ?_
    intro x hx
    have h := hn x hx
    unfold avoid at h
    push Not at h
    obtain ⟨p,hp,hd,hle⟩ := h
    have hi := hs₁ (hu hx)
    exact ⟨p,hrough x hi p (hp.mem_primeFactors
      (dvd_trans (dvd_mul_right _ _) hd) (hpos _ hi).ne'), hle, hd⟩)
  let s₃ := s₂.filter (avoid T)
  have hs₃ : s₃ ⊆ s₂ := filter_subset _ _
  have he₄ := discard s₃ (avoid W) (A:=9*W) (by
    intro t ht hn
    have hu := (ht.trans hs₃).trans hs₂
    refine le_trans (medium_squares hT.le hT hq ((hu.trans hs₁).trans hs)
      (fun _ hx => hc₁ _ (hu hx)) hW.le ?_) ?_
    · intro x hx
      have h := hn x hx
      unfold avoid at h
      push Not at h
      obtain ⟨p,hp,hd,hle⟩ := h
      exact ⟨p,((mem_filter.mp (ht hx)).2 p hp hd).le,hle,hd⟩
    · field_simp
      linarith)
  let s₄ := s₃.filter (avoid W)
  have hs₄ : s₄ ⊆ s₃ := filter_subset _ _
  have he₅ := discard s₄ (fun x => Squarefree (form q₀ q₁ x))
    (A:=R*(1+(2*T+1)*B)) (by
      intro t ht hn
      have hu := (((ht.trans hs₄).trans hs₃).trans hs₂).trans hs₁
      have hf := hu.trans hs
      refine large_squares hT.le hf ((form_inj hT.le hq hbig).mono hf)
        (fun _ hx => hpos _ (hu hx)) (fun _ hx => hX _ (hf hx)) hB hb hR hW hXR ?_
      intro x hx
      have h := hn x hx
      rw [Nat.squarefree_iff_prime_squarefree] at h
      push Not at h
      obtain ⟨p,hp,hd⟩ := h
      exact ⟨p,(mem_filter.mp (ht hx)).2 p hp hd,hd⟩)
  have hsub : s₄.filter (fun x => Squarefree (form q₀ q₁ x)) ⊆ family q₀ q₁ T z := by
    intro x hx
    obtain ⟨h₄,hf⟩ := mem_filter.mp hx
    have h₂ := hs₃ (hs₄ h₄)
    have h₁ := hs₂ h₂
    have h := hs₁ h₁
    exact mem_filter.mpr ⟨hs h,hc₁ x h₁,(mem_filter.mp h₂).2,hf,hfew _ h,hrough _ h⟩
  have hh := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hsub)
  dsimp only [s₁,s₂,s₃,s₄] at he₂ he₃ he₄ he₅ hh
  unfold deletionLoss
  linarith only [he₁,he₂,he₃,he₄,he₅,hh]

end BeyondBox.SparseSieve
