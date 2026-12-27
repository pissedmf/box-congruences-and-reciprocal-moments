module

public import BeyondBox.BilliardTable.Slots

/-!
# Counting the products for each small factor
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BilliardTable

open BeyondBox.BilliardLaw BeyondBox.Pairs BeyondBox.Pairs.PrimeBins

def price (i : ℕ) (L : ℝ) := L * (X i / (100 * log (X i)) ^ 2) / 2

variable {i a : ℕ} {z L : ℝ} {D F : Finset ℕ}

theorem price_nonneg (i : ℕ) (hL : 0 ≤ L) : 0 ≤ price i L := by
  have := X_pos i
  unfold price
  positivity

theorem pieces_lower (mt : Mertens) (ha : Small i z a) (hs : Scale i z)
    (hD : Selection a D) (hd : L ≤ D.card) (hF : F.card ≤ 2) :
    price i L * (a : ℝ)⁻¹ ≤ ((pieces i a D F).card : ℝ) := by
  have hx := X_pos i
  have hlog : 0 < log (X i) := by linarith [hs.large]
  let V := X i / (100 * log (X i)) ^ 2 * (a : ℝ)⁻¹
  have hV : 0 ≤ V := by unfold V; positivity
  have hl : L * V ≤ ((slots i a D F).card : ℝ) := by
    refine (mul_le_mul_of_nonneg_right hd hV).trans ?_
    rw [slots, card_sigma, Nat.cast_sum]
    conv_lhs => rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun d hd => ?_
    have hd' := hD.divides d hd
    let e := a / d
    have he : e ∣ a := Nat.div_dvd_of_dvd hd'
    have hp := ha.count mt hs hd' (show F.card ≤ 3 by omega)
    have hq (p : ℕ) (_ : p ∈ choices i d \ F) :
        √(X i) / e / (100 * log (X i)) ≤ ((choices i e \ insert p F).card : ℝ) :=
      ha.count mt hs he ((card_insert_le p F).trans (by omega))
    rw [card_sigma, Nat.cast_sum]
    refine le_trans ?_ (sum_le_sum hq)
    rw [sum_const, nsmul_eq_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (by positivity))
    have heq : (a : ℝ) = d * (e : ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hd').symm
    unfold V
    rw [heq]
    rw [show √(X i) / d / (100 * log (X i)) * (√(X i) / e / (100 * log (X i))) =
      (√(X i)) ^ 2 / (100 * log (X i)) ^ 2 * ((d : ℝ) * e)⁻¹ by
      simp only [div_eq_mul_inv, mul_inv, sq]; ring, sq_sqrt hx.le]
  have hu : ((slots i a D F).card : ℝ) ≤ (pieces i a D F).card * (2 : ℝ) :=
    by exact_mod_cast slots_bound ha hs hD F
  unfold price
  unfold V at hl
  linarith

theorem pieces_unique {b : ℕ} {E : Finset ℕ} (ha : Small i z a) (hb : Small i z b)
    (hs : Scale i z) (hD : Selection a D) (hE : Selection b E)
    {n : ℕ} (hn : n ∈ pieces i a D ∅) (hn' : n ∈ pieces i b E ∅) : a = b := by
  obtain ⟨_,p,q,h,pp,pq,hp,hq,_⟩ := pieces_spec ha hs hD hn
  obtain ⟨_,r,s,h',pr,ps,hr,hs',_⟩ := pieces_spec hb hs hE hn'
  apply Nat.dvd_antisymm
  · apply (ha.coprime (rough_mul (rough_prime pr hr) (rough_prime ps hs'))).dvd_of_dvd_mul_right
    rw [← h', h]
    exact dvd_mul_right _ _
  apply (hb.coprime (rough_mul (rough_prime pp hp) (rough_prime pq hq))).dvd_of_dvd_mul_right
  rw [← h, h']
  exact dvd_mul_right _ _

theorem pieces_away {b : ℕ} {E : Finset ℕ} (ha : Small i z a) (hb : Small i z b)
    (hs : Scale i z) (hD : Selection a D) (hE : Selection b E)
    (hab : a.Coprime b) {n : ℕ} (hn : n ∈ pieces i a D ∅) :
    ∃ F : Finset ℕ, F.card ≤ 2 ∧ ∀ m ∈ pieces i b E F, n.Coprime m := by
  obtain ⟨_,p,q,h,pp,pq,hp,hq,_⟩ := pieces_spec ha hs hD hn
  refine ⟨{p,q}, (card_insert_le p {q}).trans (by simp), ?_⟩
  intro m hm
  obtain ⟨_,r,s,h',pr,ps,hr,hs',hrF,hsF⟩ := pieces_spec hb hs hE hm
  simp only [mem_insert, mem_singleton, not_or] at hrF hsF
  rw [h,h']
  apply Nat.Coprime.mul_left
  · exact hab.mul_right (ha.coprime (rough_mul (rough_prime pr hr) (rough_prime ps hs')))
  apply Nat.Coprime.mul_right
  · exact (hb.coprime (rough_mul (rough_prime pp hp) (rough_prime pq hq))).symm
  exact (((Nat.coprime_primes pr pp).mpr hrF.1).mul_right
    ((Nat.coprime_primes pr pq).mpr hrF.2) |>.mul_left
    (((Nat.coprime_primes ps pp).mpr hsF.1).mul_right
      ((Nat.coprime_primes ps pq).mpr hsF.2))).symm

end BeyondBox.BilliardTable
