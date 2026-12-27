module

public import BeyondBox.ProgressionShift.Base

/-!
# Ratio multiplicities and the energy of a common container
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProgressionShift

variable {p : ℕ} [Fact p.Prime]

def pairs (A B : Finset (ZMod p)) : Finset (ZMod p × ZMod p) :=
  (B ×ˢ A).filter (fun z => z.1 ≠ 0)

def fibre (A B : Finset (ZMod p)) (x : ZMod p) :=
  (pairs A B).filter (fun z => z.2 / z.1 = x)

/-- Swap the two denominators. This includes the zero ratio. -/
theorem ratio_energy {A B S : Finset (ZMod p)} (hA : A ⊆ S) (hB : B ⊆ S) :
    ∑ x : ZMod p, ((fibre A B x).card : ℝ)^2 ≤ (S.mulEnergy S : ℝ) := by
  let Q := ((pairs A B) ×ˢ (pairs A B)).filter
    (fun z => z.1.2 / z.1.1 = z.2.2 / z.2.1)
  have he : ∑ x : ZMod p, (fibre A B x).card^2 = Q.card := by
    rw [card_eq_sum_card_fiberwise (f := fun z => z.1.2 / z.1.1)
      (s := Q) (t := univ) (fun _ _ => mem_univ _)]
    apply sum_congr rfl
    intro x _
    rw [sq, ← card_product]
    congr 1
    ext z
    simp only [Q, fibre, mem_product, mem_filter]
    constructor
    · rintro ⟨⟨h1,e1⟩,h2,e2⟩
      exact ⟨⟨⟨h1,h2⟩,e1.trans e2.symm⟩,e1⟩
    · rintro ⟨⟨⟨h1,h2⟩,e⟩,e1⟩
      exact ⟨⟨h1,e1⟩,h2,e.symm.trans e1⟩
  have hc : Q.card ≤ S.mulEnergy S := by
    unfold mulEnergy
    apply card_le_card_of_injOn (fun z => ((z.1.2,z.2.2),z.2.1,z.1.1))
    · intro z hz
      obtain ⟨hz,hq⟩ := mem_filter.mp hz
      obtain ⟨h1,h2⟩ := mem_product.mp hz
      obtain ⟨h1,hb1⟩ := mem_filter.mp h1
      obtain ⟨h2,hb2⟩ := mem_filter.mp h2
      obtain ⟨ht1,ha1⟩ := mem_product.mp h1
      obtain ⟨ht2,ha2⟩ := mem_product.mp h2
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_product.mpr ⟨hA ha1,hA ha2⟩, mem_product.mpr ⟨hB ht2,hB ht1⟩⟩,
        (div_eq_div_iff hb1 hb2).mp hq⟩
    · rintro ⟨⟨_,_⟩,_,_⟩ _ ⟨⟨_,_⟩,_,_⟩ _ e
      simp only [Prod.mk.injEq] at e ⊢
      tauto
  exact_mod_cast he.le.trans hc

def summand (χ : DirichletCharacter ℂ p) (U : ℕ) (z : ZMod p × ZMod p) : ℝ :=
  if z.1 ≠ 0 then short χ U (z.2 / z.1) else 0

def shifted (χ : DirichletCharacter ℂ p) (U : ℕ) (A B : Finset (ZMod p)) : ℝ :=
  ∑ z ∈ B ×ˢ A, summand χ U z

theorem summand_nonneg (χ : DirichletCharacter ℂ p) (U : ℕ) (z : ZMod p × ZMod p) :
    0 ≤ summand χ U z := by
  unfold summand short
  split <;> positivity

theorem sum_power (χ : DirichletCharacter ℂ p) (U : ℕ) (A B : Finset (ZMod p))
    {k : ℕ} (hk : 0 < k) :
    ∑ z ∈ B ×ˢ A, (summand χ U z)^k =
      ∑ x : ZMod p, ((fibre A B x).card : ℝ) * short χ U x ^ k := by
  have hs : ∑ z ∈ B ×ˢ A, (summand χ U z)^k =
      ∑ z ∈ pairs A B, short χ U (z.2 / z.1) ^ k := by
    simp only [summand, pairs, sum_filter, ite_pow, zero_pow hk.ne']
  rw [hs, ← sum_fiberwise (pairs A B) (fun z => z.2 / z.1)]
  apply sum_congr rfl
  intro x _
  change ∑ z ∈ fibre A B x, _ = _
  calc
    _ = ∑ _z ∈ fibre A B x, short χ U x ^ k := sum_congr rfl fun z hz => by
      rw [(mem_filter.mp hz).2]
    _ = _ := by simp

/-- Jensen over all pairs, followed by Cauchy--Schwarz over ratios. -/
theorem amplification (χ : DirichletCharacter ℂ p) (U : ℕ)
    {A B S : Finset (ZMod p)} (ha : A.Nonempty) (hb : B.Nonempty)
    (hA : A ⊆ S) (hB : B ⊆ S) {k : ℕ} (hk : 0 < k) :
    let M := (B.card : ℝ) * A.card
    (shifted χ U A B / M)^(2*k) * M^2 ≤
      (S.mulEnergy S : ℝ) * ∑ x : ZMod p, short χ U x ^ (2*k) := by
  intro M
  have hM : 0 < M := mul_pos (by exact_mod_cast hb.card_pos) (by exact_mod_cast ha.card_pos)
  have he : ∑ _z ∈ B ×ˢ A, M⁻¹ = 1 := by
    simpa [M, card_product] using mul_inv_cancel₀ hM.ne'
  have hj := Real.pow_arith_mean_le_arith_mean_pow (B ×ˢ A)
    (fun _ => M⁻¹) (summand χ U) (fun _ _ => by positivity) he
    (fun z _ => summand_nonneg χ U z) k
  rw [← mul_sum, ← mul_sum, ← shifted, ← div_eq_inv_mul, ← div_eq_inv_mul,
    le_div_iff₀ hM, sum_power χ U A B hk] at hj
  simp only [mul_comm 2 k]
  rw [pow_mul, ← mul_pow]
  have hn : 0 ≤ shifted χ U A B := sum_nonneg fun z _ => summand_nonneg χ U z
  refine (pow_le_pow_left₀ (by positivity) hj 2).trans ?_
  refine (sum_mul_sq_le_sq_mul_sq univ (fun x => ((fibre A B x).card : ℝ))
    (fun x => short χ U x ^ k)).trans ?_
  simp only [← pow_mul]
  exact mul_le_mul_of_nonneg_right (ratio_energy hA hB) (sum_nonneg fun x _ => by
    unfold short
    positivity)

end BeyondBox.ProgressionShift
