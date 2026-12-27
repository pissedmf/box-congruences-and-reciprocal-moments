module

public import BeyondBox.CrossBase.Main
public import BeyondBox.CrossExceptional.Radical

/-!
# Counting labels over a single coordinate pair
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.CrossBase BeyondBox.GranvilleTwists
open scoped Classical

namespace BeyondBox.CrossLarge


variable {A B : ℤ} {P : ℕ} {s : Scale} {K : ℝ} {y z : Entry}

/-- Coordinates before removal of content. -/
def addr (y : Entry) : Row := (y.2.1, b y.1 y.2)

def content (y : Entry) : ℕ := (addr y).1.gcd (addr y).2

def reduced (y : Entry) : Row := ((addr y).1 / content y, (addr y).2 / content y)

theorem recover (y : Entry) :
    content y * (reduced y).1 = (addr y).1 ∧ content y * (reduced y).2 = (addr y).2 :=
  ⟨Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _), Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)⟩

theorem address_eq (hw : reduced y = reduced z) (hg : content y = content z) :
    addr y = addr z := by
  apply Prod.ext
  · rw [← (recover y).1, ← (recover z).1, hw, hg]
  · rw [← (recover y).2, ← (recover z).2, hw, hg]

theorem label_cong (h : Valid A B K P s y) :
    (y.1.q : ℤ)^2 ∣ ((addr y).1 : ℤ) - (y.1.θ : ℤ) * (addr y).2 := by
  simpa only [addr, b, Nat.cast_mul, Nat.cast_pow, mul_assoc] using h.2.cong

theorem theta_eq (hy : Valid A B K P s y) (hz : Valid A B K P s z)
    (ha : addr y = addr z) (hq : y.1.q = z.1.q) : y.1.θ = z.1.θ := by
  have hc : IsCoprime ((z.1.q : ℤ)^2) ((addr z).2 : ℤ) := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    simpa only [Int.natAbs_natCast, Int.natAbs_pow, addr] using hz.2.qcop.pow_left 2
  have hy' := label_cong hy
  have hθ := hy.1.theta
  rw [hq, ha] at hy'
  rw [hq] at hθ
  refine Nat.ModEq.eq_of_lt_of_lt ?_ hθ hz.1.theta
  rw [Nat.modEq_iff_dvd, Nat.cast_pow]
  apply hc.dvd_of_dvd_mul_right
  rw [show ((z.1.θ:ℤ)-y.1.θ)*(addr z).2 =
    ((addr z).1 - (y.1.θ:ℤ)*(addr z).2) - ((addr z).1 - (z.1.θ:ℤ)*(addr z).2) by ring]
  exact dvd_sub hy' (label_cong hz)

theorem address_unit (hy : Valid A B K P s y) (hb : 0 < (addr y).2) :
    y.2.2 = squarePart (addr y).2 := by
  apply part_unique (by exact_mod_cast hb.ne') (Int.squarefree_natCast.mpr hy.1.jfree)
  simp only [addr, b, Nat.cast_mul, Nat.cast_pow]

theorem label_injective (hy : Valid A B K P s y) (hz : Valid A B K P s z)
    (hb : 0 < (addr y).2) (ha : addr y = addr z) (hq : y.1.q = z.1.q) : y = z := by
  have hu : y.2.2 = z.2.2 := by
    rw [address_unit hy hb, address_unit hz (ha ▸ hb), ha]
  have hu' : z.2.2 ≠ 0 := by
    intro h0
    rw [ha] at hb
    simp [addr, b, h0] at hb
  have hj : y.1.j = z.1.j := by
    have he : y.1.j * y.2.2 ^ 2 = z.1.j * z.2.2 ^ 2 := congrArg Prod.snd ha
    rw [hu] at he
    exact mul_right_cancel₀ (pow_ne_zero _ hu') he
  have h₁ := Triple.ext hj hq (theta_eq hy hz ha hq)
  have h₂ : (y.2 : Row) = z.2 := Prod.ext (show (addr y).1 = (addr z).1 from congrArg Prod.fst ha) hu
  exact Sigma.ext h₁ (heq_of_eq h₂)

/-- Count an arbitrary set by the size of the fibres of its image. -/
theorem project {ι Ω : Type*} [DecidableEq Ω] (f : ι → Ω)
    (S : Finset ι) (D : ℝ)
    (h : ∀ v ∈ S.image f, ((S.filter fun y => f y = v).card : ℝ) ≤ D) :
    (S.card : ℝ) ≤ D * (S.image f).card := by
  have hm : ∀ y ∈ S, f y ∈ S.image f := fun _ hy => mem_image_of_mem f hy
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  exact (sum_le_sum h).trans_eq (by rw [sum_const, nsmul_eq_mul, mul_comm])

end BeyondBox.CrossLarge
