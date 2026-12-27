module

public import BeyondBox.TwistLong.Presentation

/-!
# From projective samples to primitive vectors of both signs
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLong

open BeyondBox.TwistFrames BeyondBox.TwistCensus
open BeyondBox.GranvilleTwists OAI.NumberTheory.Vojta

variable {A B : ℤ} {v : Vec}

theorem regular_of_weight (hw : 1 ≤ weight A B v) : regular v := by
  obtain ⟨hp, hq⟩ := weight_support hw
  exact ⟨hp, fun h => hq (by rw [Q, h, zero_mul])⟩

def sample (hw : 1 ≤ weight A B v) : Arg A B :=
  ⟨some (arg v), by rw [binary_at, raw_eq (regular_of_weight hw)]; exact (weight_support hw).2⟩

theorem sample_height (hw : 1 ≤ weight A B v) : rHeight (sample hw) = H v := by
  rw [H_eq (regular_of_weight hw)]
  simp [rHeight, sample, TwistAsymptotic.naive]

theorem sample_weight (hw : 1 ≤ weight A B v) :
    (multiplier A B (sample hw) : ℝ) = weight A B v := by
  rw [weight, ite_eq_left (weight_support hw)]
  have he : value A B (sample hw) = Q A B v :=
    (binary_at _ _ _).trans (raw_eq (regular_of_weight hw))
  rw [multiplier, he]

theorem sample_unique {w : Vec} {hv : 1 ≤ weight A B v} {hw : 1 ≤ weight A B w}
    (hx : sample hv = sample hw) (hs : side v = side w) : v = w := by
  have he : arg v = arg w := Option.some.inj (congrArg Subtype.val hx)
  exact (arg_inverse (regular_of_weight hv)).symm.trans (by
    rw [he, hs, arg_inverse (regular_of_weight hw)])

theorem box (hd : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) (P : Presentation A B)
    (v : TruncatedHeightInequality) : TwistKummer.BoxBound H (weight A B) := by
  intro ε he
  obtain ⟨C, hc, hb⟩ := argument_box hd P v ε he
  refine ⟨C * 2, by positivity, ?_⟩
  intro R Y hR hY S hS
  have hw (z : S) : 1 ≤ weight A B z.val := hY.trans (hS z.val z.property).2
  let T := S.attach.image (fun z => sample (hw z))
  have hT : (T.card : ℝ) ≤ C * R ^ ε * (1 + R ^ 2 / Y) := by
    apply hb _ _ hR hY
    intro y hy
    obtain ⟨z, _, rfl⟩ := mem_image.mp hy
    change rHeight (sample (hw z)) ≤ R ∧ Y ≤ (multiplier A B (sample (hw z)) : ℝ)
    rw [sample_height, sample_weight]
    exact hS z.val z.property
  have hcard : S.attach.card ≤ (T ×ˢ (univ : Finset Bool)).card := by
    apply card_le_card_of_injOn (fun z : S => (sample (hw z), side z.val))
    · intro z hz
      exact mem_product.mpr ⟨mem_image_of_mem _ hz, mem_univ _⟩
    · intro z _ w _ h
      exact Subtype.ext (sample_unique (Prod.mk.inj h).1 (Prod.mk.inj h).2)
  rw [card_attach, card_product, card_univ, Fintype.card_bool] at hcard
  calc
    _ ≤ (T.card : ℝ) * 2 := by exact_mod_cast hcard
    _ ≤ _ := (mul_le_mul_of_nonneg_right hT (by norm_num : (0 : ℝ) ≤ 2)).trans_eq (by ring)

end BeyondBox.TwistLong
