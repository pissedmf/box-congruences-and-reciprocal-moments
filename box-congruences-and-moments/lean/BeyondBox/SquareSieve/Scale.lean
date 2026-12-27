module

public import BeyondBox.SquareSieve.Ratio
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.GCongr

/-!
# Changing height scales and absorbing logarithms
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Classical

namespace BeyondBox.SquareSieve

/-- A lower bound expressed by finite witnesses, avoiding any finiteness
assumption on the whole family. -/
def Supply {α : Type*} (P : α → Prop) (height : α → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, 0 < A ∧ ∀ᶠ X : ℝ in atTop,
    ∃ s : Finset α, (∀ x ∈ s, P x ∧ height x ≤ X) ∧ A * X ^ (b - ε) ≤ s.card

/-- The logarithmic loss from the three prime intervals is smaller
than every fixed positive power. -/
theorem log_cube_bound {δ A : ℝ} (hδ : 0 < δ) (hA : 0 < A) :
    ∀ᶠ H : ℝ in atTop, Real.log H ^ 3 ≤ A * H ^ δ := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop 3 hδ).bound hA,
    eventually_gt_atTop (1 : ℝ)] with H h hH
  have hp : 0 < H := by linarith
  have hl := Real.log_pos hH
  simpa only [Real.norm_eq_abs, abs_of_pos (pow_pos hl 3),
    abs_of_pos (Real.rpow_pos_of_pos hp _), Real.rpow_ofNat] using h

/-- A power saving absorbs the discarded large-prime contribution. -/
theorem tail_negligible {η A B : ℝ} (hη : 0 < η) (hA : 0 < A) (hB : 0 < B)
    (b : ℝ) : ∀ᶠ H : ℝ in atTop,
    B * H ^ (b - η) ≤ A * H ^ b / Real.log H ^ 3 := by
  filter_upwards [log_cube_bound hη (div_pos hA hB), eventually_gt_atTop (1 : ℝ)]
    with H h hH
  have hp : 0 < H := by linarith
  have hl := Real.log_pos hH
  rw [le_div_iff₀ (by positivity), Real.rpow_sub hp]
  calc
    _ ≤ B * (H ^ b / H ^ η) * (A / B * H ^ η) := by gcongr
    _ = _ := by field_simp

/-- Translate the H-scale count and the size bound on the remainders
into a power lower bound for every sufficiently large Y. -/
theorem change_scale {P : ℕ → Prop} {β a b : ℝ} (hb : b < 9 / 2)
    (choose : ∀ {ε : ℝ}, 0 < ε → ∃ κ : ℝ, a < κ ∧ κ < b ∧
      (9 - 2 * κ) * (β - ε) < 5 - κ)
    (hs : ∀ κ : ℝ, a < κ → κ < b →
      ∃ A C : ℝ, 0 < A ∧ 0 < C ∧ ∀ᶠ H : ℝ in atTop,
        ∃ s : Finset ℕ, (∀ n ∈ s, P n ∧ (n : ℝ) ≤ C * H ^ (9 - 2 * κ)) ∧
          A * H ^ (5 - κ) / Real.log H ^ 3 ≤ s.card) :
    Supply P (fun n => n) β := by
  intro ε hε
  obtain ⟨κ, hk, hk', hgap⟩ := choose hε
  obtain ⟨A, C, hA, hC, hs⟩ := hs κ hk hk'
  let d := 9 - 2 * κ
  let b := β - ε
  have hd : 0 < d := by dsimp [d]; linarith
  have ht : Tendsto (fun Y : ℝ => (Y / C) ^ d⁻¹) atTop atTop :=
    (tendsto_rpow_atTop (inv_pos.mpr hd)).comp (tendsto_id.atTop_div_const hC)
  have hδ : 0 < 5 - κ - d * b := sub_pos.mpr hgap
  refine ⟨A / C ^ b, by positivity, ?_⟩
  filter_upwards [ht.eventually hs, ht.eventually (log_cube_bound hδ one_pos),
    ht.eventually (eventually_gt_atTop (1 : ℝ)), eventually_gt_atTop (0 : ℝ)]
    with Y hs' hlog hH hY
  let H := (Y / C) ^ d⁻¹
  have hp : 0 < H := lt_trans zero_lt_one hH
  have hl : 0 < Real.log H := Real.log_pos hH
  have hscale : C * H ^ d = Y := by
    rw [show H = (Y / C) ^ d⁻¹ from rfl, Real.rpow_inv_rpow (by positivity) hd.ne',
      mul_div_cancel₀ _ hC.ne']
  obtain ⟨s, hsz, hlow⟩ := hs'
  refine ⟨s, fun n hn => ⟨(hsz n hn).1, (hsz n hn).2.trans_eq hscale⟩, le_trans ?_ hlow⟩
  change A / C ^ b * Y ^ b ≤ A * H ^ (5 - κ) / Real.log H ^ 3
  rw [le_div_iff₀ (by positivity)]
  have hg : Real.log H ^ 3 ≤ H ^ (5 - κ - d * b) := by simpa only [one_mul] using hlog
  calc
    _ ≤ A / C ^ b * Y ^ b * H ^ (5 - κ - d * b) := by gcongr
    _ = A * H ^ (5 - κ) := by
      conv_lhs => arg 1; arg 2; arg 1; rw [← hscale]
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg hp.le _), ← Real.rpow_mul hp.le,
        Real.rpow_sub hp]
      field_simp

/-- Passing to objects whose discriminant is an exact positive power.
Equality of objects implies equality of their discriminants and hence
of the original squarefree parameters. -/
theorem Supply.power {α : Type*} {P : ℕ → Prop} {Q : α → Prop} {D : α → ℝ}
    {b : ℝ} (hs : Supply P (fun n => n) b) {e : ℕ} (he : 0 < e)
    (lift : ∀ n, P n → ∃ a, Q a ∧ D a = (n : ℝ) ^ e) :
    Supply Q D (b / e) := by
  intro ε hε
  have he' : 0 < (e : ℝ) := by exact_mod_cast he
  obtain ⟨A, hA, hs⟩ := hs (e * ε) (mul_pos he' hε)
  refine ⟨A, hA, ?_⟩
  filter_upwards [(tendsto_rpow_atTop (inv_pos.mpr he')).eventually hs,
    eventually_gt_atTop (0 : ℝ)] with X hs' hX
  obtain ⟨s, hsz, hlow⟩ := hs'
  let g : (n : s) → α := fun n => (lift n (hsz n n.property).1).choose
  have hg (n : s) : Q (g n) ∧ D (g n) = (n.val : ℝ) ^ e :=
    (lift n (hsz n n.property).1).choose_spec
  have inj : Function.Injective g := by
    intro n m h
    have hpow := (hg n).2.symm.trans ((congrArg D h).trans (hg m).2)
    apply Subtype.ext
    have hnm := (pow_left_inj₀ (by positivity : 0 ≤ (n.val : ℝ))
      (by positivity : 0 ≤ (m.val : ℝ)) he.ne').mp hpow
    exact_mod_cast hnm
  refine ⟨s.attach.image g, ?_, ?_⟩
  · intro a ha
    obtain ⟨n, _, rfl⟩ := mem_image.mp ha
    refine ⟨(hg n).1, ?_⟩
    rw [(hg n).2]
    calc
      _ ≤ (X ^ (e : ℝ)⁻¹) ^ e := by gcongr; exact (hsz n n.property).2
      _ = X := by rw [← Real.rpow_natCast, Real.rpow_inv_rpow hX.le he'.ne']
  · rw [card_image_of_injective _ inj, card_attach]
    rw [← Real.rpow_mul hX.le, show (e : ℝ)⁻¹ * (b - e * ε) = b / e - ε by
      field_simp] at hlow
    exact hlow

end BeyondBox.SquareSieve
