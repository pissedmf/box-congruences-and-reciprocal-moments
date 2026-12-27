module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Power savings for finite unions of twist sets
-/

@[expose] public section

noncomputable section

open Filter Asymptotics Finset
open scoped Classical

namespace BeyondBox.TwistRank

def count {D : Type*} (R : ℝ → Finset D) (X : ℝ) : ℝ := (R X).card

def Saved (b : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ d : ℝ, d < b ∧ f =O[atTop] fun X => X ^ d

def Leading (b a : ℝ) (f : ℝ → ℝ) : Prop :=
  Saved b fun X => f X - a * X ^ b

def Law (b : ℝ) (f : ℝ → ℝ) : Prop := ∃ a : ℝ, 0 < a ∧ Leading b a f

variable {b d a : ℝ} {f g : ℝ → ℝ}

theorem law_iff : Law b f ↔ ∃ a : ℝ, 0 < a ∧ ∃ δ : ℝ, 0 < δ ∧
    (fun X => f X - a * X ^ b) =O[atTop] (fun X => X ^ (b - δ)) := by
  constructor
  · rintro ⟨a, ha, d, hd, h⟩
    exact ⟨a, ha, b - d, sub_pos.mpr hd, by simpa using h⟩
  · rintro ⟨a, ha, δ, hδ, h⟩
    exact ⟨a, ha, b - δ, sub_lt_self _ hδ, h⟩

theorem power_mono (h : d ≤ b) :
    (fun X : ℝ => X ^ d) =O[atTop] (fun X => X ^ b) := by
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with X hX
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ X) _)]
  exact Real.rpow_le_rpow_of_exponent_le hX h

theorem Saved.bound (h : Saved b f) : f =O[atTop] fun X => X ^ b := by
  obtain ⟨_, hd, hf⟩ := h
  exact hf.trans (power_mono hd.le)

theorem Saved.congr (h : Saved b f) (he : ∀ X, f X = g X) : Saved b g :=
  funext he ▸ h

theorem Saved.mono (h : Saved b f) (he : ∀ X, |g X| ≤ f X) : Saved b g := by
  obtain ⟨d, hd, hf⟩ := h
  exact ⟨d, hd, (IsBigO.of_norm_le (by simpa only [Real.norm_eq_abs] using he)).trans hf⟩

theorem Saved.add (hf : Saved b f) (hg : Saved b g) : Saved b (fun X => f X + g X) := by
  obtain ⟨d, hd, hf⟩ := hf
  obtain ⟨e, he, hg⟩ := hg
  exact ⟨max d e, max_lt hd he, (hf.trans (power_mono (le_max_left _ _))).add
    (hg.trans (power_mono (le_max_right _ _)))⟩

theorem Saved.scale (hf : Saved b f) (a : ℝ) : Saved b (fun X => a * f X) := by
  obtain ⟨d, hd, hf⟩ := hf
  exact ⟨d, hd, hf.const_mul_left a⟩

theorem saved_const (hb : 0 < b) (C : ℝ) : Saved b (fun _ => C) := by
  refine ⟨0, hb, ?_⟩
  simpa only [Real.rpow_zero, mul_one] using
    (isBigO_refl (fun _ : ℝ => (1 : ℝ)) atTop).const_mul_left C

theorem Leading.bound (hf : Leading b a f) : f =O[atTop] fun X => X ^ b := by
  have h := (Saved.bound hf).add ((isBigO_refl (fun X : ℝ => X ^ b) atTop).const_mul_left a)
  simpa only [sub_add_cancel] using h

theorem Law.bound (hf : Law b f) : f =O[atTop] fun X => X ^ b := by
  obtain ⟨_, -, h⟩ := hf
  exact h.bound

theorem Leading.transfer (hf : Leading b a f)
    (h : Saved b (fun X => g X - f X)) : Leading b a g := by
  exact (h.add hf).congr (fun X => by ring)

theorem Law.transfer (hf : Law b f) (h : Saved b (fun X => g X - f X)) : Law b g := by
  obtain ⟨a, ha, h'⟩ := hf
  exact ⟨a, ha, h'.transfer h⟩

theorem Leading.add {a' : ℝ} (hf : Leading b a f) (hg : Leading b a' g) :
    Leading b (a + a') (fun X => f X + g X) := by
  exact (Saved.add hf hg).congr (fun X => by ring)

theorem Leading.divide {w : ℝ} (hf : Leading b a f) (hw : 0 < w)
    (h : Saved b (fun X => f X - w * g X)) : Leading b (a / w) g := by
  refine (((Saved.scale hf (1 / w))).add (h.scale (-1 / w))).congr ?_
  intro X
  field_simp
  ring

theorem saved_sum {ι : Type*} (s : Finset ι) {u : ι → ℝ → ℝ}
    (h : ∀ i ∈ s, Saved b (u i)) : Saved b (fun X => ∑ i ∈ s, u i X) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨b - 1, by linarith, isBigO_zero _ _⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

end BeyondBox.TwistRank
