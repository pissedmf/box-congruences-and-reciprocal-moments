module

public import BeyondBox.Height.Limit

/-!
# Linearity and positivity on higher models

Use a direct limit of real divisor classes modulo linear equivalence.
A numerically trivial divisor need not have bounded height. We only use
a lower bound after adding an arbitrary positive multiple of a big class.
-/

@[expose] public section

noncomputable section

open Filter Topology Set BoxMoments
open scoped Classical

namespace BeyondBox.Height

variable {Ω : Type*} {l : Filter Ω} {v : Ω → ℝ} {f g : Ω → ℝ} {a b : ℝ}

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Polarization.Models V}
  {h : V → Ω → ℝ} {m : V →ₗ[ℝ] ℝ}

structure Rules (P : Polarization.Models V) (l : Filter Ω) (v : Ω → ℝ)
    (h : V → Ω → ℝ) : Prop where
  moderate : ∀ X, Moderate l v (h X)
  add : ∀ X Y, Same l (h (X+Y)) (fun z => h X z + h Y z)
  mul : ∀ r : ℝ, ∀ X, Same l (h (r • X)) (fun z => r * h X z)
  lower : ∀ X ∈ P.effective, ∀ t : ℝ, 0 < t →
    ∃ C : ℝ, ∀ᶠ z in l, C ≤ h (X + t • P.H) z

theorem Dominated.ultra [l.NeBot] (d : Dominated l f g) : Dominated (Ultrafilter.of l) f g := by
  obtain ⟨C,hC⟩ := d
  exact ⟨C,hC.filter_mono (Ultrafilter.of_le _)⟩

theorem Same.ultra [l.NeBot] (d : Same l f g) : Same (Ultrafilter.of l) f g :=
  ⟨d.1.ultra,d.2.ultra⟩

theorem Limit.lower [l.NeBot] (hf : Limit l v f a) (hv : Tendsto v l atTop)
    (h : ∃ C : ℝ, ∀ᶠ z in l, C ≤ f z) : 0 ≤ a := by
  obtain ⟨C,hC⟩ := h
  have hx := (hf.mul (-1)).bounded hv ⟨-C,hC.mono fun z hz => by simpa using neg_le_neg hz⟩
  linarith

theorem Rules.functional [l.NeBot] (R : Rules P l v h) (hv : Tendsto v l atTop) :
    ∃ m : V →ₗ[ℝ] ℝ, P.Positive m ∧ ∀ X, Limit (Ultrafilter.of l) v (h X) (m X) := by
  have hu := hv.mono_left (Ultrafilter.of_le _)
  obtain ⟨c,hc⟩ := simultaneous hv R.moderate
  let d : V →ₗ[ℝ] ℝ := {
    toFun := c
    map_add' := fun X Y => (hc _).eq ((hc X).add (hc Y)) hu (R.add X Y).ultra
    map_smul' := fun r X => (hc _).eq ((hc X).mul r) hu (R.mul r X).ultra }
  refine ⟨d,?_,hc⟩
  intro X hx
  by_contra! hn
  obtain ⟨t,ht,hlt⟩ := exists_pos_mul_lt (neg_pos.mpr hn) (d P.H)
  obtain ⟨C,hC⟩ := R.lower X hx t ht
  have hd : 0 ≤ d (X+t • P.H) :=
    (hc _).lower hu ⟨C,hC.filter_mono (Ultrafilter.of_le _)⟩
  rw [map_add,map_smul,smul_eq_mul] at hd
  linarith

end BeyondBox.Height
