module

public import BeyondBox.SupportModels.Average
public import BeyondBox.SupportModels.Diagonal

/-!
# Height arithmetic under pullback to the root cover
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.SupportModels

open Asymptotic Geometry Support LocalHeights

open BeyondBox.Height

section Comparison

variable {Ω : Type*} {l : Filter Ω} {e : ℕ} [NeZero e] {f g : Ω → Fin e → ℝ}

def Agrees (l : Filter Ω) (f g : Ω → Fin e → ℝ) :=
  ∃ C : ℝ, ∀ᶠ z in l, ∀ i, |f z i - g z i| ≤ C

omit [NeZero e] in
theorem Agrees.trans {h : Ω → Fin e → ℝ} (a : Agrees l f g) (b : Agrees l g h) :
    Agrees l f h := by
  obtain ⟨C,hc⟩ := a
  obtain ⟨D,hd⟩ := b
  refine ⟨C+D,?_⟩
  filter_upwards [hc,hd] with z hz hw i
  exact (abs_sub_le _ _ _).trans (add_le_add (hz i) (hw i))

omit [NeZero e] in
theorem Agrees.add {u v : Ω → Fin e → ℝ} (a : Agrees l f g) (b : Agrees l u v) :
    Agrees l (fun z i => f z i + u z i) (fun z i => g z i + v z i) := by
  obtain ⟨C,hc⟩ := a
  obtain ⟨D,hd⟩ := b
  refine ⟨C+D,?_⟩
  filter_upwards [hc,hd] with z hz hw i
  rw [add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (hz i) (hw i))

omit [NeZero e] in
theorem Agrees.mul (t : ℝ) (a : Agrees l f g) :
    Agrees l (fun z i => t * f z i) (fun z i => t * g z i) := by
  obtain ⟨C,hc⟩ := a
  refine ⟨|t| * C,?_⟩
  filter_upwards [hc] with z hz i
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (hz i) (abs_nonneg _)

theorem Agrees.pull {Ω' : Type*} {l' : Filter Ω'} {u : Ω' → Ω}
    (a : Agrees l f g) (hu : Tendsto u l' l) :
    Same l' (fun z => Mean.avg (f (u z))) (fun z => Mean.avg (g (u z))) := by
  obtain ⟨C,hc⟩ := a
  exact Mean.equal ⟨C,hu.eventually hc⟩

end Comparison

variable {I κ : Type*} [Fintype I] [Fintype κ] {S : Scale} {V : Fibre S I} {r : ℕ}
  {B : Base V} {G : B.Chart r κ} {O : G.Y.datum.Point → Prop} {pairs : FixedPair → Prop}


variable {C : Type} [AddCommGroup C] [Module ℝ C]
  {P : Polarization.Models C} {R : Relative.Resolution pairs G}

structure Machine (R : Relative.Resolution pairs G) (P : Polarization.Models C) where
  degree : ℕ
  [positive : NeZero degree]
  pull : Relative.Div R.B.n →+ C
  height : C → G.Point → Fin degree → ℝ
  size : ∀ X, ∃ c : ℝ, 0 ≤ c ∧ ∀ᶠ z in ordinary G,
    ∀ i, |height X z i| ≤ c * (world G z + 1)
  tensor : ∀ X Y, Agrees (ordinary G) (height (X+Y))
    (fun z i => height X z i + height Y z i)
  linear : ∀ t : ℝ, ∀ X, Agrees (ordinary G) (height (t • X))
    (fun z i => t * height X z i)
  lower : ∀ X ∈ P.effective, ∀ t : ℝ, 0 < t →
    ∃ c : ℝ, ∀ᶠ z in ordinary G, ∀ i, c ≤ height (X + t • P.H) z i
  compatible : ∀ a f, R.B.T.represents (R.B.pull a) f →
    Agrees (ordinary G) (height (pull a)) (fun z _ => Sections.total (f z))

attribute [instance] Machine.positive

namespace Machine

variable (M : Machine R P) (A : G.Lifts O) (bound : Site A.Q → Prop)

def heights (X : C) (z : Sampling.Space A) := Mean.avg (M.height X (here A z))

theorem rules (hb : ∀ z, bound z → HasSize (S.N z.i) 2 z.x z.c) :
    Rules P (Sampling.along A bound) (fun z => Real.log (S.N (Sampling.idx A z))) (M.heights A) where
  moderate X := growth A bound hb (M.size X)
  add X Y := by
    have hs := (M.tensor X Y).pull (ordinary_lift A bound)
    simp only [Mean.add] at hs
    exact hs
  mul t X := by
    have hs := (M.linear t X).pull (ordinary_lift A bound)
    simp only [Mean.mul] at hs
    exact hs
  lower X hx t ht := by
    obtain ⟨c,hc⟩ := M.lower X hx t ht
    exact ⟨c,((ordinary_lift A bound).eventually hc).mono fun _ h => Mean.lower h⟩

theorem same (X Y : C) (h : ∃ c : ℝ, ∀ᶠ z in ordinary G,
    ∃ τ : Equiv.Perm (Fin M.degree), ∀ i, |M.height X z i - M.height Y z (τ i)| ≤ c) :
    Same (Sampling.along A bound) (M.heights A X) (M.heights A Y) := by
  obtain ⟨c,hc⟩ := h
  exact Mean.same ⟨c,(ordinary_lift A bound).eventually hc⟩

end Machine

end BeyondBox.SupportModels
