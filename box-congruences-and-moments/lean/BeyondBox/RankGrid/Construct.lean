module

public import BeyondBox.RankGrid.Integral
public import BeyondBox.RankGrid.Vectors
public import BeyondBox.RankGrid.Adapter

/-!
# Assembly of the finite test at any chosen resolution
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter MeasureTheory BeyondBox.TwistParameters BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.RankGrid

open scoped Pointwise

def TranslateBound (f : ℤ[X]) (n : ℕ) (C : ℝ) : Prop :=
  ∀ (positive : Bool) (critical : Prop)
    (lo hi : RealPair) (R s T P : ℝ), 0 < T → 0 ≤ R → T*R ≤ P →
    let W := T • region f n positive critical lo hi R s
    ∀ D : Finset Vector, (∀ v, v ∈ D ↔ embed v ∈ W) →
      PlaneLattice D (volume.real W) P C

theorem translate_max {f : ℤ[X]} {n : ℕ} {C C' : ℝ}
    (h : TranslateBound f n C) (hc : C ≤ C') : TranslateBound f n C' := by
  intro positive critical lo hi R s T P hT hR hP W D hd d hpos z
  have hp := (mul_nonneg hT.le hR).trans hP
  exact (h positive critical lo hi R s T P hT hR hP D hd d hpos z).trans
    (mul_le_mul_of_nonneg_right hc (by positivity))

variable {A U J I : Type} [MeasurableSpace A] [MeasurableSpace U] [Fintype I]
  [Fintype J] [Nonempty J] {f : ℤ[X]} {n : ℕ} {positive : Bool}
  {hn : 6 ≤ n} {p : Density f n positive} {D : Degrees J I}
  {accepted : ℝ → Finset (Params f n positive)}
  {points : Params f n positive → J → I → ℝ} {c β : ℝ}
  {B : Binding (A × U) (base hn p) D accepted points c β}
  {S : Binding.Samples B} {ν : Measure U} {R : Local ν}
  {σ : Measure A} {limit : ℕ → A → ℝ}

  [IsFiniteMeasure ν] [IsFiniteMeasure σ] {X L Y C : ℝ} {q : ℕ} [NeZero q]
  {e : ℕ × ℕ}

namespace Presentation

variable (P : Presentation R S σ limit)

theorem construct (M : Binding.Model S) (hμ : ∀ t, M.μ t = σ.prod (R.stratum f n t))
    (hZ : ∀ t x, M.Z t x = limit t x.1)
    (hd : f.natDegree ≤ n) (hd' : n ≤ f.natDegree + 1) (h : ComplexSimple f)
    (hc : 4 ≤ C) (htr : TranslateBound f n C)
    (hX : 0 < X) (hL : 1 ≤ L) (hm : localMod P.bad L ∣ q)
    (hp : 0 < e.1*e.2) (hs : (e.1*e.2)^2 ∣ q)
    (hY : scale β X * S.disk ≤ Y) (b : Bool) :
    ∃ G : Plane.Grid ((base hn p).box Y) (base hn p).part (S.pass X L b)
      (M.volume L b) e (X^β) Y C,
      G.q = q ∧ (G.cells.card:ℝ) ≤ P.G.H * L * (G.q:ℝ)^2 := by
  have hT := scale_pos β hX
  have hb (i : ℕ × Residue q) : scale β X * P.radius L b q i ≤ Y :=
    (mul_le_mul_of_nonneg_left (P.radius_bounds hL b i).2 hT.le).trans hY
  have he (i : ℕ × Residue q) : volume.real (scale β X • P.patch L b q e.1 i) =
      X^β * volume.real (P.patch L b q e.1 i) := by
    rw [volume_dilation _ hT,scale_squared _ hX]
  let G : RankSlack.Cells (P.labels L q e.1 e.2) ((base hn p).box Y) (base hn p).part
      (S.pass X L b) (M.volume L b) e (X^β) Y C q := {
    vec := Subtype.val
    inj := Subtype.val_injective
    owner := P.owner L q
    D := P.vectors X L Y b q e.1
    r := Prod.snd
    area := fun i => volume.real (P.patch L b q e.1 i)
    mass := fun i => R.mass f n q i.2
    lattice := by
      intro i _
      rw [← he i]
      exact htr positive _ _ _ _ _ _ _ hT (P.radius_bounds hL b i).1 (hb i) _
        (window_iff hT (hb i))
    bounded := by
      intro i _
      rw [← he i]
      exact (volume_bound hT (P.radius_bounds hL b i).1 (hb i)).trans
        (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
    box := fun i _ _ hx => window_box hT (hb i) hx
    unit := by
      intro i hi x hx
      have hr := (mem_product.mp hi).2
      rw [← hx,class_iff hs] at hr
      exact hr.2
    forward := P.forward hd hX hL hm hs hY b
    backward := P.backward hd hX hL hm hs hY b
    residue := fun i hi => R.mass_sum hd hd' h (mem_product.mp hi).2
    integral := P.disintegrate M hμ hZ hL hm b hp hs
  }
  obtain ⟨G',hq,hn⟩ := grid_with_modulus G
  exact ⟨G',hq,by rw [hn,hq]; exact P.labels_card hL⟩

end Presentation

end BeyondBox.RankGrid
