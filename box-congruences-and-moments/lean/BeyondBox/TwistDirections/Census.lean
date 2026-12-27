module

public import BeyondBox.TwistDirections.Linear
public import BeyondBox.TwistDirections.Shell

/-!
# The moving-height census and its two real cutoffs
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.TwistDirections

variable {n : ℕ} {P V : Type*} {T : Profiles n P} {J : Finset (Fin n)}
  {α η X C E : ℝ}

def moving (s : Finset V) (d hh : V → ℝ) (α : ℝ) :=
  s.filter fun v => hh v ≤ (1/8+α) * Real.log (d v)

def low (s : Finset V) (d : V → ℝ) (η X : ℝ) :=
  s.filter fun v => d v ≤ η^2 * X

/-- The envelope consists of primitive signed vectors with their actual square part
and the indicated profile, on positive twists up to X. A coarse height bound can be
used to make it finite. Torsion is removed only after the vector count. -/
structure Census (T : Profiles n P) (V : Type*) (J : Finset (Fin n)) (α η X C E : ℝ) where
  envelope : P → Finset V
  d : V → ℝ
  height : V → ℝ
  hh : V → ℝ
  twist : ∀ p, ∀ y ∈ envelope p, d y ∈ Set.Ioc 0 X
  positive : ∀ p, ∀ y ∈ envelope p, 0 < height y
  compare : ∀ p, ∀ y ∈ envelope p, hh y ≤ Real.log (height y) / 2 + E
  linear : ∀ p, ∀ y ∈ envelope p, ∀ i ∈ J, (T.good p i : ℝ)^2 ≤ C * height y
  pack : ∀ p ∈ T.full (4*α) η X,
    Packing (moving (envelope p) d hh α) height C (Real.sqrt X) (T.m p)
      (T.dilation X p) (T.b p)
  small : ∀ p ∈ T.full (4*α) η X,
    Packing (low (moving (envelope p) d hh α) d η X) height C (η * Real.sqrt X)
      (T.m p) (T.dilation (η^2*X) p) (T.b p)

namespace Census

variable (G : Census T V J α η X C E)

def counted (p : P) := moving (G.envelope p) G.d G.hh α
def window (p : P) := (G.envelope p).filter fun y =>
  η^2 * X < G.d y ∧ G.height y ≤ T.dilation X p / η

def vectorCount : ℝ := ∑ p ∈ T.full (4*α) η X, ((G.counted p).card : ℝ)
def coreCount : ℝ := ∑ p ∈ T.core J (4*α) η X, ((G.window p).card : ℝ)

def heightWindow (T : Profiles n P) (J : Finset (Fin n)) (α η X E : ℝ) : Prop :=
  ∀ p ∈ T.core J (4*α) η X, ∀ H d : ℝ, 0 < H →
    H ≤ T.dilation X p / η → η^2 * X ≤ d →
    Real.log H / 2 + E ≤ (1/8+α) * Real.log d

def beyondFace (T : Profiles n P) (J : Finset (Fin n)) (α η X C : ℝ) : Prop :=
  ∀ p ∈ T.baseSet (4*α) η X, p ∉ T.hood J (4*α) η X →
    ∀ H : ℝ, (∀ i ∈ J, (T.good p i : ℝ)^2 ≤ C * H) → T.dilation X p / η ≤ H

theorem inside (H : heightWindow T J α η X E) {p} (hp : p ∈ T.core J (4*α) η X) :
    G.window p ⊆ G.counted p := by
  intro y hy
  obtain ⟨he,hd,hh⟩ := mem_filter.mp hy
  exact mem_filter.mpr ⟨he, (G.compare p y he).trans
    (H p hp _ _ (G.positive p y he) hh hd.le)⟩

theorem upper {p} (hp : p ∈ T.full (4*α) η X) :
    ((G.counted p).card:ℝ) ≤ archCost C * Real.sqrt X * T.b p :=
  (G.pack p hp).total

theorem far {p} (hp : p ∈ T.full (4*α) η X)
    (hη : 0 < η) (hη' : η < 1) (hc : 0 < C) :
    ((farSet (G.counted p) G.height (T.dilation X p / η)).card:ℝ) ≤
      archCost C * Real.sqrt X * (η * T.b p) := by
  have hr : 1 ≤ η⁻¹ := (one_le_inv₀ hη).mpr hη'.le
  rw [div_eq_inv_mul]
  refine ((G.pack p hp).far hr).trans ?_
  rw [div_inv_eq_mul]
  have hb := T.major.nonneg p
  unfold archCost
  linarith [show 0 ≤ C * (C^2+2) * Real.sqrt X * T.b p * η by positivity]

theorem window_loss {p} (hp : p ∈ T.full (4*α) η X)
    (hη : 0 < η) (hη' : η < 1) (hc : 0 < C) :
    ((G.counted p).card:ℝ) - (G.window p).card ≤
      archCost C * Real.sqrt X * (3 * η * T.b p) := by
  let near := low (G.counted p) G.d η X
  let far := farSet (G.counted p) G.height (T.dilation X p / η)
  have hcov : G.counted p ⊆ (G.window p ∪ near) ∪ far := by
    intro y hy
    by_cases h : G.d y ≤ η^2 * X
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hy,h⟩))))
    by_cases hy' : T.dilation X p / η ≤ G.height y
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hy,hy'⟩))
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl
      (mem_filter.mpr ⟨(mem_filter.mp hy).1,lt_of_not_ge h,le_of_not_ge hy'⟩))))
  have ht : ((G.counted p).card:ℝ) ≤ (G.window p).card + (near.card:ℝ) + far.card := by
    exact_mod_cast (card_le_card hcov).trans
      ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have hsmall : (near.card:ℝ) ≤ archCost C * (η * Real.sqrt X) * T.b p :=
    (G.small p hp).total
  have hfar : (far.card:ℝ) ≤ _ := G.far hp hη hη' hc
  have hb := T.major.nonneg p
  have ha : 0 ≤ archCost C := by unfold archCost; positivity
  linarith [show 0 ≤ archCost C * Real.sqrt X * (η * T.b p) by positivity]

theorem outside (H : beyondFace T J α η X C) {p}
    (hp : p ∈ T.full (4*α) η X) (hb : p ∈ T.baseSet (4*α) η X)
    (ho : p ∉ T.hood J (4*α) η X) (hη : 0 < η) (hη' : η < 1) (hc : 0 < C) :
    ((G.counted p).card:ℝ) ≤ archCost C * Real.sqrt X * (η * T.b p) := by
  have hs : G.counted p ⊆ farSet (G.counted p) G.height (T.dilation X p / η) := by
    intro y hy
    exact mem_filter.mpr ⟨hy, H p hb ho _ (G.linear p y (mem_filter.mp hy).1)⟩
  exact (Nat.cast_le.mpr (card_le_card hs)).trans (G.far hp hη hη' hc)

end Census

end BeyondBox.TwistDirections
