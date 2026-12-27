module

public import BeyondBox.PlaneDeformation.Conflict
public import BeyondBox.BaseCase.Empty

/-!
# Strict projected boxes on the regular part of a plane curve
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.PlaneDeformation

open Asymptotic Geometry Support SupportModels BaseCase PlaneEstimate
open BeyondBox.Height

/-- Auxiliary geometric data are indexed only by the model, two rational
weights, the finite test and a positive correction exponent. They do not
take a congruence solution set or a bound on its size as input. -/
def Geometry (pairs : FixedPair → Prop) (D : Index → Type) [∀ i, Fintype (D i)]
    (d : ℕ) : Prop :=
  0 < d → ∀ θ : Index → ℝ, (∀ i, 0 < θ i) → (∀ i, ∃ q : ℚ, θ i = q) →
    θ 0 + θ 1 < 1 → ∀ E N : ℕ, 0 < N →
    ∀ (S : Scale) (V : Fibre S (Σ i, D i)) (B : SupportModels.Base V)
      (r : ℕ), 3 ≤ r →
    ∃ C : Relative.Compactification (B.affine (κ := Slots D d) r),
      ∃ R : Relative.Resolution pairs C.chart, Nonempty (Atlas R θ E N)

variable {pairs : FixedPair → Prop} {D : Index → Type} [∀ i, Fintype (D i)]
  [∀ i, DecidableEq (D i)] {d : ℕ} {θ : Index → ℝ} {δ α : ℝ}

theorem uniform (h : Geometry pairs D d) (hv : ∀ Y, pairs Y → Y.inequality)
    (hd : 0 < d) (Q : Settings d θ δ) (hrat : ∀ i, ∃ q : ℚ, θ i = q)
    (ht : θ 0 + θ 1 < 1) (ha : 0 < α) (hn : 0 < Fintype.card (Σ i, D i))
    (hh : Height.weight Index δ < Layout.separation D α) :
    Layout.Uniform D (curves d) θ Q.E α := by
  have hN : 0 < Q.N := by
    by_contra! he
    have hn' : Q.N = 0 := by omega
    have hu := Q.margin.degree
    rw [hn',Nat.cast_zero,mul_zero] at hu
    linarith [Nat.cast_nonneg (α := ℝ) d]
  by_contra h'
  obtain ⟨X,F,⟨H⟩,hd',he⟩ := Layout.sequence ha h'
  obtain ⟨T,hT⟩ := obtain_support H.bounded ha he hn
  obtain ⟨B⟩ := prepare T.V
  obtain ⟨r,hr⟩ := Height.gap (Slots D d) B.D.E.P.slope hh
  obtain ⟨C,R,⟨Y⟩⟩ := h hd θ Q.positive hrat ht Q.E Q.N hN X.S T.V B r hr.1
  obtain ⟨A⟩ := C.chart.lifts (Eventually.of_forall (fun _ => True.intro))
  exact Y.conflict _ A Q ((FixedPair.truncated_iff pairs).mpr hv) hr hd' (sample H T hT A)

/-- Synthesis, the strict projected-box step. The number of finite
osculation tests is chosen uniformly before the prime and the curve. -/
theorem strict (h : Geometry pairs D d) (hv : ∀ Y, pairs Y → Y.inequality)
    (hd : 0 < d) (hx : PlaneGlobal.Exclude d) : PlaneEstimate.StrictBoxes D d := by
  intro α ha θ hθ hrat ht
  have hu : ∃ E, Layout.Uniform D (curves d) θ E α := by
    rcases Nat.eq_zero_or_pos (Fintype.card (Σ i, D i)) with hz|hn
    · exact ⟨1,Layout.no_digits hz ha⟩
    let σ := Layout.separation D α
    have hs : 0 < σ := by unfold σ Layout.separation; positivity
    let δ := σ/4
    obtain ⟨Q⟩ := settings hx hθ hrat ht (show 0 < δ by unfold δ; positivity)
    have hw : Height.weight Index δ < σ := by
      change (Fintype.card (Fin 2):ℝ) * δ < σ
      rw [Fintype.card_fin,Nat.cast_ofNat]
      unfold δ
      linarith
    exact ⟨Q.E,uniform h hv hd Q hrat ht ha hn hw⟩
  obtain ⟨k,C,hC,hU⟩ := hu
  refine ⟨k,C,hC,?_⟩
  intro p hp g a b hi hv G hg T hs hr
  let R := fun k y => PlaneEstimate.Regular k G (coord y)
  exact hU p a R ⟨G,hg,fun _ _ hr => hr⟩ g (fun i => Proper.width (hi i))
    (fun i => Proper.bounded (hi i) (hv i)) b T hs hr

end BeyondBox.PlaneDeformation
