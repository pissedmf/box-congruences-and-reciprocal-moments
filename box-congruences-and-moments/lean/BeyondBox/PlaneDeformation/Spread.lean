module

public import BeyondBox.PlaneDeformation.Pull

/-!
# Uniform choice of the residue characteristic and field power
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.PlaneDeformation

open Asymptotic Geometry Support SupportModels Principal

variable {D : Index → Type} [∀ i, Fintype (D i)] {d E N r : ℕ}
  {S : Scale} {V : Fibre S (Σ i, D i)} {B : SupportModels.Base V}
  {G : B.Chart r (Slots D d)} {pairs : FixedPair → Prop}
  {R : Relative.Resolution pairs G} {T : Relative.Coordinates R.B}
  {I : Ideals R E N} {θ μ : Index → ℝ} {n : Index → ℕ} {δ : ℝ}
  {C : Type} [AddCommGroup C] [Module ℝ C] {P : Polarization.Models C}
  {M : Machine R P} {z : ℝ} {X : C}

namespace Restriction

open Contact Pullbacks MapSpaces

/-- The restriction data are for the fixed two bundles. Only the top
slope of the initial restriction and a single Frobenius step are given. -/
def Reductions (I : Ideals R E N) (T : Relative.Coordinates R.B)
    (M : Machine R P) (X : C) (z : ℝ) (n : Index → ℕ) (θ μ : Index → ℝ) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∃ᶠ ℓ : ℕ in atTop,
    ∃ c : Sections.Dual R.B.dim, Measures M X z c ∧
    ∃ Q : Pullbacks.Spread R T c, Q.field.p = ℓ ∧
    ∃ u : Index → ℕ → ℝ, (∀ i, u i 0 = μ i) ∧
      (∀ i, Step ℓ (u i) A) ∧
      ∀ e, Nonempty (Charts I Q n θ (fun i => u i (Q.field.b*e)) e)

theorem powers (Q : Deformations.Source) :
    Tendsto (fun e => Q.p^(Q.b*e)) atTop atTop := by
  apply (tendsto_pow_atTop_atTop_of_one_lt Q.prime.one_lt).comp
  exact tendsto_atTop_mono (fun e => Nat.le_mul_of_pos_left e Q.positive) tendsto_id

theorem nonnegative (H : Settings d θ δ) (I : Ideals R H.E H.N)
    (h : Reductions I T M X z n θ μ) :
    0 ≤ z * P.power X (M.principal T I.Z (Height.weight Index δ)) + cost r n μ := by
  let L := z * P.power X (M.principal T I.Z (Height.weight Index δ))
  by_contra! hn
  change L + cost r n μ < 0 at hn
  let w := (r:ℝ) * ∑ j, (n j:ℝ)
  obtain ⟨ε,he,hε⟩ := exists_pos_mul_lt (neg_pos.mpr hn) w
  let a := -(L + cost r n μ + w*ε)
  have ha : 0 < a := by unfold a; linarith only [hε]
  obtain ⟨A,_,hA⟩ := h
  obtain ⟨ℓ,⟨c,hc,Q,hp,u,hu,hs,hf⟩,⟨hl,hb⟩,hE⟩ :=
    (hA.and_eventually ((characteristic (D := A) he).and (eventually_gt_atTop H.E))).exists
  subst ℓ
  let B := overhead r 2 (F₀ I Q).support.card n (Marking.overhead Q.U.profile)
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (powers Q.field)
  obtain ⟨e,hm,hq⟩ := (((powers Q.field).eventually (eventually_ge_atTop H.E)).and
    (ht.eventually (eventually_gt_atTop (B/a)))).exists
  obtain ⟨Y⟩ := hf e
  have ht' := (div_lt_iff₀ ha).mp hq
  change B < (↑(Q.field.p^(Q.field.b*e)):ℝ) * a at ht'
  rw [Nat.cast_pow] at ht'
  let v := Q.field.b*e
  have hall (j) : u j v ≤ (Q.field.p:ℝ)^v * (μ j + ε) := by
    rw [← hu j]
    exact (le_add_of_nonneg_right he.le).trans (iteration (hs j) v hb)
  have hg := aggregate r n (by positivity) he.le hall
  change cost r n _ ≤ (Q.field.p:ℝ)^v * (cost r n μ + w*ε) at hg
  have hB : -B ≤ (Q.field.p:ℝ)^v * L + cost r n (fun j => u j v) :=
    comparison H I Q Y hc hE hm
  change B < (Q.field.p:ℝ)^v * a at ht'
  unfold a at ht'
  linarith only [hg,hB,ht']

end Restriction

end BeyondBox.PlaneDeformation
