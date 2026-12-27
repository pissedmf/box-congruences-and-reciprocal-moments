module

public import BeyondBox.MomentGeometry.Series
public import BeyondBox.MomentGeometry.Records
public import BeyondBox.MomentGeometry.Surface
public import BeyondBox.MomentGeometry.Graph

/-!
# Incompatibility of the two geometric height tests on a stable support
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments BoxMoments.Asymptotic BoxMoments.Geometry BeyondBox.ModularMoment
open scoped Classical

namespace BeyondBox.MomentGeometry.Arithmetic

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t r K N R B : ℕ}
  {d : Fin t → ℕ} {C₀ C C₁ θ v σ : ℝ} {s : ℚ}
  {pairs : Datum → Prop}

open MomentGeometry.Contact MomentGeometry.Selection

/-- Fixed models and their height functions. The class comparison takes
place on the model before adding the form and auxiliary integers. -/
structure Model (pairs : Datum → Prop) (A : Series ι d C₀ r C v K)
    (J : Fin t ↪ window ι d) (θ σ : ℝ) (N R B : ℕ) (C₁ : ℝ) where
  Y : ComparisonClass (Lift.degree d J) θ v K N R r
  Ω : Type
  generic : Filter Ω
  idx : Ω → ℕ
  large : Tendsto idx generic U
  z : Ω → Record (Block ι r) R
  prime : ∀ w, (z w).p = (A.A (idx w)).S.p
  h : Y.Class → Ω → ℝ
  rules : Height.Rules Y.models generic (fun w => Real.log (z w).p) h
  action : ∀ i, ∀ γ ∈ Y.symmetries, ∀ V, Height.Same generic
    (h ((Y.bundle i).det (Slope.conjugate γ V))) (h ((Y.bundle i).det V))
  frames : ∀ i V, Slope.Defined Y.symmetries V → ∃ L : ℝ, ∀ᶠ w in generic,
    Nonempty (Joint.Frames ((A.A (idx w)).P.s i) ((A.A (idx w)).P.a i) v
      (h ((Y.bundle i).det V) w) L)
  heights : Heights pairs generic z B C₁ σ
    (loss ι (Lift.degree d J) θ (Cluster.rate K)) (h Y.main)

variable {A : Series ι d C₀ r C v K} {J : Fin t ↪ window ι d}

namespace Model

variable (G : Model pairs A J θ σ N R B C₁)

/-- Realization on a common chart. Restrictions and bases are supplied
before selection. An admissible product point must lift to the required
open of the fixed model with the original parameters and test. -/
def Charts (T : A.Selected J σ) :=
  1 ≤ B ∧ σ < B ∧ ∃ e : ℕ, ∀ E ∈ G.generic, ∃ q q' D₀ L : ℝ,
    T.support.τ < q ∧ q < q' ∧ q' < T.support.τ + T.support.β ∧
    ∀ᶠ i in U, OpenData (A.A i).S.p (T.support.T i) B e σ T.support.τ q q' D₀ L
      (fun z : Record (Block ι r) R =>
        (∀ j, (A.A i).unit J T.b (z.x j) ∧
          ∀ a, 0 < Systems.evaluate (window ι d) ((A.A i).matrix J) a
            ((A.A i).projection (z.x j)) ∧
            ((A.A i).S.p : ℤ) ∣ Systems.evaluate (window ι d) ((A.A i).matrix J) a
              ((A.A i).projection (z.x j))) →
        ∃ w ∈ E, G.idx w = i ∧ G.z w = z)

theorem available {T : A.Selected J σ} (hs : 0 < σ) (h : G.Charts T) :
    G.generic.NeBot := by
  apply forall_mem_nonempty_iff_neBot.mp
  intro E hE
  obtain ⟨hB,hσ,e,hh⟩ := h
  obtain ⟨q,q',D₀,L,hq,hqq,hβ,hD⟩ := hh E hE
  have hc := calibrate (κ := Block ι r) (R := R) A.scale hs T.support.floor hq hqq hβ D₀ L
  have hl := A.scale.compare hσ 2
  obtain ⟨i,h₁,h₂,h₃,h₄,h₅,h₆⟩ := (hD.and ((Series.Selected.valid A J T).and
    (hc.and (hl.and ((T.support.stable.many 1).and T.support.stable.subset))))).exists
  rw [Real.rpow_natCast,mul_comm] at h₄
  rw [Nat.cast_one,one_mul] at h₅
  have hb (x) (hx : x ∈ T.support.T i) (j : Block ι r) :
      0 ≤ x j ∧ x j < ((A.A i).S.p:ℤ) := by
    have hx' := (mem_filter.mp (h₆ hx)).1
    have hm := Fintype.mem_piFinset.mp ((A.A i).properties hx').1 j.1
    obtain ⟨ha,hu⟩ := (Widths.mem_grid _ _).mp hm j.2
    exact ⟨ha,hu.trans_le (Int.ofNat_le.mpr ((A.A i).side j.1 j.2))⟩
  obtain ⟨z,hz,hy⟩ := h₁.hit hB h₄ hb h₅.le h₃
  obtain ⟨w,hw,_⟩ := hy (fun j => h₂ _ (hz j))
  exact ⟨w,hw⟩

theorem bounded (hc : 0 ≤ C) (hv : 0 ≤ v) (i : ι)
    (V) (hV : Slope.Defined G.Y.symmetries V) :
    ∃ L : ℝ, ∀ᶠ w in G.generic, G.h ((G.Y.bundle i).det V) w ≤ L := by
  obtain ⟨L,hL⟩ := G.frames i V hV
  refine ⟨L + Real.log (Cut.geometric r * max 1 C),?_⟩
  filter_upwards [hL] with w hw
  obtain ⟨F⟩ := hw
  exact F.bounded hv ((A.A (G.idx w)).determinant hc i)

theorem conflict {T : A.Selected J σ} (h : G.Charts T)
    (P : Buffer (window ι d) K N θ s v) (hr : Rates θ s v)
    (hg : Gap (Block ι r) B C₁ σ (loss ι (Lift.degree d J) θ (Cluster.rate K)) R)
    (hc : 0 ≤ C) (hs : 0 < σ) (V : Truncated pairs) : False := by
  have := G.available hs h
  let u := fun w => Real.log (G.z w).p
  have hu : Tendsto u G.generic atTop := by
    have hn : Tendsto A.scale.N (U : Filter ℕ) atTop := tendsto_atTop.mpr A.scale.eventually
    have he : u = fun w => Real.log (A.scale.N (G.idx w)) := by
      funext w
      unfold u
      rw [G.prime]
      rfl
    rw [he]
    exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (hn.comp G.large))
  obtain ⟨a,ha,hh⟩ := G.rules.functional hu
  have ht := hu.mono_left (Ultrafilter.of_le _)
  have hi (j) : (G.Y.bundle j).Invariant a := by
    intro γ hγ W
    exact (hh _).eq (hh _) ht (G.action j γ hγ W).ultra
  have hf (j) : (G.Y.bundle j).Test a := by
    intro W hW
    obtain ⟨L,hL⟩ := G.bounded hc hr.base j W hW
    exact (hh _).bounded ht ⟨L,hL.filter_mono (Ultrafilter.of_le _)⟩
  have h₁ := G.Y.nonnegative hr P a ha hi hf
  have hn := G.heights.negative hg (loss_nonneg ι _ θ P.length) V
  have h₂ : a G.Y.main ≤ -1 := (hh _).upper ht hn.ultra
  linarith

end Model

end BeyondBox.MomentGeometry.Arithmetic
