module

public import BeyondBox.FieldParameters.Geometry
public import BeyondBox.FieldParameters.Barroero

/-!
# Matching rational parameters to the unrestricted planar lattice
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open MeasureTheory BranchFactors BoxMoments.Geometry Filter

namespace Canonical
variable {τ ι : Type*} [Fintype ι] {R : Reduced τ} {m B b : ℕ} {θ : ℝ}
    {pairs : Datum → Prop} {Z : Cover R ι m B} {J : Coordinates τ}
    {f : ℝ × ℝ → ℝ} {G : Region θ}

def integerPoint (J : Coordinates τ) (w : Vector τ) : ℤ × ℤ := (coord J.u w, coord J.v w)

/-- Identification of the parameter space with non-branch lattice vectors
modulo sign and positive content. -/
structure Identification (Z : Cover R ι m B) (J : Coordinates τ) (f : ℝ × ℝ → ℝ) : Prop where
  unique : ∀ z : ℤ × ℤ, 0 < |f (Volume.realPoint z)| →
    ∃! w : Vector τ, 0 < w.2.2 ∧ integerPoint J w = z
  norm : ∀ w, height (Volume.realPoint (integerPoint J w)) = (w.2.2:ℝ) * R.h w.1
  eval : ∀ w, |f (Volume.realPoint (integerPoint J w))| =
    (w.2.2:ℝ) ^ B * Z.branch.delta (Z.f w.1)

namespace Identification
variable (W : Identification Z J f)

include W in
theorem positive (w : Vector τ) (h : 0 < w.2.2) : 0 < |f (Volume.realPoint (integerPoint J w))| := by
  rw [W.eval]
  exact mul_pos (pow_pos (by positivity) _) (Nat.cast_pos.mpr (Z.branch.delta_pos (Z.pos w.1)))

include W in
theorem lattice_count (hv : Truncated pairs) (M : Models pairs R) (hb : 0 < b) (hz : Z.bad ∣ b)
    (T Y : ℝ) (n r s : ℕ) :
    (plane Z hv M hb hz J).count (wholeBox R T) T Y n r s =
      ((Volume.lattice f (P T) (T ^ (B:ℝ) * Y) n r s).ncard:ℝ) := by
  let U := (wholeBox R T).filter fun w ↦
    (w.2.2:ℝ)^B * Z.branch.delta (Z.f w.1) ≤ T ^ (B:ℝ) * Y ∧
      coord J.u w ≡ r [ZMOD n] ∧ coord J.v w ≡ s [ZMOD n]
  let S := Volume.lattice f (P T) (T ^ (B:ℝ) * Y) n r s
  have he (w : Vector τ) : w ∈ U ↔ 0 < w.2.2 ∧ integerPoint J w ∈ S := by
    simp only [U, S, mem_filter, whole_iff, Volume.lattice, Volume.domain, Set.mem_ofPred_eq,
      W.eval, W.norm]
    constructor
    · rintro ⟨⟨hp, hh⟩, hd, hc⟩
      have h := W.positive w hp
      rw [W.eval] at h
      exact ⟨hp, ⟨⟨h, hd⟩, hh⟩, hc⟩
    · exact fun h ↦ ⟨⟨h.1, h.2.1.2⟩, h.2.1.1.2, h.2.2⟩
  change (U.card : ℝ) = (S.ncard:ℝ)
  apply congrArg (fun a : ℕ ↦ (a : ℝ))
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun w _ ↦ integerPoint J w) (fun w hw ↦ ((he w).mp hw).2) ?_ ?_
  · intro a b ha hb hab
    have hp := ((he a).mp ha).1
    exact (W.unique _ (W.positive a hp)).unique ⟨hp, rfl⟩ ⟨((he b).mp hb).1, hab.symm⟩
  · intro z hz
    obtain ⟨w, ⟨hw, rfl⟩, _⟩ := W.unique z hz.1.1.1
    exact ⟨w, (he w).mpr ⟨hw, hz⟩, rfl⟩

include W in
theorem unrestricted (hv : Truncated pairs) (M : Models pairs R) (hb : 0 < b) (hz : Z.bad ∣ b)
    (hf : Homogeneous f B) (hc : ∀ y, G.cap y = volume.real (Volume.clip f (Real.sqrt y)))
    (H : Volume.BarroeroWidmer f) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop,
      (plane Z hv M hb hz J).Unrestricted G (wholeBox R T) T D := by
  obtain ⟨D, hD, hd⟩ := H
  refine ⟨D, hD, ?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with T ht
  intro Y hy n hn r s
  have h₀ := zero_lt_one.trans_le ht
  have hB : 0 < B := by have := Z.branch.hyperbolic; omega
  rw [W.lattice_count, show (model Z hv M hb hz).degree = (B:ℝ) from rfl,
    ← Volume.scaled_area hf hB h₀ hy hc]
  exact hd (P T) (height_one ht) _ (by positivity) n hn r s

end Identification

end Canonical

end BeyondBox.FieldParameters
