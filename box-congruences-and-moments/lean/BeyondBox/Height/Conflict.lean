module

public import BeyondBox.Height.Specialization

/-!
# The two height inequalities contradict a generic family of lifts

This statement has no site-count hypothesis. The generic filter may be
empty. The subsequent sampling argument proves it is proper in a
putative counterexample.
-/

@[expose] public section

noncomputable section

open Filter BoxMoments Asymptotic Geometry BeyondBox.Sparse BeyondBox.Polarization
open scoped Classical

namespace BeyondBox.Height

variable {ι J κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype κ]
  {D W : J → Type*} [∀ j, Fintype (D j)] [∀ j, Fintype (W j)]
  {Λ : Finset (ι → ℕ)} {K N r : ℕ} {n : J → ℕ} {θ : J → ℝ} {b : ι → J}
  {C δ σ : ℝ} {ρ : ℚ} {pairs : Datum → Prop}

def weight (ι : Type*) [Fintype ι] (δ : ℝ) := Fintype.card ι * δ

structure GeometryData (pairs : Datum → Prop) (X : Inputs D W) (κ : Type*) [Fintype κ]
    (Λ : Finset (ι → ℕ)) (b : ι → J) (θ : J → ℝ) (K N r : ℕ) (n : J → ℕ)
    (δ σ C : ℝ) where
  Y : System Λ b θ K N r n δ
  Ω : Type
  generic : Filter Ω
  idx : Ω → ℕ
  h : Y.Class → Ω → ℝ
  special : Specializes X Y generic idx h
  diagonal : Arithmetic pairs κ generic (fun z => X.S.N (idx z)) r C σ (weight ι δ) (h Y.main)

variable {X : Inputs D W}

theorem GeometryData.conflict (G : GeometryData pairs X κ Λ b θ K N r n δ σ C)
    (P : Contact.Parameters Λ b θ K N ρ δ) (hg : Gap κ C σ (weight ι δ) r)
    (hd : X.Controlled θ) (hv : Truncated pairs) (hl : G.generic.NeBot) : False := by
  let v (z) := Real.log (X.S.N (G.idx z))
  have hu : Tendsto v G.generic atTop := X.growing.comp G.special.large
  obtain ⟨a,ha,h⟩ := G.special.heights.functional hu
  have ht := hu.mono_left (Ultrafilter.of_le _)
  have hi (j) : (G.Y.bundle j).Invariant a := by
    intro γ hγ V
    exact (h _).eq (h _) ht (G.special.action j γ hγ V).ultra
  have hf (j) : (G.Y.bundle j).Test a := by
    intro V hV
    obtain ⟨B,hB⟩ := G.special.bounded hd P.positive j V hV
    exact (h _).bounded ht ⟨B,hB.filter_mono (Ultrafilter.of_le _)⟩
  have h₁ := G.Y.nonnegative P a ha hi hf
  have hδ := (Cluster.rate_pos P.length).le.trans P.rate
  have hn := G.diagonal.negative hg (by unfold weight; positivity)
    (fun w => Nat.lt_trans Nat.one_pos (X.S.large (G.idx w))) hv
  have h₂ : a G.Y.main ≤ -1 := (h _).upper ht hn.ultra
  linarith

end BeyondBox.Height
