module

public import BeyondBox.PlaneDeformation.Frame
public import BeyondBox.PlaneDeformation.Proper

/-!
# Uniform sampling with the gradient and all finite flags
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.PlaneDeformation

open Asymptotic Geometry Support LocalHeights BaseCase Sparse BeyondBox.Height PlaneEstimate

def curves (d : ℕ) : Sparse.Family PlaneRows := fun p _ T =>
  ∃ G : MvPolynomial Index (ZMod p), G.totalDegree ≤ d ∧
    ∀ E y, T E y → Regular E G (coord y)

variable {D : Index → Type} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {X : Inputs D PlaneRows} {d r E : ℕ} {σ : ℝ}
  {V : Fibre X.S (Σ i, D i)} {B : SupportModels.Base V} {G : B.Chart r (Slots D d)}
  {Q : LocalHeights.Chart V r (Layout.empty _ (Slots D d))}
  {O : G.Y.datum.Point → Prop}

structure Gate (X : Inputs D PlaneRows) (E : ℕ) (σ : ℝ)
    {V : Fibre X.S (Σ i, D i)} {Q : LocalHeights.Chart V r (Layout.empty _ (Slots D d))}
    (z : Site Q) : Prop where
  high : (X.S.N z.i:ℝ)^σ < z.p
  small : ∀ i, (z.c i).natAbs ≤ X.S.N z.i ^ 2
  recorded : ∃ f, ∀ i, (z.c i:ZMod (X.S.N z.i)) = record d (X.a z.i) (X.start z.i) f i
  inside : ∀ j, Layout.unflatten D (z.x j) ∈ productGrid (X.g z.i)
  valid : ∀ j, PlaneDeformation.valid (X.S.N z.i) E z.c (z.x j)

theorem Gate.size {z : Site Q} (h : Gate X E σ z) :
    HasSize (X.S.N z.i) 2 z.x z.c ∧ (X.S.N z.i:ℝ)^σ < z.p := by
  refine ⟨⟨?_,h.small⟩,h.high⟩
  intro i j
  have hx := Fintype.mem_piFinset.mp (h.inside i) j.1
  obtain ⟨hl,hu⟩ := (Widths.mem_grid _ _).mp hx j.2
  change 0 ≤ z.x i j at hl
  change z.x i j < ((X.g z.i j.1).side j.2:ℤ) at hu
  have := X.size z.i j.1 j.2
  omega

open SupportModels.Sampling

theorem outside (A : G.Lifts O) (bad : Finset ℕ) :
    ∀ᶠ z in along A (Gate X E σ), X.S.N (idx A z) ∉ bad := by
  have he := (large A (Gate X E σ)).eventually (X.S.eventually (bad.sup id + 1))
  exact he.mono fun _ hz hn => (Nat.not_succ_le_self _) (hz.trans (le_sup (f := id) hn))

variable {F : Sites (Σ i, D i)}

theorem sample (H : Layout.Accepted (curves d) E X F)
    (T : Retained X.S (Σ i, D i) σ) (hT : Within T.T F)
    {B : SupportModels.Base T.V} {G : B.Chart r (Slots D d)} {O : G.Y.datum.Point → Prop}
    (A : G.Lifts O) : (along A (Gate X E σ)).NeBot := by
  choose f hf ha using fun i => (show ∃ f : MvPolynomial Index (ZMod (X.S.N i)), f.totalDegree ≤ d ∧
    ∀ k y, H.R i k y → Regular k f (coord y) from H.member i)
  let C : Coefficients X.S (Slots D d) 1 := ⟨X.S.N,
    fun i => record d (X.a i) (X.start i) (f i),
    Eventually.of_forall fun i => ⟨Nat.lt_trans Nat.one_pos (X.S.large i),by simp⟩⟩
  apply forall_mem_nonempty_iff_neBot.mp
  intro s hs
  obtain ⟨W,hW⟩ := realize A (Gate X E σ) (show ∀ᶠ z in along A (Gate X E σ), z ∈ s from hs)
  obtain ⟨i,⟨⟨p,x,q,hx,hp,hm,hq,hu⟩,ht⟩,ho⟩ :=
    (((T.sample C (Layout.empty _ _) W).and hT).and hW).exists
  obtain ⟨z,_,hz⟩ := ho p x q hx (by
    rintro z rfl rfl rfl rfl
    exact ⟨hp,hu,⟨f _,hq⟩,fun j => H.grid _ _ (ht (hm j)),
      fun j => accepts hq (hf _) _ (ha _ _ _ (H.solves _ _ (ht (hm j))))⟩)
  exact ⟨z,hz⟩

end BeyondBox.PlaneDeformation
