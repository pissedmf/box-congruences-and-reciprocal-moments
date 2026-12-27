module

public import BeyondBox.PlaneDeformation.Freezing
public import BeyondBox.PlaneDeformation.Budget
public import BeyondBox.SupportModels.Amplification

/-!
# A lower bound for the frozen family from the tangent calculation
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.PlaneDeformation

open Contact PlaneGlobal Deformations SupportModels

/-- Choose the precision for the plane test before any support, copy
count, residue characteristic, or Frobenius exponent. -/
structure Settings (d : ℕ) (θ : Index → ℝ) (δ : ℝ) where
  E : ℕ
  L : ℕ
  N : ℕ
  ζ : ℝ
  margin : Margin δ ζ d L N
  small : 0 < δ
  positive : ∀ i, 0 < θ i
  exclude : ∀ (k : Type) [Field k] [IsAlgClosed k] (ℓ : ℕ)
    [Fact ℓ.Prime] [CharP k ℓ], E < ℓ →
    ∀ T : Frozen k Index θ δ, Original T d E L ζ → False

variable {d : ℕ} {θ : Index → ℝ} {δ : ℝ}

theorem settings (H : Exclude d) (hθ : ∀ i, 0 < θ i) (hr : ∀ i, ∃ q : ℚ, θ i = q)
    (ht : θ 0 + θ 1 < 1) (hδ : 0 < δ) : Nonempty (Settings d θ δ) := by
  obtain ⟨ζ,hζ,hζ',hm⟩ := margin hδ
  obtain ⟨E,L,h⟩ := H θ hθ hr ht δ ζ hδ hζ hζ'
  obtain ⟨N,hN⟩ := hm d L
  exact ⟨⟨E,L,N,ζ,hN,hδ,hθ,h⟩⟩

variable {k : Type} [Field k] {D : Index → Type} [∀ i, Fintype (D i)]
  {r ℓ : ℕ} {μ : Index → ℝ} {n : Index → ℕ}
  {A : Dimension.Family k} {P : Profile} {q f s : ℕ}

namespace Settings

variable (H : Settings d θ δ) (J : Jets k D r H.N n θ μ) (Y : Variables A D)
  [IsAlgClosed k] [Fact ℓ.Prime] [CharP k ℓ]

omit [IsAlgClosed k] in
/-- The strict negative margin leaves more free coordinates after
freezing than the total allowed number of low coefficients. -/
theorem thick (hc : Fintype.card J.C ≤ r*s) (hF : ∑ c, (J.m c:ℝ) ≤ r*((q:ℝ)*f))
    (t : ℕ) (h : (A.count:ℝ) + cost r n μ + r * (∑ i, (n i:ℝ)) +
      2*(r:ℝ)*s + 2*r*δ*(q*f) < t) :
    let l := fun c => ⌈H.ζ*J.m c⌉₊
    ((Y.cut (J.conditions l)).count:ℝ) + δ * ∑ c, (J.m c:ℝ) < t :=
  (J.spent Y H.margin hc hF H.small).trans_lt h

theorem bound (B : Jets.Before J Y d H.E) (he : H.E < ℓ)
    (hE : ∀ c, H.E ≤ J.m c)
    (hc : Fintype.card J.C ≤ r*s) (hF : ∑ c, (J.m c:ℝ) ≤ r*((q:ℝ)*f))
    {t : ℕ} (ht : (t:ℕ∞) ≤ A.dimension) :
    (t:ℝ) ≤ A.count + cost r n μ + r * (∑ i, (n i:ℝ)) +
      2*(r:ℝ)*s + 2*r*δ*(q*f) := by
  by_contra! h
  have hx := H.thick J Y hc hF t h
  have h₁ (c) := H.margin.terms (J.live c)
  exact H.exclude k ℓ he _ (Jets.original B (fun i => (H.positive i).le)
    (fun c => (h₁ c).2.2.1) t ht hx hE (fun c => (h₁ c).1)
      (fun c => (h₁ c).2.1) (fun c => Nat.le_ceil _))

variable {U : Chart k P q (q*f)}

theorem hom (T : Tangent U) (Z : Variables U.family D) (B : Jets.Before J Z d H.E)
    (he : H.E < ℓ) (hE : ∀ c, H.E ≤ J.m c)
    (hc : Fintype.card J.C ≤ r*s) (hF : ∑ c, (J.m c:ℝ) ≤ r*((q:ℝ)*f)) :
    -Contact.overhead r 2 s n (Marking.overhead P) ≤
      q*(P.degree + (1 + r*(2:ℝ)*δ)*f) + cost r n μ := by
  have hd := H.bound J Z B he hE hc hF (Marking.dimension T)
  rw [U.charges,Nat.cast_mul] at hd
  have ht := Marking.tangent T
  unfold Contact.overhead Profile.degree
  simp only [Nat.cast_ofNat]
  unfold Marking.overhead at *
  linarith only [hd,ht,abs_nonneg ((P.dim:ℝ)*(1-P.genus))]

end Settings

end BeyondBox.PlaneDeformation
