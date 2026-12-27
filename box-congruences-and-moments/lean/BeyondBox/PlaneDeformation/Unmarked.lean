module

public import BeyondBox.PlaneDeformation.ProjectionSeries

/-!
# Contact on the unconstrained Hom chart
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.PlaneDeformation

open MapSpaces Deformations FibreFamily.Laurent

namespace Digits

variable {D : Index → Type} [∀ i, Fintype (D i)] {Z : Type} [Fintype Z]
  {r q d E N : ℕ} {S : Source} {U : Original S Z (Σ i, D i) r}
  {θ μ : Index → ℝ} {n : Index → ℕ} {H B : S.α →₀ ℕ}
  {slot : Slots D d → Z} {P : Selection U q} {M : Universal P}

variable (T : M.Pull H)

def Vanishes (slot : Slots D d → Z) :=
  ∀ y j p, T.E y p ≤ MapSpaces.zeros U.C
    (MvPolynomial.eval (affine (M.z y ∘ slot) (M.x y j)) (poly (M.z y ∘ slot))) p

namespace Lens

variable (L : Lens U slot H B q N E n θ μ)

theorem order_at (hq : 0 < q) (h : Vanishes T slot)
    (y : M.A.Point) (hy : T.cut.Meets y) (c : Charges.Label r N H B) :
    order (MvPolynomial.eval
      (divided (Charges.b q c) ((L.data c).base + fun i => L.raw c i (delta U q (M.x y) i)))
      (equation (RingHom.id S.k) (Charges.b q c) (L.data c).polynomial)) (Charges.m q c) := by
  have he : M.z y ∘ slot = fixed U q slot := funext fun a => T.shared y hy _
  have ht := T.vanishes hq y hy _ (h y c.1) c.2.val
  rw [he] at ht
  have hv := L.parameter c _ _ ht
  rw [MvPolynomial.eval₂_comp,← MvPolynomial.eval_map,L.poly_eq,
    L.reads hq (M.x y) (T.bounded y hy)] at hv
  exact hv

theorem before (hq : 0 < q) (h : Vanishes T slot) :
    ∃ Y : Variables T.cut.chart.family (Axis U q), Nonempty (Jets.Before (L.jets hq) Y d E) := by
  obtain ⟨Y,hY⟩ := recover T
  refine ⟨Y,⟨⟨L.data,?_⟩⟩⟩
  intro z hz c
  have he := L.order_at T hq h ⟨z,hz.1⟩ (T.cut.meets hz) c
  have hx : Y.point z = delta U q (M.x ⟨z,hz.1⟩) := funext (hY z hz)
  rw [hx]
  exact he

end Lens

variable {δ : ℝ}

theorem cost (R : Settings d θ δ) (L : Lens U slot H B q R.N R.E n θ μ)
    (h : Vanishes T slot) (he : R.E < S.p) (hq : 0 < q) (hq' : R.E ≤ q) :
    -Contact.overhead r 2 H.support.card n (SupportModels.Marking.overhead U.profile) ≤
      q*(U.profile.degree + (1 + r*(2:ℝ)*δ)*Poles.Curve.degree H) + Contact.cost r n μ := by
  let : Fact S.p.Prime := ⟨S.prime⟩
  let : CharP S.F S.p := (expChar_prime_iff S.F S.prime).mp S.characteristic
  let : CharP S.k S.p := (algebraMap S.k S.F).charP (algebraMap S.k S.F).injective S.p
  obtain ⟨Y,⟨W⟩⟩ := L.before T hq h
  exact R.hom (L.jets hq) T.tangent Y W he (fun c => hq'.trans (Charges.length c))
    Charges.size Charges.mass

end Digits

end BeyondBox.PlaneDeformation
