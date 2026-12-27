module

public import BeyondBox.PlaneDeformation.Charges
public import BeyondBox.PlaneDeformation.Digits
public import BeyondBox.PlaneDeformation.Record

/-!
# The fixed linear projections in the complete local rings
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.PlaneDeformation

open MapSpaces Deformations PlaneGlobal FibreFamily.Laurent

variable {D : Index → Type} [∀ i, Fintype (D i)] {Z : Type}
  {r q d E N : ℕ} {S : Source} {U : MapSpaces.Original S Z (Σ i, D i) r}
  {θ μ : Index → ℝ} {n : Index → ℕ} {H B : S.α →₀ ℕ}

namespace Digits

def sectionValue (U : MapSpaces.Original S Z (Σ i, D i) r) (q : ℕ) (i : Index)
    (v : Axis U q i → S.k) (j : Fin r) (a : D i) :=
  ∑ l, algebraMap S.k S.F (v ⟨j,a,l⟩) * (U.lifted q j).b ⟨i,a⟩ l

omit [∀ i, Fintype (D i)] in
theorem difference (hq : 0 < q) (x : Fin r → (Σ i, D i) → S.F)
    (hx : ∀ j a, U.C.bounded (q • U.H j a) (x j a)) (i j a) :
    sectionValue U q i (delta U q x i) j a = x j ⟨i,a⟩ - U.x j ⟨i,a⟩ ^ q := by
  have he := (U.lifted q j).value_eq (hx j) ⟨i,a⟩
  have hp := U.powered hq j ⟨i,a⟩
  simp only [sectionValue,delta,extract,Pi.sub_apply,map_sub,sub_mul,sum_sub_distrib]
  exact congrArg₂ (· - ·) he hp

def fixed (U : MapSpaces.Original S Z (Σ i, D i) r) (q : ℕ) (slot : Slots D d → Z)
    (a : Slots D d) := U.z (slot a)^q

/-- Complete the curve at each retained point and write the ordinary
projective coordinates using the common local denominator. Only a
single linear projection on a fixed space of sections is read locally. -/
structure Lens (U : MapSpaces.Original S Z (Σ i, D i) r) (slot : Slots D d → Z)
    (H B : S.α →₀ ℕ) (q N E : ℕ) (n : Index → ℕ) (θ μ : Index → ℝ) where
  data : ∀ c : Charges.Label r N H B, LocalData S.k d E (Charges.b q c)
  τ : ∀ _ : Charges.Label r N H B, S.F →+* LaurentSeries S.k
  parameter : ∀ c x k, (U.C.place (MapSpaces.marks H c.2.val)).atLeast k x →
    order (τ c x) k
  poly_eq : ∀ c, (poly (fixed U q slot)).map (τ c) =
    equation (RingHom.id S.k) (Charges.b q c) (data c).polynomial
  center : ∀ c, τ c ∘ affine (fixed U q slot) (fun a => U.x c.1 a ^ q) =
    divided (Charges.b q c) (data c).base
  raw : ∀ _ : Charges.Label r N H B, ∀ i, (Axis U q i → S.k) →ₗ[S.k] PowerSeries S.k
  series : ∀ c i v, τ c (linear (fixed U q slot) i (sectionValue U q i v c.1)) =
    (t S.k ^ Charges.b q c)⁻¹ * includeSeries S.k (raw c i v)
  mark : ∀ i, (Axis U q i → S.k) →ₗ[S.k] (Marks r (n i) (μ i) → S.k)
  line : ∀ i x, x ≠ 0 → mark i x = 0 →
    Nonempty (Line (Charges.m (r := r) (N := N) (D := H) (B := B) q)
      (Charges.b q) N (θ i) (μ i) (fun c => raw c i x))

namespace Lens

variable {slot : Slots D d → Z} (L : Lens U slot H B q N E n θ μ)

def jets (hq : 0 < q) : Jets S.k (Axis U q) r N n θ μ where
  C := Charges.Label r N H B
  m := Charges.m q
  b := Charges.b q
  live := Charges.live hq
  raw := L.raw
  mark := L.mark
  line := L.line

theorem reads (hq : 0 < q) (x : Fin r → (Σ i, D i) → S.F)
    (hx : ∀ j a, U.C.bounded (q • U.H j a) (x j a)) (c : Charges.Label r N H B) :
    τ L c ∘ affine (fixed U q slot) (x c.1) =
      divided (Charges.b q c) ((L.data c).base + fun i => L.raw c i (delta U q x i)) := by
  funext i
  have he : affine (fixed U q slot) (x c.1) i =
      affine (fixed U q slot) (fun a => U.x c.1 a^q) i +
      linear (fixed U q slot) i (sectionValue U q i (delta U q x i) c.1) := by
    simp only [affine,linear,difference hq x hx,sub_mul,sum_sub_distrib]
    abel
  have h₁ := congrFun (L.center c) i
  rw [Function.comp_apply] at h₁
  rw [Function.comp_apply,he,map_add,h₁,L.series]
  simp only [divided,Pi.add_apply,map_add,mul_add]

end Lens

end Digits

end BeyondBox.PlaneDeformation
