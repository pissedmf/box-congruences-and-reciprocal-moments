module

public import BeyondBox.FibreFamily.Fibre
public import BeyondBox.Size.Source

/-!
# A single geometric sequence supplies the contact and variation hypotheses
-/

@[expose] public section

noncomputable section

open Finset Filter Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {ι K : Type} [Field K] {D : Scale K} {A : Subfield K}
  {z r : K} {m d b N ℓ : ℕ} {γ : Fin 2 → ℝ} {R : Root D A r m}

theorem residue_char (D : Scale K) [CharP K ℓ] (hp : ℓ.Prime) :
    CharP D.Res ℓ := by
  have : CharP D.ring ℓ := D.ring.subtype.charP D.ring.subtype_injective ℓ
  exact CharP.of_ringHom_of_ne_zero D.red ℓ hp.ne_zero

theorem Contact.point_bound (C : Contact R γ d b) (G : GaussField D A z)
    (j : Fin 2) : D.high ((C.cleared z).point j) (-(b * (1 / (m:ℝ)))) := by
  have hb : D.high ((C.base j : K[X]).eval z) (-(b * (1 / (m:ℝ)))) := by
    apply eval_high G.high
    intro i
    exact D.lower (C.lower _ _) (by have : (0:ℝ) ≤ i * (1 / (m:ℝ)) := by positivity
                                    linarith)
  change D.high (((C.base j : K[X]).eval z / z^b) + (C.motion j).move.eval z) _
  apply D.add
  · rw [div_eq_mul_inv]
    exact D.lower (D.mul hb (G.exact_z.pow b).reciprocal) (by simp)
  exact D.lower (eval_high G.high (C.motion j).integral_move.high)
    (neg_nonpos.mpr (by positivity))

/-- All bounds are taken along the original ultrafilter. The degree,
weight pair and loss denominator are uniform across the sequence. -/
structure Sequence (U : Stream ι) (d N : ℕ) (γ : Fin 2 → ℝ) where
  A : ∀ i, Subfield (U.F i)
  z : U.Terms
  gauss : ∀ i, GaussField (U.D i) (A i) (z i)
  root : U.Terms
  m : ι → ℕ
  b : ι → ℕ
  prime : ι → ℕ
  [charField : ∀ i, CharP (U.F i) (prime i)]
  isPrime : ∀ i, (prime i).Prime
  scaling : ∀ i, Root (U.D i) (A i) (root i) (m i)
  site : ∀ i, Contact (scaling i) γ d (b i)
  branch : ∀ i, Branch ((site i).motion 0) d N
  positive : 0 < d
  denominator : 0 < N
  length : ∀ i, 2*N ≤ m i
  large : ∀ i, d^(12*N) ≤ prime i
  growing : ∀ n : ℕ, ∀ᶠ i in U.l, n < prime i
  poles : ∀ i, b i ≤ m i
  negligible : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U.l, b i * (1 / (m i:ℝ)) ≤ ε
  strict : γ 0 + γ 1 < 1

namespace Sequence

variable {U : Stream ι} (H : Sequence U d N γ)

def window : Window U where
  A := H.A
  z := H.z
  nz i := (H.gauss i).exact_z.nz
  l := H.b
  u i := 2*H.m i

include H in
theorem grows : U.Growing := by
  intro n hn
  filter_upwards [H.growing n] with i hi
  have := H.charField i
  have : CharP (U.D i).Res (H.prime i) := residue_char _ (H.isPrime i)
  exact fun hz => hi.not_ge (Nat.le_of_dvd hn ((CharP.cast_eq_zero_iff _ _ _).mp hz))

theorem independent (i : ι) :
    Indep (U.D i) (H.A i) (((H.site i).cleared (H.z i)).point 0) (H.z i)
      (insert (H.root i) ∅) (H.m i/N+1) := by
  have := H.charField i
  have : CharP (U.D i).Res (H.prime i) := residue_char _ (H.isPrime i)
  let L := ground (U.D i) (H.A i)
  have : CharP L (H.prime i) := L.subtype.charP L.subtype_injective _
  have : ExpChar L (H.prime i) := (expChar_prime_iff _ (H.isPrime i)).mpr ‹_›
  exact Branch.point (H.site i) (H.branch i) (H.gauss i) H.positive (H.isPrime i)
    H.denominator (H.length i) (H.large i)

theorem contacts :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in U.l, (U.D i).high (H.z i) 0 ∧
      ((H.site i).cleared (H.z i)).contact δ := by
  let δ := (1 - (γ 0 + γ 1))/2
  have hd : 0 < δ := by have := H.strict; dsimp [δ]; linarith
  refine ⟨δ,hd,?_⟩
  filter_upwards [H.negligible δ hd] with i hi
  refine ⟨(H.gauss i).high,(H.site i).valid (H.poles i) ?_⟩
  have hm : (H.m i : ℝ) ≠ 0 := by exact_mod_cast (H.scaling i).positive.ne'
  rw [Nat.cast_sub (H.poles i),sub_mul,mul_one_div,div_self hm]
  dsimp only [δ] at *
  linarith

def source : Source H.window where
  S i := insert (H.root i) ∅
  root := H.root
  ground i := (H.scaling i).ground
  Q i := (H.site i).cleared (H.z i)
  r i := H.m i / N
  independent := H.independent
  moderate j := by
    intro t ht
    filter_upwards [H.negligible (-t) (by linarith)] with i hi
    exact (U.D i).lower ((H.site i).point_bound (H.gauss i) j) (by linarith)
  fits := Eventually.of_forall fun i => (H.site i).fits
  contact := H.contacts

theorem width : ∀ᶠ i in U.l,
    0 < H.source.r i ∧ H.window.l i + H.window.u i ≤ H.source.r i * (6*N) :=
  Eventually.of_forall fun i => FibreFamily.window H.denominator (H.length i) (H.poles i)

open Eliminant in
theorem curve {E : Type} [Field E] [CharZero E] [IsAlgClosed E]
    (φ : U.Limit →+* E) (hr : Family.Projection E) :
    ∃ (P : MvPolynomial (Fin 2) U.Limit) (p : Fin 2 → E[X]),
      P ≠ 0 ∧ relations H.source.direction (2*(4*(6*N)+3)) P ∧
      (∀ e, H.window.Ratio (P.coeff e)) ∧ 0 < (p 0).natDegree ∧
      (p 0).eval 0 = φ (U.take (H.source.coordinate 0)) ∧
      (p 1).eval 0 = φ (U.take (H.source.coordinate 1)) ∧
      MvPolynomial.aeval p (P.map φ) = 0 :=
  H.source.curve φ H.grows H.width hr

end Sequence

end BeyondBox.FibreFamily
