module

public import BeyondBox.PlaneDeformation.Series
public import BeyondBox.PlaneGlobal.Exclude

/-!
# From pole numerators to an ordinary frozen table
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.PlaneDeformation

open MvPolynomial PowerSeries PlaneGlobal FibreFamily.Laurent
open BoxMoments.Dimension (Family)

variable {k : Type} [Field k] {D : Index → Type} [∀ i, Fintype (D i)]
  {r N d E L : ℕ} {θ μ : Index → ℝ} {n : Index → ℕ} {δ ζ : ℝ}
  {A : Family k}

namespace Jets

variable {J : Jets k D r N n θ μ} {Y : Variables A D}

/-- The common equation evaluated in the complete local rings before
imposing the initial coefficient equations. -/
structure Before (J : Jets k D r N n θ μ) (Y : Variables A D) (d E : ℕ) where
  data : ∀ c, LocalData k d E (J.b c)
  meets : ∀ z ∈ A.locus, ∀ c,
    order (MvPolynomial.eval
      (divided (J.b c) ((data c).base + fun i => J.raw c i (Y.point z i)))
      (equation (RingHom.id k) (J.b c) (data c).polynomial)) (J.m c)

theorem divide {p : PowerSeries k} {b : ℕ} (hp : PowerSeries.X ^ b ∣ p) :
    ∃ y : PowerSeries k, (t k ^ b)⁻¹ * includeSeries k p = includeSeries k y ∧
      ∀ a, PowerSeries.coeff a y = PowerSeries.coeff (b+a) p := by
  obtain ⟨y,rfl⟩ := hp
  refine ⟨y,?_,fun a => ?_⟩
  · rw [_root_.map_mul,map_pow]
    exact inv_mul_cancel_left₀ (pow_ne_zero _ t_ne_zero) _
  rw [mul_comm,add_comm,PowerSeries.coeff_mul_X_pow]

variable (J Y) (l : J.C → ℕ)

def family (hθ : ∀ i, 0 ≤ θ i) (hl : ∀ c, l c ≤ J.m c) (a : ℕ)
    (ha : (a:ℕ∞) ≤ A.dimension)
    (h : ((Y.cut (J.conditions l)).count : ℝ) + δ * ∑ c, (J.m c : ℝ) < a) :
    Frozen k Index θ δ where
  C := J.C
  m := J.m
  b := J.b
  l := l
  pos c := lt_of_le_of_lt (Nat.zero_le _) (J.live c)
  start := hl
  d i := Kernel.dim (J.conditions l i)
  A := Y.cut (J.conditions l)
  n := a
  localDimension := ha
  lower := h
  digits := Y.reduced (J.conditions l)
  origin := Y.origin_reduced (J.conditions l)
  finiteZero := Y.finiteZero (J.conditions l)
  table := J.table l
  rank := J.rank l hθ

variable {J Y l}

def original (B : Before J Y d E) (hθ : ∀ i, 0 ≤ θ i) (hl : ∀ c, l c ≤ J.m c) (a : ℕ)
    (ha : (a:ℕ∞) ≤ A.dimension)
    (h : ((Y.cut (J.conditions l)).count : ℝ) + δ * ∑ c, (J.m c : ℝ) < a)
    (hE : ∀ c, E ≤ J.m c) (hL : ∀ c, L * J.b c < J.m c)
    (hd : ∀ c, d * J.b c < l c) (hz : ∀ c, ζ * J.m c ≤ l c) :
    Original (J.family Y l hθ hl a ha h) d E L ζ where
  length := hE
  ratio := hL
  frozen := hd
  positive := hz
  data := B.data
  contact := by
    intro z hZ c
    let u := J.conditions l
    change Fin A.vars → k at z
    change z ∈ (Y.cut u).locus at hZ
    change J.C at c
    have hc := B.meets z (SupportModels.Marking.imposed hZ).1 c
    have he (i) := J.early l (Y.satisfies u hZ i) c
    have hm (i) : PowerSeries.X ^ J.b c ∣ J.raw c i (Y.point z i) :=
      PowerSeries.X_pow_dvd_iff.mpr fun j hj => he i j (by omega)
    choose y hy hv using fun i => divide (hm i)
    refine ⟨y,?_,?_⟩
    · have hx : divided (J.b c)
          ((B.data c).base + fun i => J.raw c i (Y.point z i)) =
          divided (J.b c) (B.data c).base + (includeSeries k ∘ y) := by
        funext i
        rw [divided,Pi.add_apply,Pi.add_apply,Function.comp_apply,_root_.map_add,mul_add,hy]
        rfl
      rw [hx] at hc
      exact hc
    intro i j _
    change PowerSeries.coeff j (y i) =
      if l c ≤ j then J.table l c i j (MvPolynomial.eval z ∘ Y.reduced u i) else 0
    rw [hv]
    split
    · change _ = PowerSeries.coeff (J.b c+j)
        (J.raw c i (Kernel.pack (u i) (MvPolynomial.eval z ∘ Y.reduced u i)))
      rw [Y.lift u hZ i]
    exact he _ _ (by omega)

end Jets

end BeyondBox.PlaneDeformation
