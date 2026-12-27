module

public import BeyondBox.FibreFamily.Survival
public import BeyondBox.FibreFamily.Limit

/-!
# Eventual survival of each fixed integer polynomial test
-/

@[expose] public section

noncomputable section

open Finset Filter Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Size
open scoped Classical

namespace BeyondBox.FibreFamily

variable {ι : Type} {U : Stream ι} {d N : ℕ} {γ : Fin 2 → ℝ}

namespace Sequence

variable (H : Sequence U d N γ) (Q : ∀ i, Control (H.site i))

def passes (P : Test) : Prop :=
  ∀ᶠ i in U.l, ∃ T : Raw (H.scaling i) γ d (H.b i),
    T.contact = H.site i ∧ Nonempty T.OverBase ∧ T.passes P

def frozen : Prop :=
  ∃ ζ : ℝ, 0 < ζ ∧ ∀ᶠ i in U.l, ζ * H.m i ≤ (H.site i).l

def test (Q : ∀ i, Control (H.site i)) (P : Test) : U.Ring :=
  MvPolynomial.eval₂Hom (Int.castRingHom U.Ring)
    (Sum.elim H.source.coordinate (H.scalar Q)) P

theorem read_test (P : Test) (i : ι) :
    U.read i (H.test Q P) = MvPolynomial.eval₂Hom (Int.castRingHom (U.F i))
      ((H.site i).after (H.z i)) P := by
  rw [test,MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) _ rfl
  funext a
  cases a <;> rfl

theorem take_test (P : Test) :
    U.take (H.test Q P) = MvPolynomial.eval₂Hom (Int.castRingHom U.Limit)
      (Sum.elim (fun j => U.take (H.source.coordinate j)) (H.equation Q).coeff) P := by
  rw [test,MvPolynomial.map_eval₂Hom]
  apply MvPolynomial.eval₂Hom_congr (Subsingleton.elim _ _) _ rfl
  funext a
  cases a with
  | inl j => rfl
  | inr e => exact (H.coeff Q e).symm

theorem survives (h : H.frozen) (P : Test) (hp : H.passes P)
    {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) :
    ∀ᶠ i in U.l, ∀ W : Scale (U.F i),
      Depth (U.D i) W (H.A i) (H.z i) (ρ / H.m i) →
      ∃ u : ℝ, |u| ≤ ε ∧ W.Exact (U.read i (H.test Q P)) u := by
  obtain ⟨ζ,hζ,hl⟩ := h
  let c := ((allowance P d:ℝ)+1)*(1+ρ)
  have hc : 0 < c := by unfold c; positivity
  have hm : 0 < min ε (ζ*ρ) := lt_min hε (by positivity)
  filter_upwards [H.negligible (min ε (ζ*ρ)/(2*c)) (by positivity),hl,hp]
    with i hb hi htest
  intro W hw
  obtain ⟨T,he,⟨ho⟩,ha⟩ := htest
  have hpos : (0:ℝ) < H.m i := Nat.cast_pos.mpr (H.scaling i).positive
  have hsmall : ((allowance P d:ℝ)+1)*H.b i*(1/H.m i+ρ/H.m i) < min ε (ζ*ρ) := by
    have h' := (le_div_iff₀ (by positivity : 0 < 2*c)).mp hb
    rw [show ((allowance P d:ℝ)+1)*H.b i*(1/H.m i+ρ/H.m i) =
        H.b i * (1/(H.m i:ℝ))*c by unfold c; ring]
    linarith
  have hbig : ζ*ρ ≤ T.l * (ρ/H.m i) := by
    rw [← he] at hi
    have h₁ := mul_le_mul_of_nonneg_right hi
      (show 0 ≤ ρ/(H.m i:ℝ) by positivity)
    rwa [mul_assoc,mul_div_cancel₀ _ hpos.ne'] at h₁
  rw [H.read_test Q P,← he]
  obtain ⟨u,hu,hv⟩ := T.survives ho P ha hw ((lt_min_iff.mp hsmall).2.trans_le hbig)
  exact ⟨u,hu.trans (lt_min_iff.mp hsmall).1.le,hv⟩

end Sequence

end BeyondBox.FibreFamily
