module

public import BeyondBox.MomentGeometry.Digits
public import BeyondBox.MomentGeometry.Support
public import BeyondBox.MomentGeometry.Escaping

/-!
# Choosing one test and one stable support with sufficient sites
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments BoxMoments.Asymptotic BoxMoments.Support
open scoped Classical

namespace BeyondBox.MomentGeometry.Arithmetic

variable {ι : Type} [Fintype ι] [DecidableEq ι] {t r K : ℕ}
  {d : Fin t → ℕ} {C₀ C β v σ : ℝ}

structure Series (ι : Type) [Fintype ι] [DecidableEq ι] (d : Fin t → ℕ)
    (C₀ : ℝ) (r : ℕ) (C v : ℝ) (K : ℕ) where
  A : ℕ → SiteBox ι d C₀ r C v K
  grows : ∀ i, i ≤ (A i).S.p

theorem series (X : Excess ι d C₀) (H : Choice ι d X.α X.β)
    (hp : Packing ι d C₀ r C) :
    ∃ A : Series ι d C₀ r C H.v H.K,
      ∀ i, ((A.A i).S.p:ℝ)^X.β ≤ (A.A i).sites.card := by
  have h (i : ℕ) : ∃ j, i ≤ (X.S j).p ∧
      ((X.S j).p:ℝ)^X.β ≤ (X.S j).E.card ∧
      ((X.S j).N:ℝ) ≤ ((X.S j).p:ℝ)^(H.v:ℝ) ∧ (X.S j).accepted H.K :=
    ((X.grows.eventually (eventually_ge_atTop i)).and
      (X.many.and ((X.bound H).and (X.regular H.K)))).exists
  choose u hu hm hv hr using h
  let A (i : ℕ) : SiteBox ι d C₀ r C H.v H.K :=
    ⟨X.S (u i),Classical.choice (hp _),hv i,hr i⟩
  exact ⟨⟨A,hu⟩,fun i => (hm i).trans (Nat.cast_le.mpr (A i).cardinality)⟩

namespace Series

variable (A : Series ι d C₀ r C v K) (J : Fin t ↪ window ι d)

def scale : Scale :=
  ⟨fun i => (A.A i).S.p,fun i => (A.A i).S.prime.out.two_le,A.grows⟩

def all : Sites (Block ι r) := fun i => (A.A i).sites

theorem bounded : Bounded A.scale A.all := by
  refine ⟨1,Eventually.of_forall fun i x hx j => ?_⟩
  have hm := Fintype.mem_piFinset.mp ((A.A i).properties hx).1 j.1
  obtain ⟨h₀,h₁⟩ := (Widths.mem_grid _ _).mp hm j.2
  change 0 ≤ x j at h₀
  change x j < ((A.A i).P.s j.1).side j.2 at h₁
  change (x j).natAbs ≤ (A.A i).S.p ^ 1
  rw [pow_one]
  have := (A.A i).side j.1 j.2
  omega

def accepted (b : Witness.Base (window ι d)) : Sites (Block ι r) :=
  fun i => (A.A i).sites.filter ((A.A i).unit J b)

structure Selected (σ : ℝ) where
  b : Witness.Base (window ι d)
  witness : b ∈ Witness.tests (window ι d) K
  support : StableFibre A.scale (Block ι r) σ (A.accepted J b)

theorem choose_support (hs : 0 ≤ σ) (hβ : σ < β)
    (h : ∀ i, ((A.A i).S.p:ℝ)^β ≤ (A.A i).sites.card) :
    Nonempty (A.Selected J σ) := by
  obtain ⟨α,ha,hb⟩ := exists_between hβ
  have hm : Many A.scale α A.all := many hb (Eventually.of_forall h)
  obtain ⟨b,hw,hm'⟩ := common hm (fun b i => (A.A i).unit J b)
    (Witness.tests (window ι d) K)
    (Eventually.of_forall fun i _ hx => (A.A i).witness J hx)
  have hsub : Within (A.accepted J b) A.all :=
    Eventually.of_forall fun _ => filter_subset _ _
  obtain ⟨T⟩ := fibre hm' hs ha (A.bounded.subset hsub)
  exact ⟨b,hw,T⟩

theorem Selected.valid (T : A.Selected J σ) :
    ∀ᶠ i in U, ∀ x ∈ T.support.T i,
      (A.A i).unit J T.b x ∧
      ∀ j, 0 < Systems.evaluate (window ι d) ((A.A i).matrix J) j ((A.A i).projection x) ∧
        ((A.A i).S.p : ℤ) ∣
          Systems.evaluate (window ι d) ((A.A i).matrix J) j ((A.A i).projection x) := by
  filter_upwards [T.support.stable.subset] with i hi x hx
  obtain ⟨hx',hu⟩ := mem_filter.mp (hi hx)
  exact ⟨hu,(A.A i).divisibility J hx'⟩

end Series
end BeyondBox.MomentGeometry.Arithmetic
