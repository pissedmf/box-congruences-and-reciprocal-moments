module

public import BeyondBox.Size.Select

/-!
# Uniform growth forces vanishing of high-weight invariants
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter BoxMoments BoxMoments.Scaling
open scoped Classical

namespace BeyondBox.Size

variable {ι : Type} {K : Type} [Field K] {b c t v : ℝ} {r W : ℕ}

variable {U : Stream ι}

variable {V : Window U} {a : ℕ}

structure Table (V : Window U) where
  r : ι → ℕ
  rows : ∀ i, Rows (U.D i) (V.A i) (r i)

namespace Table

variable (T : Table V)

abbrev Pick (W : ℕ) := ∀ i, Choices (T.r i) W

def lift (j : T.Pick W) : U.Ring :=
  ⟨fun i => (↑(candidates (T.rows i).v (j i)) : U.F i),fun _ ht =>
    Eventually.of_forall fun i => (U.D i).lower ((U.D i).nonnegative _) ht.le⟩

abbrev value (j : T.Pick W) := U.take (T.lift j)

def Wins (W a : ℕ) : Prop :=
  ∀ᶠ i in U.l, a*(V.l i + V.u i) < T.r i*W

theorem vanish (hg : U.Growing) (h : T.Wins W a) (I : U.Limit)
    (hI : ∀ j : T.Pick W, V.Short a (I * T.value j ^ W)) : I = 0 := by
  by_contra hn
  obtain ⟨p,rfl⟩ := U.lift I
  have hp : p ∉ U.null := fun he => hn (Ideal.Quotient.eq_zero_iff_mem.mpr he)
  choose j hj using fun i => V.select a p i W (T.rows i)
  obtain ⟨z,hz,he⟩ := hI j
  have hh : U.take (p * T.lift j ^ W) = U.take z := by rw [map_mul,map_pow,hz]
  obtain ⟨δ,hδ,hs⟩ := (U.eq _ _).mp hh
  obtain ⟨i,hi,hl,hp',hz',hv⟩ :=
    (h.and ((V.large hg W).and ((U.unit p hp δ hδ).and (he.and hs)))).exists
  have hd : Module.finrank (V.A i) (V.S a i) < T.r i*W+1 :=
    (capacity _ _ _ _ _).trans_lt (Nat.succ_lt_succ hi)
  obtain ⟨k,hk⟩ := (T.rows i).worst _ hl hp' hd
  rw [map_mul,map_pow] at hv
  exact hj i k δ hk _ hz' hv

end Table

end BeyondBox.Size
