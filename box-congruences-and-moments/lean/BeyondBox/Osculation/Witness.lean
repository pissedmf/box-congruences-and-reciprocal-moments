module

public import BeyondBox.Osculation.Reduction

/-!
# The final implication of the archived local argument

The disc data enter through their lower bounds and the normalized
coefficient at zero. The complementary upper bounds are conclusions.
-/

@[expose] public section

noncomputable section

open Finset Polynomial BoxMoments BoxMoments.Scaling BeyondBox.Generic
open scoped Classical

namespace BeyondBox.Osculation

variable {F : Type} [Field F] {D : Scale F} {K : ℕ}
  {γ : Fin 2 → ℝ} {u : Fin 2 → F[X]} {t : F} {β : ℝ}

open Filter Topology Discs

def Control (D : Scale F) (a : F) (γ : ℝ) : Prop :=
  ∃ (S : Type) (l : Filter S) (M : S → Marks) (C v : ℝ), l.NeBot ∧
    (∀ᶠ n in l, ∑ j, (M n).w j ≤ C) ∧
    Lower l M γ ∧ Tendsto (fun n => (M n).value) l (𝓝 v) ∧ D.Exact a v

theorem bounds (hγ : ∀ i, 0 ≤ γ i) (h : ∀ i n, D.high ((u i).coeff n) 0)
    (hc : ∀ i n, (u i).coeff n ≠ 0 → Control D ((u i).coeff n) (γ i)) :
    Bounded D u γ := by
  intro i n hn
  obtain ⟨S,l,M,C,v,_,hC,hl,hv,he⟩ := hc _ _ hn
  exact ⟨v,he.bound (h i n),balance hC (hγ i) hl hv,he⟩

theorem excluded [IsAlgClosed F] [IsAlgClosed D.Res] {R : Type} [CommRing R]
    [IsNoetherianRing R] (P : Plane R) (x : Fin 2 → R) (q : R →+* D.ring)
    (hd : ∀ i, (u i).natDegree ≤ K) (hn : ¬∀ i, (u i).natDegree = 0)
    (h₀ : ∀ i, (u i).eval 0 = q (x i))
    (hγ : ∀ i, 0 ≤ γ i) (hg : γ 0+γ 1 < 1)
    (hi : ∀ i n, D.high ((u i).coeff n) 0)
    (hc : ∀ i n, (u i).coeff n ≠ 0 → Control D ((u i).coeff n) (γ i))
    (h : ∀ n, D.high ((MvPolynomial.aeval u (P.map (D.ring.subtype.comp q))).coeff n) 1)
    (ht : ∀ d : Fin 2 → ℕ, (∀ i, d i ≤ K) → ∃ b ∈ tests P x d, D.red (q b) ≠ 0) : False := by
  rw [← MvPolynomial.map_map] at h
  obtain ⟨d,hk,he⟩ := recover (P.map q) (q ∘ x) hd hn h₀ (bounds hγ hi hc) hγ hg h
  rw [MvPolynomial.map_map] at he
  exact (criterion P x d (D.red.comp q)).mpr (ht d hk) he

end BeyondBox.Osculation
