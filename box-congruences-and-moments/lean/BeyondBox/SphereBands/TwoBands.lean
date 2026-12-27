module

public import BeyondBox.SphereBands.Linear
public import BeyondBox.SphereBands.Heights
public import BeyondBox.SphereBands.BandSet
public import BeyondBox.SphereBands.Section

/-!
# Two transverse unit bands in dimension four
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereBands


def twoBands (R : ℝ) (v : Normals 2 4) (a : Fin 2 → ℝ) :=
  band R 1 (a 0) (v 0) ∩ band R 1 (a 1) (v 1)

theorem twoBands_mem {R : ℝ} {v : Normals 2 4} {a : Fin 2 → ℝ} {x : Fin 4 → ℤ}
    (hR : 0 ≤ R) (hx : x ∈ twoBands R v a) :
    OnSphere R x ∧ ∀ j, |Measured (coordinate 4) R (v j) x - a j| ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := mem_inter.mp hx
  rw [mem_band hR] at h₀ h₁
  refine ⟨h₀.1, ?_⟩
  intro j
  have he : j = 0 ∨ j = 1 := by omega
  rcases he with rfl | rfl
  · exact h₀.2
  exact h₁.2

theorem piece_card {R δ : ℝ} {n : ℕ} (hR : 1 ≤ R) (hδ : 0 < δ)
    (hn : (n : ℝ) ≤ 2*1*R^δ + 1) :
    (Fintype.card (Fin 2 → Fin n) : ℝ) ≤ 9 * R^(2*δ) := by
  have hp : 1 ≤ R^δ := Real.one_le_rpow hR hδ.le
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, two_mul δ,
    Real.rpow_add (show 0 < R by linarith) δ δ]
  calc
    _ ≤ (3*R^δ)^2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
    _ = _ := by ring

/-- At most 9 R^(2δ) surface sections are needed. Every piece is still
required to meet the two narrow-band constraints. -/
theorem two_band_cover (v : EmptyBoundaryV) {ν δ : ℝ} (hν : 0 < ν)
    (hg : ResolutionFamily (coordinate 4) (chartDomain 2 4 ν)) (hd : 0 < δ) (hδ : δ < 1) :
    ∃ (D : ℕ) (r : ℝ), 1 ≤ r ∧
      ∀ R : ℝ, r ≤ R → ∀ w ∈ transverse 2 4 ν, ∀ a : Fin 2 → ℝ,
        ∃ (n : ℕ) (P : (Fin 2 → Fin n) → Finset (Fin 4 → ℤ)),
          (Fintype.card (Fin 2 → Fin n) : ℝ) ≤ 9 * R^(2*δ) ∧
          twoBands R w a = univ.biUnion P ∧
          ∀ b, SupportedSurface (R : ℂ) D (P b) ∧
            ∃ c, Narrow (coordinate 4) R δ w c (P b) := by
  have h := linear_support (by decide : 1 ≤ 2) hν
    (height_comparison rfl (by decide) v hg)
  obtain ⟨D, r, hr, hf⟩ := h.cover hd hδ
  refine ⟨D, r, hr, ?_⟩
  intro R hR w hw a
  have hp := hr.trans hR
  obtain ⟨n, P, hn, hs, he⟩ := hf R hR 1 zero_le_one w hw a (twoBands R w a)
    (fun _ hx => twoBands_mem (zero_le_one.trans hp) hx)
  have hr' : (R : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans_le hp).ne'
  refine ⟨n, P, piece_card hp hd hn, Subset.antisymm hs ?_,
    fun b => ⟨(he b).2.1.surface hr' (fun _ hx =>
      (twoBands_mem (zero_le_one.trans hp) ((he b).1 hx)).1), (he b).2.2⟩⟩
  intro x hx
  obtain ⟨b, _, hb⟩ := mem_biUnion.mp hx
  exact (he b).1 hb

end BeyondBox.SphereBands
