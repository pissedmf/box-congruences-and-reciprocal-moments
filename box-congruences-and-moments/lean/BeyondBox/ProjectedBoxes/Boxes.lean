module

public import BeyondBox.ProjectedBoxes.Base
public import BoxMoments.Counting.Products
public import Mathlib.Data.Finset.Sigma

/-!
# A single weighted-volume inequality for all the remaining divisors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProjectedBoxes

open BoxMoments Polynomial

/-- The same monic product input suffices for a singleton divisor or a block. -/
abbrev Boxes (δ A : ℝ) : Prop := ProductBound ![2,1,1] δ A

variable {q : ℕ} {I J D U V : Band} {a : ZMod q} {S : Finset ℕ} {A δ : ℝ}

def Supported (a : ZMod q) (I J : Band) (S : Finset ℕ) (D U V : Band) : Prop :=
  ∀ d ∈ S, ∀ z ∈ row a I J d, d ∈ D.pts ∧ z.1 ∈ U.pts ∧ z.2 ∈ V.pts

private def site (z : Σ _ : ℕ, ℕ × ℕ) : Fin 3 → ℤ :=
  ![(z.1 : ℤ), z.2.1, z.2.2]

private theorem site_inj : Function.Injective site := by
  rintro ⟨x,u,v⟩ ⟨y,r,s⟩ h
  have hx : x = y := by exact_mod_cast (show (x : ℤ) = y from congrFun h 0)
  have hu : u = r := by exact_mod_cast (show (u : ℤ) = r from congrFun h 1)
  have hv : v = s := by exact_mod_cast (show (v : ℤ) = s from congrFun h 2)
  rw [hx,hu,hv]

private theorem site_mem {B : Band} {z : ℕ} (hz : z ∈ B.pts) :
    (z : ℤ) ∈ interval B.lo B.len := by
  rw [mem_interval]
  exact_mod_cast (Band.mem.mp hz : B.lo < z ∧ z ≤ B.lo + B.len)

private theorem box_bound (hb : Boxes δ A) (hA : 0 ≤ A)
    (hq : 1 < q) (ha : IsUnit a) (hs : Supported a I J S D U V) :
    ∑ d ∈ S, mass a I J d ≤
      A * ((D.len : ℝ) * U.len * V.len)^δ *
        max 1 ((D.len : ℝ)^2 * U.len * V.len / q) := by
  have : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr hq.ne'
  let E := S.sigma (row a I J)
  have he : ∑ d ∈ S, mass a I J d = ((E.image site).card : ℝ) := by
    rw [card_image_of_injective _ site_inj]
    simp [E, mass, card_sigma]
  rw [he]
  rcases E.eq_empty_or_nonempty with he' | ⟨z,hz⟩
  · rw [he', image_empty, card_empty, Nat.cast_zero]
    positivity
  let P : Fin 3 → Polynomial (ZMod q) := ![X^2,X,X]
  let shifts : Fin 3 → ℤ := ![D.lo,U.lo,V.lo]
  let widths := ![D.len,U.len,V.len]
  obtain ⟨hd,hu,hv⟩ := hs z.1 (mem_sigma.mp hz).1 z.2 (mem_sigma.mp hz).2
  have hpos {B : Band} {x : ℕ} (h : x ∈ B.pts) : 0 < B.len := by
    rw [Band.mem, Band.top] at h
    omega
  have h := hb q hq P a
    (by intro i; fin_cases i; exact monic_X_pow 2; exact monic_X; exact monic_X)
    (by intro i; fin_cases i; exact natDegree_X_pow 2; exact natDegree_X; exact natDegree_X) ha shifts widths
    (by intro i; fin_cases i; exact hpos hd; exact hpos hu; exact hpos hv)
    (E.image site)
  have hsub : E.image site ⊆ sites shifts widths := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    obtain ⟨hw₁,hw₂,hw₃⟩ := hs w.1 (mem_sigma.mp hw).1 w.2 (mem_sigma.mp hw).2
    apply mem_sites.mpr
    intro i
    fin_cases i
    · exact site_mem hw₁
    · exact site_mem hw₂
    · exact site_mem hw₃
  have heq : ∀ x ∈ E.image site, (∏ i, (P i).eval (x i : ZMod q)) = a := by
    intro x hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
    simpa [Fin.prod_univ_three,P,site,mul_assoc] using (mem_row.mp (mem_sigma.mp hw).2).2
  simpa [volume, vol, sides, budget, widths, Fin.prod_univ_three, mul_assoc] using h hsub heq

theorem block_count (hb : Boxes δ A) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hq : 1 < q) (ha : IsUnit a) (hs : Supported a I J S D U V)
    (hD : D.len ≤ q) (hU : U.len ≤ q) (hV : V.len ≤ q) :
    ∑ d ∈ S, mass a I J d ≤
      A * (q : ℝ)^(3*δ) * max 1 ((D.len : ℝ)^2 * U.len * V.len / q) := by
  apply (box_bound hb hA hq ha hs).trans
  have hv : (D.len : ℝ) * U.len * V.len ≤ (q : ℝ)^3 := by
    rw [pow_succ, pow_two]
    exact_mod_cast Nat.mul_le_mul (Nat.mul_le_mul hD hU) hV
  rw [show (3:ℝ) = (3:ℕ) by norm_num, Real.rpow_natCast_mul (Nat.cast_nonneg q)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hv hδ) hA)
    (le_max_of_le_left zero_le_one)

end BeyondBox.ProjectedBoxes
