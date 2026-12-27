module

public import BeyondBox.BranchFactors.SimpleRoot
public import BeyondBox.BranchFactors.LocalMass
public import BeyondBox.BranchFactors.Joint

/-!
# Passing between primitive vectors and their affine directions
-/

@[expose] public section

noncomputable section

section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.BranchFactors

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {V τ Γ L : Type*} [Field L]

theorem paired_units {x y a b : ℤ_[p]} (hn : 1 ≤ n) (hx : IsUnit x)
    (hxy : ‖y-x‖ ≤ radius p n) (hab : ‖b-a‖ ≤ radius p n) :
    ∃ (u w : ℤ_[p]ˣ) (s t : ℤ_[p]),
      x = u ∧ a = s*(u:ℤ_[p]) ∧ y = w ∧ b = t*(w:ℤ_[p]) ∧ ‖t-s‖ ≤ radius p n := by
  have hs : ‖y-x‖ < ‖x‖ := by
    rw [PadicInt.isUnit_iff.mp hx]
    exact hxy.trans_lt ((radius_mono hn).trans_lt (radius_lt_one 0))
  have hy : IsUnit y := PadicInt.isUnit_iff.mpr
    ((Padic.norm_eq_of_norm_sub_lt_right (z1 := (y:ℚ_[p])) (z2 := (x:ℚ_[p])) hs).trans
      (PadicInt.isUnit_iff.mp hx))
  obtain ⟨u,rfl⟩ := hx
  obtain ⟨w,rfl⟩ := hy
  let s := a * (↑(u⁻¹):ℤ_[p])
  let t := b * (↑(w⁻¹):ℤ_[p])
  have ha : a = s*(u:ℤ_[p]) := by simp [s,mul_assoc]
  have hb : b = t*(w:ℤ_[p]) := by simp [t,mul_assoc]
  refine ⟨u,w,s,t,rfl,ha,rfl,hb,?_⟩
  have he : (t-s)*(w:ℤ_[p]) = b-a + s*((u:ℤ_[p])-w) := by rw [ha,hb]; ring
  have h₁ : ‖(t-s)*(w:ℤ_[p])‖ = ‖t-s‖ := by rw [norm_mul,PadicInt.norm_units,mul_one]
  rw [← h₁,he]
  apply (PadicInt.nonarchimedean _ _).trans
  refine max_le hab ?_
  rw [norm_mul,norm_sub_rev]
  exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans hxy

theorem paired_vectors {x y : ℤ_[p] × ℤ_[p]} (hn : 1 ≤ n) (hx : IsUnit x.1 ∨ IsUnit x.2)
    (he : reducePair p n y = reducePair p n x) :
    ∃ (v : Bool) (u w : ℤ_[p]ˣ) (s t : ℤ_[p]),
      x = vector v u s ∧ y = vector v w t ∧ ‖t-s‖ ≤ radius p n := by
  have h₁ : ‖y.1-x.1‖ ≤ radius p n := (residue_eq n _ _).mp (congrArg Prod.fst he)
  have h₂ : ‖y.2-x.2‖ ≤ radius p n := (residue_eq n _ _).mp (congrArg Prod.snd he)
  rcases hx with hx|hx
  · obtain ⟨u,w,s,t,hx₁,hx₂,hy₁,hy₂,h⟩ := paired_units hn hx h₁ h₂
    exact ⟨false,u,w,s,t,Prod.ext hx₁ hx₂,Prod.ext hy₁ hy₂,h⟩
  · obtain ⟨u,w,s,t,hx₁,hx₂,hy₁,hy₂,h⟩ := paired_units hn hx h₂ h₁
    exact ⟨true,u,w,s,t,Prod.ext hx₂ hx₁,Prod.ext hy₂ hy₁,h⟩

namespace LocalForm

variable (A : LocalForm p) (label : ℤ_[p] × ℤ_[p] → V)

def AffinePrecision (v : Bool) :=
  ∃ c : ℕ, 1 ≤ c ∧ ∀ (u w : ℤ_[p]ˣ) (s t : ℤ_[p]),
    (A.P v).eval s ≠ 0 → (A.P v).eval t ≠ 0 →
    ‖t-s‖ ≤ radius p (((A.P v).eval s).valuation + c) →
    label (vector v u s) = label (vector v w t)

theorem affine_precision {v : Bool} (D : Patches p τ V L Γ) (he : D.P = A.P v)
    (h : ∀ (u : ℤ_[p]ˣ) t, (A.P v).eval t ≠ 0 →
      ∃ x, D.t x = t ∧ D.label x = label (vector v u t)) :
    A.AffinePrecision label v := by
  obtain ⟨c,hc,hd⟩ := D.precision
  refine ⟨c,hc,?_⟩
  intro u w s t hs ht hst
  obtain ⟨x,hx,hx'⟩ := h u s hs
  obtain ⟨y,hy,hy'⟩ := h w t ht
  rw [← hx',← hy']
  apply hd
  rw [he,hx,hy]
  exact hst

end LocalForm

end BeyondBox.BranchFactors

end

/-!
## Simultaneous local precision on the two charts of the primitive locus
-/

section

open Finset Polynomial
open scoped Classical

namespace BeyondBox.BranchFactors

variable {p : ℕ} [Fact p.Prime] {V ι : Type*} [Fintype ι]

theorem valuation_eq_of_norm {x y : ℤ_[p]} (hx : x ≠ 0) (h : ‖x‖ = ‖y‖) :
    y ≠ 0 ∧ x.valuation = y.valuation := by
  have hy : y ≠ 0 := norm_pos_iff.mp (by rw [← h]; exact norm_pos_iff.mpr hx)
  refine ⟨hy,le_antisymm ?_ ?_⟩
  · apply (y.norm_le_pow_iff_le_valuation hy _).mp
    rw [← h]
    exact (x.norm_eq_zpow_neg_valuation hx).le
  · apply (x.norm_le_pow_iff_le_valuation hx _).mp
    rw [h]
    exact (y.norm_eq_zpow_neg_valuation hy).le

def coordinates (x : ℤ_[p] × ℤ_[p]) : Bool → ℤ_[p] := fun v => if v then x.2 else x.1

theorem coordinates_congr {x y : ℤ_[p] × ℤ_[p]} {n : ℕ}
    (h : reducePair p n y = reducePair p n x) :
    ∀ j, (p:ℤ_[p])^n ∣ coordinates y j - coordinates x j := by
  intro j
  apply Ideal.mem_span_singleton.mp
  apply ((coordinates y j - coordinates x j).norm_le_pow_iff_mem_span_pow n).mp
  apply (residue_eq n _ _).mp
  cases j
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

namespace LocalForm

variable (A : LocalForm p) {label : ℤ_[p] × ℤ_[p] → V}

theorem precision (h : ∀ v, A.AffinePrecision label v) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ x y : ℤ_[p] × ℤ_[p], (IsUnit x.1 ∨ IsUnit x.2) → A.F x ≠ 0 → A.F y ≠ 0 →
      reducePair p ((A.F x).valuation + c) y = reducePair p ((A.F x).valuation + c) x →
      label x = label y := by
  unfold AffinePrecision at h
  choose c hc he using h
  let d := max (c false) (c true)
  have hd : ∀ v, c v ≤ d := by
    rintro (_|_)
    · exact le_max_left _ _
    · exact le_max_right _ _
  have hd' := (hc false).trans (hd false)
  refine ⟨d,hd',?_⟩
  intro x y hunit hx hy hxy
  obtain ⟨v,u,w,s,t,rfl,rfl,ht⟩ := paired_vectors (by omega) hunit hxy
  obtain ⟨hs,hval⟩ := valuation_eq_of_norm hx (A.unit_norm v u s)
  have hn := (valuation_eq_of_norm hy (A.unit_norm v w t)).1
  rw [hval] at ht
  exact he v u w s t hs hn (ht.trans (radius_mono (Nat.add_le_add le_rfl (hd v))))

theorem simultaneously (h : ∀ v, A.AffinePrecision label v)
    (F : ι → MvPolynomial Bool ℤ)
    (hF : ∀ x, A.F x = ∏ i, value F coordinates x i) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ x y : ℤ_[p] × ℤ_[p], (IsUnit x.1 ∨ IsUnit x.2) → A.F x ≠ 0 →
      reducePair p ((A.F x).valuation + c) y = reducePair p ((A.F x).valuation + c) x →
      A.F y ≠ 0 ∧ label x = label y ∧ ∀ i,
        (value F coordinates y i).valuation = (value F coordinates x i).valuation := by
  obtain ⟨c,hc,h⟩ := A.precision h
  refine ⟨c,hc,?_⟩
  intro x y hu hx he
  have hn : ∏ i, value F coordinates x i ≠ 0 := by rw [← hF]; exact hx
  have ht : (∏ i, value F coordinates x i).valuation < (A.F x).valuation + c := by
    rw [← hF]
    omega
  have hd := branch_precision F (x := coordinates x) (y := coordinates y) hn ht (coordinates_congr he)
  have hy : A.F y ≠ 0 := by rw [hF]; exact prod_ne_zero_iff.mpr fun i _ => (hd i).1
  exact ⟨hy,h x y hu hx hy he,fun i => (hd i).2⟩

end LocalForm

end BeyondBox.BranchFactors

end
