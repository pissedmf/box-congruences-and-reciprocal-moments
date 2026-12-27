module

public import BeyondBox.ApproxPath.Strips

/-!
# Finite quantitative transfer via the four parity classes
-/

@[expose] public section

noncomputable section

open Finset Real Filter BeyondBox.Pairs BeyondBox.Pairs.Limit
open scoped Classical

namespace BeyondBox.ApproxPath

variable {P : ℕ → Prop} {A E : ℝ} {N m p q : ℕ}

/-- Only finitely many normalized coordinates are required, independently of the scale. -/
def gridSites (m : ℕ) : Finset ℝ :=
  (sites m (1/(m:ℝ))).biUnion fun x => {x/1,x/2}

def GridRectangles (m : ℕ) (P : ℕ → Prop) (X A E : ℝ) : Prop :=
  ∀ j ∈ ({1,2,4} : Finset ℕ), ∀ a ∈ gridSites m, ∀ b ∈ gridSites m,
  0 < a → 0 < b → a ≤ 2 → b ≤ 2 →
    |((rect (fun w => P (j*w)) X a b).card : ℝ) - A * (a*b)| ≤ E

theorem GridRectangles.sector_bound (h : GridRectangles m P N A E)
    (hN : 0 < N) (hm : 0 < m) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hp : p ∈ ({1,2} : Finset ℕ)) (hq : q ∈ ({1,2} : Finset ℕ)) :
    |((sector P N p q).card : ℝ) - A/(p*q:ℝ)| ≤ A/m + 4*m*E := by
  have hx : (0:ℝ) < N := by exact_mod_cast hN
  have hj : p*q ∈ ({1,2,4} : Finset ℕ) := by
    simp only [mem_insert,mem_singleton] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> decide
  have hpos (k : ℕ) (hk : k ∈ ({1,2} : Finset ℕ)) : 0 < k := by
    simp only [mem_insert,mem_singleton] at hk
    omega
  have hp' := hpos _ hp
  have hq' := hpos _ hq
  have hd : (1:ℝ) ≤ p := by exact_mod_cast hp'
  have he : (1:ℝ) ≤ q := by exact_mod_cast hq'
  have hs (k : ℕ) (hk : k ∈ ({1,2} : Finset ℕ)) (a : ℝ)
      (ha : a ∈ sites m (1/(m:ℝ))) : a/k ∈ gridSites m := by
    refine mem_biUnion.mpr ⟨a,ha,?_⟩
    simp only [mem_insert,mem_singleton] at hk
    rcases hk with rfl | rfl <;> simp
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hm1 : (m:ℝ)*(1/m) = 1 := by field_simp
  have hb := cut_bound (P:=lift P p q) hx hE hd he
    (by positivity : 0 < 1/(m:ℝ)) hm1.le
    (A:=A) (fun a ha b hb => h _ hj _ (hs _ hp a ha) _ (hs _ hq b hb))
  have hcut : (fun x y => cut 1 (p*x) (q*y)) = mark (Limit.scale triangle p q) := by
    funext x y
    unfold cut mark Limit.scale triangle
    grind
  rw [hm1,tally,hcut,Limit.grid,div_mul_cancel₀ _ hx.ne',shape] at hb
  rw [detach P hp' hq' hx,abs_le]
  have hu : A/((p:ℝ)*q)*(1/(m:ℝ)) ≤ A/m := by
    rw [← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (div_le_self hA (one_le_mul_of_one_le_of_one_le hd he)) hm'.le
  constructor <;> linarith only [hu,hb.1,hb.2]

theorem GridRectangles.pair_bound (h : GridRectangles m P N A E)
    (hN : 0 < N) (hm : 0 < m) (hA : 0 ≤ A) (hE : 0 ≤ E) :
    |((pairs P N).card : ℝ) - A/2| ≤ 5*(A/m+4*m*E) := by
  have h₁ : 1 ∈ ({1,2} : Finset ℕ) := by decide
  have h₂ : 2 ∈ ({1,2} : Finset ℕ) := by decide
  have hb {p q : ℕ} := h.sector_bound (p:=p) (q:=q) hN hm hA hE
  have h₁₁ := abs_le.mp (hb h₁ h₁)
  have h₁₂ := abs_le.mp (hb h₁ h₂)
  have h₂₁ := abs_le.mp (hb h₂ h₁)
  have h₂₂ := abs_le.mp (hb h₂ h₂)
  norm_num at h₁₁ h₁₂ h₂₁ h₂₂
  rw [bijection P hN,parity,abs_le]
  constructor <;> linarith only [h₁₁,h₁₂,h₂₁,h₂₂]

theorem pair_bound (h : ∀ j ∈ ({1,2,4} : Finset ℕ),
    Rectangles (fun w => P (j*w)) N A E)
    (hN : 0 < N) (hm : 0 < m) (hA : 0 ≤ A) (hE : 0 ≤ E) :
    |((pairs P N).card : ℝ) - A/2| ≤ 5*(A/m+4*m*E) :=
  GridRectangles.pair_bound (fun j hj a _ b _ => h j hj a b) hN hm hA hE

end BeyondBox.ApproxPath
