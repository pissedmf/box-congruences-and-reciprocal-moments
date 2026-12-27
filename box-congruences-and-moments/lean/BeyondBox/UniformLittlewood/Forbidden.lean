module

public import BeyondBox.UniformLittlewood.Factor
public import BeyondBox.UniformLittlewood.Parameters
public import BeyondBox.UniformLittlewood.Window
public import BeyondBox.PowerProbability.Separation

/-!
# C10. Active binary scales and the separated covering systems
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.UniformLittlewood

variable {p j k n t : ℕ} {S : Finset ℕ} {x : ℝ}

/-- Centres multiplied by the binary scale. -/
def centers (p v j k : ℕ) : Set ℝ :=
  {c | ∃ (m i : ℕ) (a : ℤ), 0 < v ∧ 0 < m ∧ v * p^i * m ≤ stageHeight j ∧
    stageHeight j * m < 2*2^k ∧ c = 2^k * ((a:ℝ) / ↑(v*p^i*m))}

theorem centers_separated (hp : 0 < p) (v j k : ℕ) :
    ∀ c ∈ centers p v j k, ∀ d ∈ centers p v j k, c ≠ d → 1/2 ≤ |c-d| := by
  rintro _ ⟨m,i,a,hv,hm,hmQ,hmH,rfl⟩ _ ⟨u,l,b,_,hu,huQ,huH,rfl⟩ hne
  have hQ : 0 < (stageHeight j : ℝ) := by unfold stageHeight; positivity
  have hM {w : ℕ} (h : stageHeight j * w < 2*2^k) :
      (w:ℝ) < 2*2^k/(stageHeight j:ℝ) := by
    rw [lt_div_iff₀ hQ, mul_comm]
    exact_mod_cast h
  have h := PowerProbability.separation (a := a) (b := b) (i := i) (j := l)
    hp hv hm hu (Nat.cast_le.mpr hmQ) (Nat.cast_le.mpr huQ) (hM hmH) (hM huH)
    (fun he => hne (by rw [he]))
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < 2^k)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^k))
  field_simp
  exact le_rfl

/-- One binary slice of the excluded intervals, before separating prime exponents. -/
def forbidden (S : Finset ℕ) (p k : ℕ) : Set ℝ :=
  {x | ∃ (j u m i : ℕ) (a : ℤ), band j k ∧ 0 < u ∧ u ≤ stageHeight j ∧ 0 < m ∧
    u = smoothPart ((↑S : Set ℕ) \ {p}) u * p^i * m ∧
    2^k ≤ stageHeight j * m ∧ stageHeight j * m < 2*2^k ∧
    |x - (a:ℝ)/u| < tolerance (S.card-1) j / ((stageHeight j:ℝ) * m)}

theorem forbidden_cover (_hp : p ∈ S) (hb : band j k) {V : Finset ℕ}
    (hV : ∀ u : ℕ, 0 < u → u ≤ stageHeight j → smoothPart (S.erase p) u ∈ V)
    (hx : x ∈ forbidden S p k) :
    ∃ v ∈ V, ∃ c ∈ centers p v j k, |2^k*x-c| ≤ tolerance (S.card-1) j := by
  obtain ⟨l,u,m,i,a,hl,hu,huQ,hm,he,hlo,hhi,hx'⟩ := hx
  have hje := band_unique hb hl
  subst l
  have hE : (↑(S.erase p) : Set ℕ) = (↑S : Set ℕ) \ {p} := by ext; simp [and_comm]
  rw [← hE] at he
  refine ⟨_,hV _ hu huQ, 2^k*((a:ℝ)/u),⟨m,i,a,smoothPart_pos hu,hm,?_,hhi,?_⟩,?_⟩
  · rwa [← he]
  · rw [← he]
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^k)]
  have hlo' : (2:ℝ)^k ≤ (stageHeight j:ℝ)*m := by exact_mod_cast hlo
  have hh := (lt_div_iff₀ ((by positivity : (0:ℝ) < 2^k).trans_le hlo')).mp hx'
  exact (mul_le_mul_of_nonneg_right hlo' (abs_nonneg _)).trans
    ((mul_comm _ _).trans_le hh.le)

theorem forbidden_scarce (hp : p ∈ S) (h₀ : 0 < p) (hn : 8*((S.card-1)+4) ≤ n) :
    Scarce (forbidden S p) n (width (S.card-1) n) := by
  intro t ht
  by_cases h : ∃ j, band j (n+t)
  · obtain ⟨j,hj⟩ := h
    obtain ⟨V,hV,hmem⟩ := patterns (S.erase p) (3^j)
    rw [card_erase_of_mem hp] at hV
    change V.card ≤ classes (S.card-1) j at hV
    refine ⟨V,fun v => centers p v j (n+t),tolerance (S.card-1) j,
      (tolerance_pos _ _).le,tolerance_small _ _,?_,?_,
      fun v _ => centers_separated h₀ v j (n+t),
      fun _ hx => forbidden_cover hp hj hmem hx⟩
    · have hbound := width_cost hn ht hj
      exact_mod_cast (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4096 hV)).trans hbound
    · refine le_trans ?_ (tolerance_cost (d := S.card-1) hj)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hV)
          (by norm_num)) (by positivity)) (tolerance_pos _ _).le
  · refine ⟨∅,fun _ => ∅,0,le_rfl,zero_le_one,by simp,by simp,by simp,?_⟩
    rintro x ⟨j,u,m,i,a,hj,_⟩
    exact False.elim (h ⟨j,hj⟩)

end BeyondBox.UniformLittlewood
