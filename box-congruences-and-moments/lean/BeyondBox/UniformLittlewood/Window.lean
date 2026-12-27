module

public import BeyondBox.UniformLittlewood.Tiles

/-!
# C10. From per-scale bounds to a uniform fraction of surviving children
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.UniformLittlewood

/-- Each scale of this window is covered by a small family of separated systems. -/
def Scarce (P : ℕ → Set ℝ) (n L : ℕ) : Prop :=
  ∀ t < L, ∃ (V : Finset ℕ) (C : ℕ → Set ℝ) (δ : ℝ), 0 ≤ δ ∧ δ ≤ 1 ∧
    4096 * (V.card:ℝ) * L ≤ 2^L ∧ 4096 * (V.card:ℝ) * L * δ ≤ 1 ∧
    (∀ v ∈ V, ∀ c ∈ C v, ∀ d ∈ C v, c ≠ d → 1/2 ≤ |c-d|) ∧
    (∀ x ∈ P (n+t), ∃ v ∈ V, ∃ c ∈ C v, |2^(n+t)*x-c| ≤ δ)

def window (P : ℕ → Set ℝ) (n L : ℕ) : Set ℝ :=
  {x | ∃ t ∈ range L, x ∈ P (n+t)}

def rejected (n L : ℕ) (z : ℝ) (T : Set ℝ) : Finset ℕ :=
  (range (2^L)).filter fun i => ∃ x ∈ tile (n+L) (child L z i), x ∈ T

variable {n L R : ℕ} {z : ℝ} {T : Set ℝ} {P : ℕ → Set ℝ}

theorem marks_union {α : Type*} {U : Finset α} {A : α → Set ℝ} {b : α → ℝ}
    (h : ∀ x ∈ T, ∃ i ∈ U, x ∈ A i)
    (hb : ∀ i ∈ U, ((marks n L R z (A i)).card:ℝ) ≤ b i) :
    ((marks n L R z T).card:ℝ) ≤ ∑ i ∈ U, b i := by
  have hs : marks n L R z T ⊆ U.biUnion (fun i => marks n L R z (A i)) := by
    intro w hw
    obtain ⟨h₀,x,hx,hx'⟩ := mem_filter.mp hw
    obtain ⟨i,hi,ha⟩ := h x hx'
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨h₀,x,hx,ha⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  exact sum_le_sum hb

theorem marks_window (hs : Scarce P n L) (hL : 0 < L) (hR : L ≤ R) :
    16 * (marks n L R z (window P n L)).card ≤ 2^L * 2^R := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  let B := (2:ℝ)^L
  let D := (2:ℝ)^R
  have hBD : B ≤ D := pow_le_pow_right₀ (by norm_num) hR
  have hB : 0 < B := by unfold B; positivity
  have hD := hB.trans_le hBD
  have h (t : ℕ) (ht : t ∈ range L) :
      ((marks n L R z (P (n+t))).card:ℝ) ≤ B*D/(16*L) := by
    obtain ⟨V,C,δ,hδ,hδ',hb,hc,hsep,hcover⟩ := hs t (mem_range.mp ht)
    let A := fun v => {x : ℝ | ∃ c ∈ C v, |2^(n+t)*x-c| ≤ δ}
    let b := 80 * ((2:ℝ)^t + δ*(B*D))
    have hm : ∀ v ∈ V, ((marks n L R z (A v)).card:ℝ) ≤ b :=
      fun v hv => one_scale (mem_range.mp ht) hδ hδ' (hsep v hv) (fun _ hx => hx)
    refine (marks_union hcover hm).trans ?_
    rw [sum_const,nsmul_eq_mul, le_div_iff₀ (by positivity : 0 < 16*(L:ℝ))]
    have ht' : (2:ℝ)^t ≤ D := (pow_le_pow_right₀ (by norm_num)
      (mem_range.mp ht).le).trans hBD
    have h₁ := mul_le_mul hb ht' (by positivity) hB.le
    have h₂ := mul_le_mul_of_nonneg_right hc (mul_pos hB hD).le
    unfold b
    change 4096 * (V.card:ℝ) * L * (2:ℝ)^t ≤ B*D at h₁
    linarith [mul_pos hB hD]
  have hw := marks_union (T := window P n L) (A := fun t => P (n+t)) (fun _ hx => hx) h
  rw [sum_const, card_range, nsmul_eq_mul, show (L:ℝ) * (B*D/(16*L)) = B*D/16
    by field_simp] at hw
  have hf : (16:ℝ) * (marks n L R z (window P n L)).card ≤ 2^L * 2^R := by
    change _ ≤ B*D
    linarith
  exact_mod_cast hf

def heavy (n L R : ℕ) (z : ℝ) (T : Set ℝ) : Finset ℕ :=
  (range (2^L)).filter fun i => 2^R < 4 * (rejected (n+L) R (child L z i) T).card

theorem heavy_bound (hm : 16 * (marks n L R z T).card ≤ 2^L * 2^R) :
    4 * (heavy n L R z T).card ≤ 2^L := by
  let F := fun i => (rejected (n+L) R (child L z i) T).card
  have he : (marks n L R z T).card = ∑ i ∈ range (2^L), F i := by
    have hreal : ((marks n L R z T).card:ℝ) = ∑ i ∈ range (2^L), (F i:ℝ) := by
      simp only [marks,F,rejected,← sum_boole,sum_product]
    exact_mod_cast hreal
  have h₀ : (heavy n L R z T).card * 2^R ≤ 4 * ∑ i ∈ range (2^L), F i := by
    rw [← smul_eq_mul, ← sum_const, mul_sum]
    refine (sum_le_sum (s := heavy n L R z T) (f := fun _ => 2^R)
      (g := fun i => 4 * F i) (fun _ hi => (mem_filter.mp hi).2.le)).trans ?_
    exact sum_le_sum_of_subset (filter_subset _ _)
  rw [he] at hm
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^R)
  rw [mul_assoc]
  omega

def survivors (P : ℕ → Set ℝ) (n L R : ℕ) (z : ℝ) (T : Set ℝ) : Finset ℕ :=
  range (2^L) \ (rejected n L z T ∪ heavy n L R z (window P n L))

theorem survivors_many (ht : 4 * (rejected n L z T).card ≤ 2^L)
    (hs : Scarce P n L) (hL : 0 < L) (hR : L ≤ R) :
    2^L ≤ 2 * (survivors P n L R z T).card := by
  have hh := heavy_bound (z := z) (marks_window hs hL hR)
  have hu := card_union_le (rejected n L z T) (heavy n L R z (window P n L))
  unfold survivors
  have hsub : rejected n L z T ∪ heavy n L R z (window P n L) ⊆ range (2^L) :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have he := card_sdiff_add_card_eq_card hsub
  rw [card_range] at he
  omega

end BeyondBox.UniformLittlewood
