module

public import BeyondBox.DoublePell.Gap

/-!
# Rank bounds uniform in compact intervals of aspect ratios
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DoublePell

variable {a b C : ℝ}

/-- A close pair with bounded coordinates gives a gap of the same size through rank O(X). -/
theorem δ_upper (ha : 0 < a) (hC : 0 < C) :
    ∃ K : ℕ, 0 < K ∧ ∀ {α X : ℝ} {N m n r s : ℕ}, a ≤ α → α ≤ b → Irrational α →
      0 ≤ X → (K : ℝ) * X ≤ N → 0 < m → 0 < n → 0 < r → 0 < s →
      (m : ℝ) ≤ C * Real.sqrt X → (n : ℝ) ≤ C * Real.sqrt X →
      (r : ℝ) ≤ C * Real.sqrt X → (s : ℝ) ≤ C * Real.sqrt X →
      (m,n) ≠ (r,s) → δ α N ≤ |level α m n - level α r s| := by
  obtain ⟨L,hL,hbox⟩ := exists_enlargement ha b
  have hl : 0 < L := by linarith
  obtain ⟨K,hK⟩ := exists_nat_gt ((L*C)^2)
  refine ⟨K,by exact_mod_cast (lt_of_le_of_lt (sq_nonneg _) hK),?_⟩
  intro α X N m n r s hα hb hi hX hN hm hn hr hs hm' hn' hr' hs' hne
  have hpos := ha.trans_le hα
  let M := ⌊L * (C * Real.sqrt X)⌋₊
  have hc : (box α M).card ≤ N := by
    rw [card_box hi]
    have hM : (M : ℝ) ≤ L * (C * Real.sqrt X) := Nat.floor_le (by positivity)
    have h : (M : ℝ) ^ 2 ≤ N := calc
      _ ≤ (L * (C * Real.sqrt X))^2 := pow_le_pow_left₀ (by positivity) hM _
      _ = (L*C)^2 * X := by rw [← mul_assoc,mul_pow,Real.sq_sqrt hX]
      _ ≤ K * X := mul_le_mul_of_nonneg_right hK.le hX
      _ ≤ N := hN
    exact_mod_cast h
  have hmem : ∀ {u v : ℕ}, 0 < u → 0 < v → (u : ℝ) ≤ C * Real.sqrt X →
      (v : ℝ) ≤ C * Real.sqrt X → level α u v ∈ first α N := by
    intro u v hu hv hu' hv'
    apply (first_spec hpos hi N).mem_of_cover ⟨u,v,hu,hv,rfl⟩ hc
    rintro _ ⟨i,j,hi',hj',rfl⟩ he
    obtain ⟨h₁,h₂⟩ := hbox hα (by positivity) (he.trans (level_le hpos hb hu' hv'))
    exact mem_box.mpr ⟨i,j,hi',hj',Nat.le_floor h₁,Nat.le_floor h₂,rfl⟩
  exact δ_le (hmem hm hn hm' hn') (hmem hr hs hr' hs') (fun he => hne (level_inj hi he))

/-- Conversely, a minimizing pair lies in a square of side O(√N). -/
theorem δ_attained (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {α : ℝ} {N : ℕ}, a ≤ α → α ≤ b → Irrational α → 2 ≤ N →
      ∃ m n r s : ℕ, 0 < m ∧ 0 < n ∧ 0 < r ∧ 0 < s ∧
        (m : ℝ) ≤ C * Real.sqrt N ∧ (n : ℝ) ≤ C * Real.sqrt N ∧
        (r : ℝ) ≤ C * Real.sqrt N ∧ (s : ℝ) ≤ C * Real.sqrt N ∧
        (m,n) ≠ (r,s) ∧ δ α N = |level α m n - level α r s| := by
  obtain ⟨L,hL,hbox⟩ := exists_enlargement ha b
  have hl : 0 < L := by linarith
  refine ⟨L * 2, by positivity, ?_⟩
  intro α N hα hb hi hN
  have hpos := ha.trans_le hα
  have hfirst := first_spec hpos hi N
  let M := ⌈Real.sqrt N⌉₊
  have hM : N ≤ M ^ 2 := by
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) (Nat.le_ceil (Real.sqrt N)) 2
    rw [Real.sq_sqrt (Nat.cast_nonneg N)] at h
    exact_mod_cast h
  have hM' : L * M ≤ L * 2 * Real.sqrt N := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hl.le
    have ht : (M : ℝ) < Real.sqrt N + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have hn : 1 ≤ Real.sqrt N := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      norm_num
      exact_mod_cast (show 1 ≤ N by omega)
    linarith
  have hsmall : ∀ {m n : ℕ}, level α m n ∈ first α N →
      (m : ℝ) ≤ L * 2 * Real.sqrt N ∧ (n : ℝ) ≤ L * 2 * Real.sqrt N := by
    intro m n hx
    obtain ⟨h₁,h₂⟩ := hbox hα (Nat.cast_nonneg M) (hfirst.height hpos hi hb hM hx)
    exact ⟨h₁.trans hM',h₂.trans hM'⟩
  obtain ⟨x,y,hx,hy,hne,he⟩ := δ_pair hpos hi hN
  obtain ⟨m,n,hm,hn,rfl⟩ := hfirst.level hx
  obtain ⟨r,s,hr,hs,rfl⟩ := hfirst.level hy
  exact ⟨m,n,r,s,hm,hn,hr,hs,(hsmall hx).1,(hsmall hx).2,(hsmall hy).1,(hsmall hy).2,
    fun h => hne (congrArg (fun p : ℕ × ℕ => level α p.1 p.2) h),he⟩

end BeyondBox.DoublePell
