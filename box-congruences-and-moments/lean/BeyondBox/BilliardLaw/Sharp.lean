module

public import BeyondBox.BilliardLaw.Prefixes
public import BeyondBox.BilliardLaw.Geometric

/-!
# Long-range determinant estimates
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

theorem PrefixData.large_neighbors {D : Finset ℕ} {m l i j : ℕ} {T K R ξ : ℝ}
    (P : PrefixData D m T K R) (hT : 1 ≤ T) (hK : 1 ≤ K)
    (hξ : ξ ≤ 1 / (4 * (2 * K + 10))) (hij : i < j)
    (hm : binScale T m ≤ ξ * log (X j)) (hl : l ≤ m)
    (hr : l ≠ 0 → (1 + ((m - l : ℕ) : ℝ)) * ((j : ℝ) / (j - i : ℕ)) ≤ 2 * X (m - l))
    {p : ℕ × ℕ} (hp : Reduced i p) (hD : ∀ n ∈ D, Balanced j n)
    {t u : ℝ} (hu : 0 < u) (hut : u ≤ t) (ht : t ≤ 1)
    (hs : √(X (j-i)) ≤ X (j-i) * t) :
    ((neighbors p D i j t u).card : ℝ) ≤
      5488 * T ^ 2 * (X (j-i) * t) * X (j-i) * (R * prefixBound m l) ^ 2 := by
  let B := X (j-i)
  let H := B * t
  let y := binScale T l
  let W := (∑ a ∈ P.A l, 1 / (a : ℝ)) / y
  have hy : 1 ≤ y := one_le_mul_of_one_le_of_one_le hT (X_one_le l)
  have hy' : 0 < y := zero_lt_one.trans_le hy
  have hW : 0 ≤ W := by unfold W; positivity
  have hm' : W ≤ R * prefixBound m l := P.mass l hl
  have hb : 1 ≤ B := X_one_le _
  have hh : 1 ≤ H := (one_le_sqrt.mpr hb).trans hs
  have hb' : 0 < B := by linarith
  have hh' : 0 < H := by linarith
  have hT' : 1 ≤ T ^ 2 := one_le_pow₀ hT
  suffices ((neighbors p D i j t u).card : ℝ) ≤ 5488 * T ^ 2 * H * B * W ^ 2 from
    this.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hW hm' _) (by positivity))
  by_cases hl₀ : l = 0
  · have hmass : 1 ≤ T * W := by
      subst l
      have hg : (1 : ℝ) ≤ ∑ a ∈ P.A 0, 1 / (a : ℝ) := by
        simpa only [Nat.cast_one, div_one] using
          single_le_sum (f := fun a : ℕ => 1 / (a : ℝ)) (fun _ _ => by positivity) P.one
      have hT₀ : 0 < T := by linarith
      unfold W y binScale
      rw [pow_zero, mul_one, mul_div_cancel₀ _ hT₀.ne']
      exact hg
    refine (neighbor_card hp hD hij hu hut ht).trans ?_
    change 784 * H * B ≤ _
    calc
      _ ≤ 5488 * H * B * (T * W) ^ 2 :=
        (show 784 * H * B ≤ 5488 * H * B by gcongr; norm_num).trans
          (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hmass))
      _ = _ := by ring
  obtain ⟨C⟩ := hp.complete
  obtain ⟨hh₀,hh₁⟩ := side_bounds (show 1 ≤ 8 * H by linarith)
  obtain ⟨hb₀,hb₁⟩ := side_bounds (show 1 ≤ 8 * B by linarith)
  have hh₂ : (0 : ℤ) < side H := by exact_mod_cast hh'.trans_le hh₀
  have hHB := side_mono (show H ≤ B from mul_le_of_le_one_right hb'.le ht)
  have hsize := prefix_size P hT hK hξ (Nat.sub_pos_of_lt hij) (by omega : 0 < j) hm hl (hr hl₀)
  have hsize' (a : ℕ) (ha : a ∈ P.A l) (b : ℕ) (hb : b ∈ P.A l) :
      (a : ℝ) * b * exp y ^ 10 ≤ side H := (hsize a ha b hb).trans (hs.trans hh₀)
  have hloc := location_cover (i := i) (j := j) C t u H B (P.cover l hl)
  have hcnt := (C.chart H B).sieve_sum hh₂ hHB hy (P.pos l hl) hsize'
    (neighbor_location hp C hD hij hu hut ht)
    (fun x hx => (hloc x hx).1) (fun x hx => (hloc x hx).2)
  rw [locations_card] at hcnt
  refine hcnt.trans ?_
  have hb'' : (0 : ℝ) ≤ side B := hb'.le.trans hb₀
  change 7 * (side H : ℝ) * side B * W ^ 2 ≤ _
  calc
    _ ≤ 7 * (28 * H) * (28 * B) * W ^ 2 := by gcongr
    _ = 5488 * 1 * H * B * W ^ 2 := by ring
    _ ≤ _ := by gcongr

theorem Table.large_neighbors {j : ℕ} {T K R ξ δ L C : ℝ} (D : Table j T K R ξ δ)
    (hT : 1 ≤ T) (hK : 1 ≤ K) (hR : 0 < R)
    (hξ : ξ ≤ 1 / (4 * (2 * K + 10))) (hL : 0 < L)
    (hloss : ∀ m : ℕ, ∀ r : ℝ, 1 ≤ r →
      ∃ l ≤ m, prefixBound m l ≤ L * binDensity m * r ^ (7 / 20 : ℝ) ∧
        (l ≠ 0 → (1 + ((m - l : ℕ) : ℝ)) * r ≤ 2 * X (m - l)))
    (hd : binDensity D.m ≤ C * density j)
    {i : ℕ} (hij : i < j) {p : ℕ × ℕ} (hp : Reduced i p)
    {t u : ℝ} (hu : 0 < u) (hut : u ≤ t) (ht : t ≤ 1)
    (hs : √(X (j-i)) ≤ X (j-i) * t) :
    ((neighbors p D.B i j t u).card : ℝ) ≤
      (5488 * T ^ 2 * (R * L * C) ^ 2) * (X (j-i) * t) * X (j-i) *
        density j ^ 2 * ((j : ℝ) / (j - i : ℕ)) ^ (7 / 10 : ℝ) := by
  let r := (j : ℝ) / (j - i : ℕ)
  have hk : 0 < j - i := Nat.sub_pos_of_lt hij
  have hr : 1 ≤ r := (one_le_div (by positivity)).mpr (by exact_mod_cast Nat.sub_le j i)
  obtain ⟨l,hl,h₁,h₂⟩ := hloss D.m r hr
  have hcnt := D.prefixes.large_neighbors hT hK hξ hij D.scale hl h₂ hp D.balanced hu hut ht hs
  have hp' : 0 ≤ prefixBound D.m l := by unfold prefixBound; positivity
  have hb : 0 < X (j-i) := X_pos _
  have ht' := hu.trans_le hut
  have h₃ := h₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hL.le)
    (by positivity))
  refine hcnt.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hR.le hp')
    (mul_le_mul_of_nonneg_left h₃ hR.le) 2) (by positivity)).trans ?_)
  rw [mul_pow R, mul_pow (L * (C * density j)), ← rpow_mul_natCast (by positivity : 0 ≤ r)]
  change _ ≤ _ * r ^ (7/10 : ℝ)
  norm_num
  exact le_of_eq (by ring)

end BeyondBox.BilliardLaw
