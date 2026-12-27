module

public import BeyondBox.BilliardLaw.Sieve
public import BeyondBox.BilliardLaw.Neighbors
public import BeyondBox.BilliardLaw.Geometric

/-!
# Sieve level for two arithmetic prefixes
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

/-- Summation over the two possible prefixes is independent. -/
theorem Chart.sieve_sum (F : Chart) {H B : ℤ} (hH : 0 < H) (hB : H ≤ B)
    {A : Finset ℕ} {y : ℝ} (hy : 1 ≤ y) (ha : ∀ a ∈ A, 0 < a)
    (hs : ∀ a ∈ A, ∀ b ∈ A, (a : ℝ) * b * (exp y) ^ 10 ≤ H)
    {S : Finset (ℤ × ℤ)} (hc : S ⊆ box H B)
    (hr : ∀ x ∈ S, ∃ a ∈ A, eligible (exp y) a (F.R x))
    (ht : ∀ x ∈ S, ∃ b ∈ A, eligible (exp y) b (F.S x)) :
    (S.card : ℝ) ≤ 7 * H * (B : ℝ) * ((∑ a ∈ A, 1 / (a : ℝ)) / y) ^ 2 := by
  have hz : 2 ≤ exp y := by linarith [add_one_le_exp y]
  have hsub : S ⊆ A.biUnion (fun a => A.biUnion fun b => F.sifted H B a b (exp y)) := by
    intro x hx
    obtain ⟨a,ha,ha'⟩ := hr x hx
    obtain ⟨b,hb,hb'⟩ := ht x hx
    exact mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr
      ⟨b,hb,mem_filter.mpr ⟨hc hx,ha',hb'⟩⟩⟩
  have hcard := (card_le_card hsub).trans (card_biUnion_le.trans
    (sum_le_sum fun _ _ => card_biUnion_le))
  refine (Nat.cast_le.mpr hcard).trans ?_
  rw [div_pow, sq (∑ a ∈ A, 1 / (a : ℝ)), sum_mul_sum]
  simp only [Nat.cast_sum, sum_div, mul_sum]
  refine sum_le_sum fun a ha' => sum_le_sum fun b hb' => ?_
  refine (F.sieve hH hB (ha a ha') (ha b hb') hz (hs a ha' b hb')).trans ?_
  rw [log_exp]
  exact le_of_eq (by simp only [div_eq_mul_inv, mul_inv]; ring)

theorem location_cover {i j : ℕ} {p : ℕ × ℕ} (C : Completion p)
    {D : Finset ℕ} (t u H B : ℝ) {A : Finset ℕ} {z : ℝ}
    (h : ∀ n ∈ D, ∃ a ∈ A, a ∣ n ∧ Rough z (n / a))
    (x : ℤ × ℤ) (hx : x ∈ locations (neighbors p D i j t u) C H B) :
    (∃ a ∈ A, eligible z a ((C.chart H B).R x)) ∧
    (∃ b ∈ A, eligible z b ((C.chart H B).S x)) := by
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
  obtain ⟨hr,hs,_⟩ := goodPairs_spec (mem_filter.mp hq).1
  rw [(C.decode H B q).1, (C.decode H B q).2]
  simpa only [eligible, Int.natAbs_natCast] using And.intro (h _ hr) (h _ hs)

/-- The height bound, after taking logarithms of the sieve size condition. -/
theorem prefix_size {D : Finset ℕ} {m l j k : ℕ} {T K R ξ : ℝ}
    (P : PrefixData D m T K R) (hT : 1 ≤ T) (hK : 1 ≤ K)
    (hξ : ξ ≤ 1 / (4 * (2 * K + 10))) (hk : 0 < k) (hj : 0 < j)
    (hm : binScale T m ≤ ξ * log (X j)) (hl : l ≤ m)
    (hr : (1 + ((m - l : ℕ) : ℝ)) * ((j : ℝ) / k) ≤ 2 * X (m - l))
    (a : ℕ) (ha : a ∈ P.A l) (b : ℕ) (hb : b ∈ P.A l) :
    (a : ℝ) * b * exp (binScale T l) ^ 10 ≤ √(X k) := by
  let v := 1 + ((m - l : ℕ) : ℝ)
  let y := binScale T l
  have hv : 1 ≤ v := by unfold v; simp
  have hy := binScale_pos (by linarith : 0 < T) l
  have he : X (m - l) * y = binScale T m := by
    unfold y binScale X
    rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hl]
  have h₁ : v * y * ((j : ℝ) / k) ≤ 2 * ξ * ((j : ℝ) * log 2) := by
    rw [mul_right_comm, mul_assoc 2, ← X_log]
    refine (mul_le_mul_of_nonneg_right hr hy.le).trans ?_
    rw [mul_assoc, he]
    gcongr
  have h₂ : v * y ≤ 2 * ξ * ((k : ℝ) * log 2) := by
    refine le_of_mul_le_mul_right ?_ (by positivity : 0 < (j : ℝ) / k)
    exact h₁.trans (le_of_eq (by field_simp))
  have h₃ : (2 * K + 10) * (v * y) ≤ (k : ℝ) * log 2 / 2 := by
    have h₃ := (le_div_iff₀ (by linarith : 0 < 4 * (2 * K + 10))).mp hξ
    have h₄ := mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ (k : ℝ) * log 2)
    linarith [mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ 2 * K + 10)]
  have ha' := P.pos l hl a ha
  have hb' := P.pos l hl b hb
  have hx := X_pos k
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_exp, log_sqrt hx.le, X_log]
  push_cast
  change log a + log b + 10 * y ≤ _
  have h₄ : log a ≤ K * v * y := P.height l hl a ha
  have h₅ : log b ≤ K * v * y := P.height l hl b hb
  have h₆ : y ≤ v * y := le_mul_of_one_le_left hy.le hv
  linarith

end BeyondBox.BilliardLaw
