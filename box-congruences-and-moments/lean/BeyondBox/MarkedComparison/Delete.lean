module

public import BeyondBox.MarkedComparison.SieveProducts
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.BigOperators

/-!
# Selection of distinct prime divisors and exact residual multiplicities
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

variable {ι : Type*} [Fintype ι]

def hits (S : Finset ℕ) (n : ℕ) := S.filter (· ∣ n)

def choices [DecidableEq ι] (P : ι → Finset ℕ) (n : ℕ) :=
  Fintype.piFinset (fun i => hits (P i) n)

/-- Uniform choice in each occupied band. -/
def uniformChoice [DecidableEq ι] (P : ι → Finset ℕ) (n : ℕ) := ((choices P n).card : ℝ)⁻¹

/-- Residual factor from Hughes's marked divisor identity. -/
def rho (P : ι → Finset ℕ) (u : ℕ) : ℝ :=
  (∏ i, (((hits (P i) u).card : ℝ) + 1))⁻¹

theorem rho_mem (P : ι → Finset ℕ) (u : ℕ) : rho P u ∈ Set.Icc (0:ℝ) 1 := by
  unfold rho
  have he : (1:ℝ) ≤ ∏ i, (((hits (P i) u).card : ℝ) + 1) :=
    one_le_prod₀ fun i _ => le_add_of_nonneg_left (by positivity)
  exact ⟨inv_nonneg.mpr (le_trans zero_le_one he), inv_le_one_of_one_le₀ he⟩

theorem uniformChoice_total [DecidableEq ι] {P : ι → Finset ℕ} {n : ℕ}
    (h : ∀ i, (hits (P i) n).Nonempty) :
    ∑ _ ∈ choices P n, uniformChoice P n = 1 := by
  have hp : 0 < (choices P n).card := by
    rw [choices, Fintype.card_piFinset]
    exact prod_pos fun i _ => card_pos.mpr (h i)
  rw [sum_const, nsmul_eq_mul, uniformChoice, mul_inv_cancel₀ (by positivity)]

structure Separated (P : ι → Finset ℕ) : Prop where
  prime : ∀ i q, q ∈ P i → q.Prime
  disjoint : ∀ i j, i ≠ j → Disjoint (P i) (P j)

namespace Separated

variable [DecidableEq ι] {P : ι → Finset ℕ} (h : Separated P) {p : ι → ℕ}

include h in
theorem injective (hp : p ∈ Fintype.piFinset P) : Function.Injective p := by
  intro i j he
  by_contra hne
  have hi := Fintype.mem_piFinset.mp hp i
  have hj := Fintype.mem_piFinset.mp hp j
  exact disjoint_left.mp (h.disjoint i j hne) (he ▸ hi) hj

include h in
theorem prod_dvd (hp : p ∈ Fintype.piFinset P) (n : ℕ) :
    ∏ i, p i ∣ n ↔ ∀ i, p i ∣ n := by
  have hi := (h.injective hp).injOn (s := (univ : Finset ι))
  have hm : modulus (univ.image p) = ∏ i, p i := prod_image hi
  have hT : ∀ q ∈ univ.image p, q.Prime := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact h.prime i _ (Fintype.mem_piFinset.mp hp i)
  rw [← hm, ← Int.natCast_dvd_natCast, modulus_dvd hT]
  simp only [forall_mem_image, mem_univ, forall_true_left, Int.natCast_dvd_natCast]

include h in
theorem mem_choices (n : ℕ) : p ∈ choices P n ↔ p ∈ Fintype.piFinset P ∧ ∏ i, p i ∣ n := by
  constructor
  · intro hp
    have he (i : ι) := mem_filter.mp (Fintype.mem_piFinset.mp hp i)
    have hm : p ∈ Fintype.piFinset P := Fintype.mem_piFinset.mpr fun i => (he i).1
    exact ⟨hm, (h.prod_dvd hm n).mpr fun i => (he i).2⟩
  · rintro ⟨hp,hd⟩
    exact Fintype.mem_piFinset.mpr fun i =>
      mem_filter.mpr ⟨Fintype.mem_piFinset.mp hp i, (h.prod_dvd hp n).mp hd i⟩

include h in
theorem prime_in_prod (hp : p ∈ Fintype.piFinset P) {q : ℕ} (hq : q.Prime) :
    q ∣ ∏ i, p i ↔ ∃ i, q = p i := by
  rw [hq.prime.dvd_finsetProd_iff]
  simp only [mem_univ, true_and]
  exact exists_congr fun i =>
    ((h.prime i (p i) (Fintype.mem_piFinset.mp hp i)).dvd_iff_eq hq.ne_one).trans eq_comm

include h in
theorem hits_restore (hp : p ∈ Fintype.piFinset P) (i : ι) (u : ℕ) :
    hits (P i) ((∏ j, p j) * u) = insert (p i) (hits (P i) u) := by
  ext q
  simp only [hits, mem_filter, mem_insert]
  by_cases hq : q ∈ P i
  · have ht := h.prime i q hq
    rw [ht.dvd_mul, h.prime_in_prod hp ht]
    have he : (∃ j, q = p j) ↔ q = p i := by
      refine ⟨?_, fun he => ⟨i,he⟩⟩
      rintro ⟨j,rfl⟩
      by_cases e : i = j
      · rw [e]
      · exact (disjoint_left.mp (h.disjoint i j e) hq (Fintype.mem_piFinset.mp hp j)).elim
    simp [he, hq]
  · have hn : q ≠ p i := by rintro rfl; exact hq (Fintype.mem_piFinset.mp hp i)
    simp [hq, hn]

include h in
theorem hits_other (hp : p ∈ Fintype.piFinset P) (u : ℕ) {B : Finset ℕ}
    (hB : ∀ q ∈ B, q.Prime) (hdis : ∀ i, Disjoint B (P i)) :
    hits B ((∏ j, p j) * u) = hits B u := by
  ext q
  simp only [hits, mem_filter]
  refine and_congr_right fun hq => ?_
  rw [(hB q hq).dvd_mul, h.prime_in_prod hp (hB q hq)]
  have hn : ¬ ∃ j, q = p j := by
    rintro ⟨j, rfl⟩
    exact disjoint_left.mp (hdis j) hq (Fintype.mem_piFinset.mp hp j)
  simp [hn]

end Separated

end BeyondBox.MarkedComparison

namespace BeyondBox.MarkedComparison

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def repeated (w n : ℕ) : Prop := ∃ q : ℕ, w < q ∧ q.Prime ∧ q^2 ∣ n

namespace Separated

variable {P : ι → Finset ℕ} (h : Separated P) {p : ι → ℕ}

include h in
theorem rho_le (hp : p ∈ Fintype.piFinset P) (u : ℕ) :
    rho P u ≤ uniformChoice P ((∏ i, p i) * u) := by
  rw [rho, uniformChoice, choices, Fintype.card_piFinset, Nat.cast_prod]
  have he (i : ι) := h.hits_restore hp i u
  have hl : ∀ i, 0 < ((hits (P i) ((∏ j, p j) * u)).card : ℝ) := by
    intro i
    rw [he]
    exact_mod_cast card_pos.mpr (insert_nonempty _ _)
  refine (inv_le_inv₀ (prod_pos (fun _ _ => by positivity)) (prod_pos (fun i _ => hl i))).mpr ?_
  refine prod_le_prod₀ (fun _ _ => by positivity) (fun i _ => ?_)
  rw [he]
  exact_mod_cast card_insert_le _ _

include h in
theorem rho_eq (hp : p ∈ Fintype.piFinset P) {u w : ℕ}
    (hw : ∀ i q, q ∈ P i → w < q)
    (hn : ¬repeated w ((∏ i, p i) * u)) :
    rho P u = uniformChoice P ((∏ i, p i) * u) := by
  rw [rho, uniformChoice, choices, Fintype.card_piFinset, Nat.cast_prod]
  congr 1
  refine prod_congr rfl fun i _ => ?_
  have hi := Fintype.mem_piFinset.mp hp i
  have hn' : p i ∉ hits (P i) u := fun e => hn ⟨p i, hw i _ hi, h.prime i _ hi, by
    rw [sq]
    exact Nat.mul_dvd_mul (dvd_prod_of_mem p (mem_univ i)) (mem_filter.mp e).2⟩
  rw [h.hits_restore hp i u, card_insert_of_notMem hn', Nat.cast_add, Nat.cast_one]

include h in
theorem rho_choice_le {n : ℕ} (hp : p ∈ choices P n) :
    rho P (n / (∏ i, p i)) ≤ uniformChoice P n := by
  obtain ⟨ha, hd⟩ := (h.mem_choices n).mp hp
  simpa only [Nat.mul_div_cancel' hd] using h.rho_le ha (n / (∏ i, p i))

include h in
theorem rho_choice_eq {n w : ℕ} (hp : p ∈ choices P n)
    (hw : ∀ i q, q ∈ P i → w < q) (hn : ¬repeated w n) :
    rho P (n / (∏ i, p i)) = uniformChoice P n := by
  obtain ⟨ha, hd⟩ := (h.mem_choices n).mp hp
  have he := Nat.mul_div_cancel' hd
  simpa only [he] using h.rho_eq (u := n / (∏ i, p i)) ha hw (by rw [he]; exact hn)

include h in
theorem total_rho_le (n : ℕ) :
    ∑ p ∈ choices P n, rho P (n / (∏ i, p i)) ≤ 1 := by
  refine (sum_le_sum (fun _ hp => h.rho_choice_le hp)).trans ?_
  by_cases h0 : (choices P n).card = 0
  · rw [card_eq_zero.mp h0, sum_empty]
    exact zero_le_one
  · rw [sum_const, nsmul_eq_mul, uniformChoice, mul_inv_cancel₀ (by exact_mod_cast h0)]

end Separated

end BeyondBox.MarkedComparison
