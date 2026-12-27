module

public import BeyondBox.BranchFactors.Reduced

/-!
# Branch valuations and global discriminant divisibility
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.BranchFactors

variable {ι : Type*} [Fintype ι] {m B : ℕ}

theorem repeats_pos {F : ℕ} (hf : 0 < F) : 0 < repeats F :=
  Nat.pos_of_ne_zero fun hh => by have h := repeats_mul F; rw [hh,zero_mul] at h; omega

theorem radical_factorization_le (F p : ℕ) : (radical F).factorization p ≤ 1 := by
  unfold radical
  rw [Nat.factorization_prod (fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero),
    sum_apply]
  calc
    _ = ∑ q ∈ F.primeFactors, if q = p then 1 else 0 := by
      refine sum_congr rfl ?_
      intro q hq
      rw [(Nat.prime_of_mem_primeFactors hq).factorization,Finsupp.single_apply]
      by_cases h : p = q
      · rw [h]
      · simp [h,Ne.symm h]
    _ ≤ 1 := by rw [sum_ite_eq']; split <;> omega

theorem repeat_bound (F p : ℕ) : F.factorization p - 1 ≤ (repeats F).factorization p := by
  unfold repeats
  rw [Nat.factorization_div (show radical F ∣ F from F.prod_primeFactors_dvd),Finsupp.tsub_apply]
  exact Nat.sub_le_sub_left (radical_factorization_le F p) _

namespace BranchData

variable (A : BranchData ι m B)

def delta (f : ι → ℕ) := ∏ i, f i ^ (A.cycle i).index

def complement (f : ι → ℕ) := ∏ i, f i ^ (m - (A.cycle i).index)

theorem complementary (f : ι → ℕ) :
    (∏ i, f i)^m = A.delta f * A.complement f := by
  rw [delta,complement,← prod_mul_distrib,← prod_pow]
  exact prod_congr rfl fun i _ => by
    rw [← pow_add,Nat.add_sub_of_le (A.cycle i).index_lt.le]

theorem delta_pos {f : ι → ℕ} (hf : ∀ i, 0 < f i) : 0 < A.delta f :=
  prod_pos fun i _ => pow_pos (hf i) _

theorem delta_val {f : ι → ℕ} (hf : ∀ i, 0 < f i) (p : ℕ) :
    (A.delta f).factorization p =
      ∑ i, (A.cycle i).index * (f i).factorization p := by
  rw [delta,Nat.factorization_prod (fun i _ => (pow_pos (hf i) _).ne'),
    sum_apply]
  exact sum_congr rfl fun i _ => by
    rw [Nat.factorization_pow,smul_apply,smul_eq_mul]

theorem branch_val {f : ι → ℕ} (hf : ∀ i, 0 < f i) (p : ℕ) :
    (∏ i, f i).factorization p = ∑ i, (f i).factorization p := by
  rw [Nat.factorization_prod (fun i _ => (hf i).ne'),sum_apply]

theorem delta_val_le {f : ι → ℕ} (hf : ∀ i, 0 < f i) (p : ℕ) :
    (A.delta f).factorization p ≤ m * (∏ i, f i).factorization p := by
  rw [A.delta_val hf,branch_val hf,mul_sum]
  exact sum_le_sum fun i _ => Nat.mul_le_mul_right _ (A.cycle i).index_lt.le

/-- Tame specialization input in the given permutation action. The hypothesis
of a unique positive valuation is the separation of branch points. -/
def Good (f : ι → ℕ) (d p : ℕ) : Prop :=
  ((∀ i, (f i).factorization p = 0) ∧ d = 0) ∨
    ∃ i, (∀ j, j ≠ i → (f j).factorization p = 0) ∧
      d = (A.cycle i).powerIndex ((f i).factorization p)

theorem good_val {f : ι → ℕ} (hf : ∀ i, 0 < f i) {p d : ℕ} (hg : A.Good f d p) :
    Tame m ((∏ i, f i).factorization p) d ∧
    d ≤ (A.delta f).factorization p ∧
    (A.delta f).factorization p ≤ d + m * ((∏ i, f i).factorization p - 1) := by
  rw [A.delta_val hf,branch_val hf]
  rcases hg with ⟨h,rfl⟩|⟨i,h,rfl⟩
  · simp [h,Tame]
  · rw [sum_eq_single i (fun j _ hj => h j hj) (by simp),
      sum_eq_single i (fun j _ hj => by rw [h j hj,mul_zero]) (by simp)]
    exact ⟨Or.inr ⟨A.cycle i,rfl⟩,(A.cycle i).powerIndex_le _,(A.cycle i).loss_le _⟩

theorem loss_dvd {f : ι → ℕ} (hf : ∀ i, 0 < f i) {D Z : ℕ} (hd : 0 < D)
    (hz : 0 < Z) (hg : ∀ p : ℕ, p.Prime → ¬p ∣ Z → A.Good f (D.factorization p) p) :
    A.delta f ∣ D * (Z * repeats (∏ i, f i)) ^ m := by
  have hF : 0 < ∏ i, f i := prod_pos fun i _ => hf i
  have hk := repeats_pos hF
  apply (Nat.factorization_le_iff_dvd (A.delta_pos hf).ne' (by positivity)).mp
  intro p
  by_cases hp : p.Prime
  · rw [Nat.factorization_mul hd.ne' (by positivity),add_apply,
      Nat.factorization_pow,smul_apply,smul_eq_mul,
      Nat.factorization_mul hz.ne' hk.ne',add_apply]
    have hr := repeat_bound (∏ i, f i) p
    by_cases h : p ∣ Z
    · have hpz := hp.factorization_pos_of_dvd hz.ne' h
      exact (A.delta_val_le hf p).trans (le_add_left
        (Nat.mul_le_mul_left m (by omega)))
    · exact (A.good_val hf (hg p hp h)).2.2.trans
        (Nat.add_le_add_left (Nat.mul_le_mul_left m (by omega)) _)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

theorem disc_dvd {f : ι → ℕ} (hf : ∀ i, 0 < f i) {D Z E : ℕ} (hd : 0 < D)
    (he : 0 < E) (hg : ∀ p : ℕ, p.Prime → ¬p ∣ Z → A.Good f (D.factorization p) p)
    (hb : ∀ p : ℕ, p.Prime → p ∣ Z → D.factorization p ≤ E.factorization p) :
    D ∣ E * A.delta f := by
  apply (Nat.factorization_le_iff_dvd hd.ne' (mul_pos he (A.delta_pos hf)).ne').mp
  intro p
  rw [Nat.factorization_mul he.ne' (A.delta_pos hf).ne',add_apply]
  by_cases hp : p.Prime
  · by_cases h : p ∣ Z
    · exact le_add_right (hb p hp h)
    · exact le_add_left (A.good_val hf (hg p hp h)).2.1
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end BranchData

end BeyondBox.BranchFactors
