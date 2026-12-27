module

public import BeyondBox.SparseSieve.LinearSieve
public import BeyondBox.SparseSieve.Integral
public import BeyondBox.SparseSieve.Marked

/-!
# Bounding the number of prime divisors by their logarithmic cost
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SparseSieve

open Real

theorem sum_log_le {n : ℕ} (hn : 0 < n) :
    (∑ p ∈ n.primeFactors, log p) ≤ log n := by
  have hp : ∀ p ∈ n.primeFactors, 0 < (p:ℝ) := fun p h =>
    Nat.cast_pos.mpr (Nat.pos_of_mem_primeFactors h)
  rw [← Real.log_prod (fun p h => (hp p h).ne')]
  refine log_le_log (prod_pos hp) ?_
  rw [← Nat.cast_prod]
  exact Nat.cast_le.mpr (Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n))

/-- A marked band has uniformly bounded multiplicity in a finite sum over moduli. -/
theorem marked_log_bound (P : Finset ℕ) {z : ℝ}
    (hp : ∀ p ∈ P, p.Prime ∧ z ≤ log p) {n : ℕ} (hn : 0 < n) :
    ((P.filter fun p => p ∣ n).card : ℝ) * z ≤ log n := by
  let t := P.filter fun p => p ∣ n
  have hs : t ⊆ n.primeFactors := by
    intro p h
    exact (hp p (mem_filter.mp h).1).1.mem_primeFactors (mem_filter.mp h).2 hn.ne'
  have hl : (∑ _ ∈ t, z) ≤ ∑ p ∈ t, log p :=
    sum_le_sum fun p h => (hp p (mem_filter.mp h).1).2
  rw [sum_const,nsmul_eq_mul] at hl
  refine hl.trans ((sum_le_sum_of_subset_of_nonneg hs ?_).trans (sum_log_le hn))
  exact fun p h _ => log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors h).one_lt.le)

/-- The log budget in the sieve level pays for fewer than three marks. -/
theorem level_multiplicity (P : Finset ℕ) {D : ℝ} (hD : 1 < D)
    (hp : ∀ p ∈ P, p.Prime ∧ ρ * log D ≤ log p) (n : ℕ) (hn : n ∈ Icc 1 ⌊D⌋₊) :
    ((P.filter fun p => p ∣ n).card : ℝ) ≤ 2 := by
  obtain ⟨hn₁,hn₂⟩ := mem_Icc.mp hn
  have hle := (Nat.cast_le.mpr hn₂ : (n:ℝ) ≤ ⌊D⌋₊).trans (Nat.floor_le (by linarith))
  have h := (marked_log_bound P hp hn₁).trans (log_le_log (by positivity) hle)
  have hlt : ((P.filter fun p => p ∣ n).card : ℝ) < 3 := by
    by_contra! hc
    have hs := mul_le_mul_of_nonneg_right hc (show 0 ≤ ρ * log D from
      mul_nonneg (by norm_num [ρ]) (log_pos hD).le)
    unfold ρ at h hs
    linarith [log_pos hD]
  exact_mod_cast Nat.le_of_lt_succ (show (P.filter fun p => p ∣ n).card < 3 by exact_mod_cast hlt)


/-- The penalty is paid once per distinct prime. -/
def penalty (L : ℝ) (n : ℕ) :=
  ∑ p ∈ (band L).filter (fun p => p ∣ n), mark (log p / L)

theorem in_band {p : ℕ} {L : ℝ} (hL : 0 < L) (hp : p ∈ band L) :
    log p / L ∈ Set.Ico ρ β :=
  ⟨(le_div_iff₀ hL).mpr (mem_band.mp hp).2.1, (div_lt_iff₀ hL).mpr (mem_band.mp hp).2.2⟩

theorem mark_bounds {p : ℕ} {L : ℝ} (hL : 0 < L) (hp : p ∈ band L) :
    0 ≤ mark (log p / L) ∧ mark (log p / L) ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := in_band hL hp
  unfold mark
  have hb : 0 < β := by norm_num [β]
  exact ⟨sub_nonneg.mpr ((div_le_one hb).mpr h₂.le),
    sub_le_self _ (div_nonneg ((show 0 ≤ ρ by norm_num [ρ]).trans h₁) hb.le)⟩

theorem penalty_nonneg (n : ℕ) {L : ℝ} (hL : 0 < L) :
    0 ≤ penalty L n :=
  sum_nonneg fun _ hp => (mark_bounds hL (mem_filter.mp hp).1).1

theorem penalty_floor {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (hr : rough (exp (ρ*L)) n) :
    (n.primeFactors.card : ℝ) - log n / L / β ≤ penalty L n := by
  have he : (band L).filter (fun p => p ∣ n) =
      n.primeFactors.filter (fun p : ℕ => log p < β * L) := by
    ext p
    rw [mem_filter,mem_band,mem_filter]
    constructor
    · exact fun ⟨⟨hp,_,hl⟩,hd⟩ => ⟨hp.mem_primeFactors hd hn.ne',hl⟩
    · rintro ⟨hp,hl⟩
      exact ⟨⟨Nat.prime_of_mem_primeFactors hp,
        (le_log_iff_exp_le (Nat.cast_pos.mpr (Nat.pos_of_mem_primeFactors hp))).mpr
          (hr p hp),hl⟩, Nat.dvd_of_mem_primeFactors hp⟩
  have hb : 0 < β := by norm_num [β]
  calc
    _ ≤ (n.primeFactors.card : ℝ) - (∑ p ∈ n.primeFactors, log p) / L / β :=
      sub_le_sub_left (div_le_div_of_nonneg_right
        (div_le_div_of_nonneg_right (sum_log_le hn) hL.le) hb.le) _
    _ = ∑ p ∈ n.primeFactors, mark (log p / L) := by
      simp [mark,sum_sub_distrib,sum_div]
    _ ≤ penalty L n := by
      rw [penalty,he,sum_filter]
      refine sum_le_sum fun p _ => ?_
      split_ifs with h
      · exact le_rfl
      · exact sub_nonpos.mpr ((one_le_div hb).mpr ((le_div_iff₀ hL).mpr (not_lt.mp h)))

theorem few_factors {L : ℝ} (hL : 0 < L) {n : ℕ} (hn : 0 < n)
    (hr : rough (exp (ρ*L)) n) (hu : log n ≤ (227/100) * L)
    (hp : penalty L n < c₀) : n.primeFactors.card ≤ 3 := by
  have h := (penalty_floor hL hn hr).trans_lt hp
  have ht : log n / L ≤ 227/100 := (div_le_iff₀ hL).mpr hu
  unfold β c₀ at h
  have hh : (n.primeFactors.card : ℝ) < 4 := by linarith
  exact Nat.le_of_lt_succ (by exact_mod_cast hh : n.primeFactors.card < 4)

variable {ι : Type}

/-- Candidates prior to removal of repeated prime factors and common divisors. -/
def candidates (s : Finset ι) (Q : ι → ℕ) (L : ℝ) :=
  (sift s Q (exp (ρ*L))).filter fun i => (Q i).primeFactors.card ≤ 3

theorem charge (s : Finset ι) (Q : ι → ℕ) {L : ℝ} (hL : 0 < L)
    (hpos : ∀ i ∈ s, 0 < Q i) (hsize : ∀ i ∈ s, log (Q i) ≤ (227/100) * L) :
    c₀ * ((sift s Q (exp (ρ*L))).card : ℝ) -
      (∑ p ∈ band L, mark (log p / L) *
        ((sift (s.filter fun i => p ∣ Q i) Q (exp (ρ*L))).card : ℝ)) ≤
      ((candidates s Q L).card : ℝ) := by
  let z := exp (ρ*L)
  have he : (∑ i ∈ sift s Q z, penalty L (Q i)) =
      ∑ p ∈ band L, mark (log p / L) *
        ((sift (s.filter fun i => p ∣ Q i) Q z).card : ℝ) := by
    simp_rw [penalty, sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    have he' : (sift s Q z).filter (fun i => p ∣ Q i) =
        sift (s.filter fun i => p ∣ Q i) Q z := by
      ext i
      simp [sift,and_comm,and_assoc]
    rw [← sum_filter, he', sum_const, nsmul_eq_mul, mul_comm]
  have hs : c₀ * ((sift s Q z).card : ℝ) = ∑ _ ∈ sift s Q z, c₀ := by
    rw [sum_const,nsmul_eq_mul,mul_comm]
  have hc : ((candidates s Q L).card : ℝ) = ∑ _ ∈ candidates s Q L, (1:ℝ) := by simp
  rw [← he,hs,hc,← sum_sub_distrib,candidates,sum_filter]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨his,hr⟩ := mem_filter.mp hi
  split_ifs with hk
  · exact (sub_le_self _ (penalty_nonneg _ hL)).trans c₀_bound.2.le
  · exact sub_nonpos.mpr (le_of_not_gt fun hp =>
      hk (few_factors hL (hpos i his) hr (hsize i his) hp))

end BeyondBox.SparseSieve
