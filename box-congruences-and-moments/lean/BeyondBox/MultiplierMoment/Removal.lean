module

public import BeyondBox.MultiplierMoment.Arithmetic

/-!
# Progression bounds and the separation of conductors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

variable {q f p M N K : ℕ} {T : ℝ} {a : ℤ} {L : Finset ℤ}

theorem not_safe_prime {x : ℤ} (hq : 0 < q) (h : ¬IsCoprime x (q : ℤ)) :
    ∃ p ∈ q.primeFactors, (p : ℤ) ∣ x := by
  rw [Int.isCoprime_iff_gcd_eq_one] at h
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h
  have he := Int.natCast_dvd_natCast.mpr hd
  have hf := he.trans (Int.gcd_dvd_right x q)
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, Int.natCast_dvd_natCast.mp hf, hq.ne'⟩,
    he.trans (Int.gcd_dvd_left x q)⟩

theorem products_progression (hT : Cost (M * N) T) (hf : 0 < f)
    (s : Finset Triple) (hs : s ⊆ initial M ×ˢ (initial N ×ˢ L))
    (hc : ∀ x ∈ s, ∀ y ∈ s, x.2.2 = y.2.2 → (f : ℤ) ∣ x.1 * x.2.1 - y.1 * y.2.1) :
    (s.card : ℝ) ≤ T * (((M : ℝ) * N) / f + 1) * L.card := by
  have he (x : Triple) (hx : x ∈ s) :
      (1 ≤ x.1 ∧ x.1 ≤ M) ∧ (1 ≤ x.2.1 ∧ x.2.1 ≤ N) ∧ x.2.2 ∈ L := by
    simpa only [mem_product, mem_initial] using hs hx
  refine card_fibres_le (fun x => x.2.2) (fun x hx => (he x hx).2.2) ?_
  intro r _
  rw [← Nat.cast_mul]
  apply count_products hT hf (fun x => x.1.toNat) (fun x => x.2.1.toNat)
  · intro x hx
    obtain ⟨⟨hl, hu⟩, ⟨hl', hu'⟩, _⟩ := he x (mem_filter.mp hx).1
    exact ⟨by omega, by omega, Nat.mul_le_mul (by omega) (by omega)⟩
  · intro x hx y hy h1 h2
    obtain ⟨hx, hx'⟩ := mem_filter.mp hx
    obtain ⟨hy, hy'⟩ := mem_filter.mp hy
    have h := he x hx
    have h' := he y hy
    exact Prod.ext (by omega) (Prod.ext (by omega) (hx'.trans hy'.symm))
  intro x hx y hy
  obtain ⟨hx, hx'⟩ := mem_filter.mp hx
  obtain ⟨hy, hy'⟩ := mem_filter.mp hy
  have h := he x hx
  have h' := he y hy
  rw [Nat.cast_mul, Nat.cast_mul, Int.toNat_of_nonneg (by omega : 0 ≤ x.1),
    Int.toNat_of_nonneg (by omega : 0 ≤ x.2.1), Int.toNat_of_nonneg (by omega : 0 ≤ y.1),
    Int.toNat_of_nonneg (by omega : 0 ≤ y.2.1)]
  exact hc x hx y hy (hx'.trans hy'.symm)

theorem same_product {x y : Triple} (ha : IsCoprime a (f : ℤ))
    (hx : a * x.1 * x.2.1 ≡ x.2.2 [ZMOD f]) (hy : a * y.1 * y.2.1 ≡ y.2.2 [ZMOD f])
    (hxy : x.2.2 = y.2.2) : (f : ℤ) ∣ x.1 * x.2.1 - y.1 * y.2.1 := by
  rw [hxy] at hx
  apply ha.symm.dvd_of_dvd_mul_left
  rw [mul_sub, ← mul_assoc, ← mul_assoc a y.1 y.2.1]
  exact Int.modEq_iff_dvd.mp (hy.trans hx.symm)

theorem products_bound (hT : Cost (M * N) T) (hf : 0 < f) (ha : IsCoprime a (f : ℤ)) (L : Finset ℤ) :
    (F f a (initial M) (initial N) L : ℝ) ≤ T * (((M : ℝ) * N) / f + 1) * L.card :=
  products_progression hT hf (solutions f a (initial M) (initial N) L) (filter_subset _ _)
    fun _ hx _ hy hxy => same_product ha (mem_filter.mp hx).2 (mem_filter.mp hy).2 hxy

theorem initial_divisor (hp : 0 < p) (K : ℕ) :
    (((initial K).filter fun r => (p : ℤ) ∣ r).card : ℝ) ≤ (K : ℝ) / p := by
  refine le_trans ?_ Nat.cast_div_le
  apply Nat.cast_le.mpr
  rw [← card_initial (K / p)]
  refine card_le_card_of_injOn (fun r => r / (p : ℤ)) ?_ ?_
  · intro r hr
    obtain ⟨hr, hd⟩ := mem_filter.mp hr
    obtain ⟨hl, hu⟩ := mem_initial.mp hr
    have he := Int.mul_ediv_cancel' hd
    have hp' : (0 : ℤ) < p := by positivity
    rw [mem_coe, mem_initial, Int.natCast_ediv]
    refine ⟨?_, Int.ediv_le_ediv hp' hu⟩
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos hp'.le (show r / (p : ℤ) ≤ 0 by omega)
    omega
  intro r hr r' hr' h
  have he := Int.mul_ediv_cancel' (mem_filter.mp hr).2
  have he' := Int.mul_ediv_cancel' (mem_filter.mp hr').2
  change r / (p : ℤ) = r' / (p : ℤ) at h
  rw [h, he'] at he
  exact he.symm

variable {z : ℝ}

private def lose (p f : ℕ) (a : ℤ) (M N K : ℕ) :=
  (solutions f a (initial M) (initial N) (initial K)).filter fun t =>
    ((p : ℤ) ∣ t.2.2) ∨ ((p : ℤ) ∣ t.1 * t.2.1 ∧ ¬p ∣ f)

private theorem lose_bound (hT : Cost (M * N) T) (hq : 0 < q) (hsize : q ≤ M * N)
    (hf : f ∣ q) (ha : IsCoprime a (f : ℤ)) (hp : p ∈ q.primeFactors) (K : ℕ) :
    ((lose p f a M N K).card : ℝ) ≤ 4 * T * D f M N K / p := by
  have hfp := Nat.pos_of_dvd_of_pos hf hq
  have hpp := (Nat.prime_of_mem_primeFactors hp).pos
  have ht := hT.pos
  let A := solutions f a (initial M) (initial N) ((initial K).filter fun r => (p : ℤ) ∣ r)
  let B := (solutions f a (initial M) (initial N) (initial K)).filter fun t =>
    (p : ℤ) ∣ t.1 * t.2.1 ∧ ¬p ∣ f
  have hs : lose p f a M N K ⊆ A ∪ B := by
    intro t h
    obtain ⟨hs, h1 | h2⟩ := mem_filter.mp h
    · apply mem_union.mpr
      left
      simpa only [A, solutions, mem_filter, mem_product, h1, and_true] using hs
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hs, h2⟩))
  have hA : (A.card : ℝ) ≤ 2 * T * D f M N K / p := by
    have hh : (1 : ℝ) ≤ (M : ℝ) * N / f :=
      (one_le_div (by positivity)).mpr (by exact_mod_cast (Nat.le_of_dvd hq hf).trans hsize)
    refine (products_bound hT hfp ha _).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (show (M : ℝ) * N / f + 1 ≤
      2 * ((M : ℝ) * N / f) by linarith) ht.le) (initial_divisor hpp K) (by positivity)
      (by positivity)).trans_eq ?_
    unfold D; ring
  have hB : (B.card : ℝ) ≤ 2 * T * D f M N K / p := by
    by_cases h : p ∣ f
    · have hb : B = ∅ := by simp [B, h]
      rw [hb, card_empty, Nat.cast_zero]
      unfold D; positivity
    have hc := (Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr h
    have hd := hc.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp) hf
    have hu : (1 : ℝ) ≤ (M : ℝ) * N / (p * (f : ℝ)) :=
      (one_le_div (by positivity)).mpr (by exact_mod_cast (Nat.le_of_dvd hq hd).trans hsize)
    have hb : B ⊆ initial M ×ˢ (initial N ×ˢ initial K) :=
      (filter_subset _ _).trans (filter_subset _ _)
    refine (products_progression hT (Nat.mul_pos hpp hfp) B hb ?_).trans ?_
    · intro x hx y hy hxy
      obtain ⟨hx, h1, _⟩ := mem_filter.mp hx
      obtain ⟨hy, h2, _⟩ := mem_filter.mp hy
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.mpr hc).mul_dvd (dvd_sub h1 h2)
        (same_product ha (mem_filter.mp hx).2 (mem_filter.mp hy).2 hxy)
    rw [Nat.cast_mul, card_initial]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show
      (M : ℝ) * N / (p * (f : ℝ)) + 1 ≤ 2 * ((M : ℝ) * N / (p * (f : ℝ))) by linarith)
      ht.le) (Nat.cast_nonneg K)).trans_eq ?_
    unfold D; ring
  have hc := (card_le_card hs).trans (card_union_le A B)
  have hd : ((lose p f a M N K).card : ℝ) ≤ A.card + (B.card : ℝ) := by exact_mod_cast hc
  exact (hd.trans (add_le_add hA hB)).trans_eq (by ring)

theorem exclusion (hT : Cost (M * N) T) (hq : 0 < q) (hsize : q ≤ M * N)
    (hf : f ∣ q) (ha : IsCoprime a (f : ℤ)) (hz : 0 < z)
    (hr : ∀ p ∈ q.primeFactors, z ≤ (p : ℝ)) (K : ℕ) :
    (F f a (initial M) (initial N) (initial K) : ℝ) -
      restricted q f a (initial M) (initial N) (initial K) ≤ 4 * T ^ 2 * D f M N K / z := by
  let s := solutions f a (initial M) (initial N) (initial K)
  have hs : s.filter (fun t => ¬ safe q t) ⊆
      q.primeFactors.biUnion (fun p => lose p f a M N K) := by
    intro t ht
    obtain ⟨ht, he⟩ := mem_filter.mp ht
    by_cases h : IsCoprime t.2.2 (q : ℤ)
    · obtain ⟨p, hp, hd⟩ := not_safe_prime hq (show ¬IsCoprime (t.1 * t.2.1) (q : ℤ)
        from fun h' => he ⟨h', h⟩)
      refine mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨ht, ?_⟩⟩
      by_cases hpf : p ∣ f
      · have hc := Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hpf) (mem_filter.mp ht).2
        exact .inl (hc.dvd_iff.mp (by rw [mul_assoc]; exact dvd_mul_of_dvd_right hd a))
      exact .inr ⟨hd, hpf⟩
    obtain ⟨p, hp, hd⟩ := not_safe_prime hq h
    exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr ⟨ht, .inl hd⟩⟩
  change (s.card : ℝ) - ((s.filter (safe q)).card : ℝ) ≤ _
  have he := card_filter_add_card_filter_not (s := s) (safe q)
  have hh : (s.card : ℝ) - ((s.filter (safe q)).card : ℝ) =
      ((s.filter fun t => ¬ safe q t).card : ℝ) := by
    rw [sub_eq_iff_eq_add', ← Nat.cast_add, he]
  rw [hh]
  refine (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  have ht := hT.pos
  have ht' : 0 ≤ D f M N K := by unfold D; positivity
  refine (sum_le_sum (g := fun _ => 4 * T * D f M N K / z) fun p hp =>
    (lose_bound hT hq hsize hf ha hp K).trans (div_le_div_of_nonneg_left
      (by positivity) hz (hr p hp))).trans ?_
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (prime_count_le hq)).trans
    (hT.tau _ hsize)) (by positivity)).trans_eq (by ring)

open ArithmeticFunction Filter

theorem D_pos (hq : 0 < q) (hs : 0 < M * N) (hk : 0 < K) : 0 < D q M N K := by
  rw [D, ← Nat.cast_mul]
  positivity

theorem initial_bound (hT : Cost (M * N) T) (hf : 0 < f) (hs : f ≤ M * N)
    (ha : IsCoprime a (f : ℤ)) (K : ℕ) :
    (F f a (initial M) (initial N) (initial K) : ℝ) ≤ 2 * T * D f M N K := by
  have hh : (1 : ℝ) ≤ (M : ℝ) * N / f :=
    (one_le_div (by positivity)).mpr (by exact_mod_cast hs)
  refine (products_bound hT hf ha _).trans ?_
  rw [card_initial]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (show (M : ℝ) * N / f + 1 ≤ 2 * ((M : ℝ) * N / f) by linarith) hT.pos.le)
    (Nat.cast_nonneg K)).trans_eq (by unfold D; ring)

theorem conductor_error (hT : Cost (M * N) T) (hq : 0 < q) (hs : q ≤ M * N)
    (hk : 0 < K) (hf : f ∣ q) (ha : IsCoprime a (q : ℤ)) (hz : 0 < z)
    (hr : ∀ p ∈ q.primeFactors, z ≤ (p : ℝ)) :
    |(f.totient : ℝ) * restricted q f a (initial M) (initial N) (initial K) /
      (D q M N K * q.totient) - (E f a M N K + 1)| ≤ 8 * T ^ 3 / z := by
  have hfp := Nat.pos_of_dvd_of_pos hf hq
  have ha' := ha.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr hf)
  have hpp := Nat.totient_pos.mpr hq
  have hd := D_pos hfp (hq.trans_le hs) hk
  have ht := hT.pos
  let U : ℝ := restricted q f a (initial M) (initial N) (initial K)
  let V : ℝ := F f a (initial M) (initial N) (initial K)
  have hv : U ≤ V := Nat.cast_le.mpr (card_filter_le _ _)
  have hu : 0 ≤ U := Nat.cast_nonneg _
  have ha1 := hv.trans (initial_bound hT hfp ((Nat.le_of_dvd hq hf).trans hs) ha' K)
  have ha2 := exclusion hT hq hs hf ha' hz hr K
  have he : (f.totient : ℝ) * U / (D q M N K * q.totient) = densityRatio q f * U / D f M N K := by
    unfold densityRatio D
    field_simp
  change |(f.totient : ℝ) * U / (D q M N K * q.totient) - (V / D f M N K - 1 + 1)| ≤ _
  rw [he, sub_add_cancel, ← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  rw [show densityRatio q f * U - V = (densityRatio q f - 1) * U - (V - U) by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hu, abs_of_nonneg (sub_nonneg.mpr hv)]
  refine (add_le_add (mul_le_mul (ratio_close (hT.mono hs) hq hz hr hf) ha1 hu (by positivity))
    ha2).trans ?_
  have hh := mul_le_mul_of_nonneg_right hT.one
    (show 0 ≤ 4 * T ^ 2 * D f M N K / z by positivity)
  rw [one_mul] at hh
  exact (add_le_add le_rfl hh).trans_eq (by ring)

theorem separation (hT : Cost (M * N) T) (hq : 1 < q) (hs : q ≤ M * N)
    (hk : 0 < K) (ha : IsCoprime a (q : ℤ)) (hz : 0 < z)
    (hr : ∀ p ∈ q.primeFactors, z ≤ (p : ℝ)) :
    |P q a M N K - ∑ f ∈ q.divisors, (moebius (q / f) : ℝ) * E f a M N K| ≤
      8 * T ^ 4 / z := by
  have : NeZero q := ⟨by omega⟩
  have he : (∑ f ∈ q.divisors, (moebius (q / f) : ℝ) * (E f a M N K + 1)) =
      ∑ f ∈ q.divisors, (moebius (q / f) : ℝ) * E f a M N K := by
    simp only [mul_add, mul_one, sum_add_distrib, sum_moebius_compl hq, add_zero]
  rw [← he, projected_real ha, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (g := fun _ => 8 * T ^ 3 / z) fun f hf => ?_).trans ?_
  · rw [← mul_sub, abs_mul]
    have hm : |(moebius (q / f) : ℝ)| ≤ 1 := by
      exact_mod_cast (abs_moebius_le_one (n := q / f))
    exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans
      (conductor_error hT (by omega) hs hk (Nat.dvd_of_mem_divisors hf) ha hz hr)
  have ht := hT.pos
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (hT.tau _ hs) (by positivity)).trans_eq (by ring)

theorem mobBound : MobBound := by
  intro C ε _ he
  filter_upwards [eventually_cost 3 4 8 he, tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop C)] with N h hC
  obtain ⟨T, hT, hT'⟩ := h
  intro M K q a _ hM hk _ hs ha z hz hr hq
  have hm : M ≤ N ^ 2 := by
    have hh : (M : ℝ) ≤ (N : ℝ)^2 := hM.trans (by rw [sq]; gcongr)
    exact_mod_cast hh
  have hb : M * N ≤ N ^ 3 := by rw [pow_succ]; exact Nat.mul_le_mul_right _ hm
  have hp := zero_lt_one.trans hz
  exact (separation (hT.mono hb) hq hs hk ha hp hr).trans
    (div_le_div_of_nonneg_right hT' hp.le)

end BeyondBox.MultiplierMoment
