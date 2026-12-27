module

public import BeyondBox.MultiplierMoment.Defs
public import Mathlib.NumberTheory.MulChar.Lemmas
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import BeyondBox.MultiplierMoment.Subpower

/-!
# Primitive projection, unit densities and sparse fibres
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment

open DirichletCharacter
open scoped ComplexConjugate

abbrev Triple := ℤ × ℤ × ℤ

/-- Solutions counted with all three coordinates restricted to units modulo the parent. -/
def safe (q : ℕ) (t : Triple) : Prop :=
  IsCoprime (t.1 * t.2.1) (q : ℤ) ∧ IsCoprime t.2.2 (q : ℤ)

/-- Solutions modulo a divisor, including all gcd strata. -/
def solutions (f : ℕ) (a : ℤ) (I J L : Finset ℤ) : Finset Triple :=
  (I ×ˢ (J ×ˢ L)).filter fun t => a * t.1 * t.2.1 ≡ t.2.2 [ZMOD f]

def restricted (q f : ℕ) (a : ℤ) (I J L : Finset ℤ) : ℕ :=
  ((solutions f a I J L).filter (safe q)).card

variable {q f : ℕ} {a : ℤ}

theorem sum_by_level [NeZero q] (hf : f ∣ q) (w : DirichletCharacter ℂ q → ℂ) :
    (∑ χ : DirichletCharacter ℂ q with χ.conductor ∣ f, w χ) =
      ∑ ψ : DirichletCharacter ℂ f, w (changeLevel hf ψ) := by
  symm
  apply sum_bij (fun ψ _ => changeLevel hf ψ)
  · intro ψ _
    rw [mem_filter, conductor_changeLevel]
    exact ⟨mem_univ _, ψ.conductor_dvd_level⟩
  · intro ψ _ ψ' _ h
    exact changeLevel_injective hf h
  · intro χ hχ
    obtain ⟨_, ψ, he⟩ := (mem_conductorSet_iff_conductor_dvd χ hf).mpr (mem_filter.mp hχ).2
    exact ⟨ψ, mem_univ _, he.symm⟩
  · intro _ _; rfl

theorem char_conj {n : ℕ} (χ : DirichletCharacter ℂ n) (x : ZMod n) (h : IsUnit x) :
    conj (χ x) = χ x⁻¹ := by
  rw [starRingEnd_apply, MulChar.star_apply', MulChar.inv_apply_eq_inv']
  exact inv_eq_of_mul_eq_one_right (by rw [← map_mul, ZMod.mul_inv_of_unit x h, map_one])

theorem char_pair [NeZero q] {r : ℤ} (hr : IsCoprime r (q : ℤ)) (b : ℤ) :
    (∑ χ : DirichletCharacter ℂ q, χ (b : ZMod q) * conj (χ (r : ZMod q))) =
      if b ≡ r [ZMOD q] then (q.totient : ℂ) else 0 := by
  have hu := (ZMod.isUnit_intCast_iff_isCoprime r q).mpr hr.symm
  refine Eq.trans (b := ∑ χ : DirichletCharacter ℂ q, χ (r : ZMod q)⁻¹ * χ (b : ZMod q)) ?_ ?_
  · exact sum_congr rfl fun χ _ => by rw [char_conj _ _ hu, mul_comm]
  rw [sum_char_inv_mul_char_eq ℂ hu]
  simp only [eq_comm (a := (r : ZMod q)), ZMod.intCast_eq_intCast_iff]

private theorem on_tuple [NeZero q] (hf : f ∣ q) (ha : IsCoprime a (q : ℤ)) (t : Triple) :
    (∑ ψ : DirichletCharacter ℂ f,
      changeLevel hf ψ ((a * t.1 * t.2.1 : ℤ) : ZMod q) *
        conj (changeLevel hf ψ (t.2.2 : ZMod q))) =
      if a * t.1 * t.2.1 ≡ t.2.2 [ZMOD f] ∧ safe q t then (f.totient : ℂ) else 0 := by
  have : NeZero f := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) hf⟩
  by_cases ht : safe q t
  · have hb : IsCoprime (a * t.1 * t.2.1) (q : ℤ) := by
      rw [mul_assoc]
      exact ha.mul_left ht.1
    simp_rw [changeLevel_eq_cast_of_dvd' _ hf hb, changeLevel_eq_cast_of_dvd' _ hf ht.2]
    rw [char_pair (ht.2.of_isCoprime_of_dvd_right (Int.natCast_dvd_natCast.mpr hf))]
    simp [ht]
  rw [ite_eq_right (fun h => ht h.2)]
  apply sum_eq_zero
  intro ψ _
  by_cases hr : IsCoprime t.2.2 (q : ℤ)
  · have hb : ¬IsCoprime (a * t.1 * t.2.1) (q : ℤ) := by
      rw [mul_assoc]
      exact fun h => ht ⟨h.of_isCoprime_of_dvd_left (dvd_mul_left _ _), hr⟩
    rw [(apply_eq_zero_iff _ _).mpr hb, zero_mul]
  rw [(apply_eq_zero_iff _ _).mpr hr, map_zero, mul_zero]

theorem level_identity [NeZero q] (hf : f ∣ q) (ha : IsCoprime a (q : ℤ)) (I J L : Finset ℤ) :
    (∑ χ : DirichletCharacter ℂ q with χ.conductor ∣ f, weight a I J L χ) =
      (f.totient : ℂ) * restricted q f a I J L := by
  have he (χ : DirichletCharacter ℂ q) :
      weight a I J L χ = ∑ t ∈ I ×ˢ (J ×ˢ L),
        χ ((a * t.1 * t.2.1 : ℤ) : ZMod q) * conj (χ (t.2.2 : ZMod q)) := by
    simp only [weight, S, map_sum, sum_mul, mul_sum, sum_product, Int.cast_mul, map_mul]
    rw [sum_comm (s := L) (t := J)]
    simp_rw [sum_comm (s := L) (t := I)]
    rw [sum_comm (s := J) (t := I)]
  rw [sum_by_level hf]
  simp_rw [he]
  rw [sum_comm, restricted, solutions, filter_filter, ← sum_boole, mul_sum]
  exact sum_congr rfl fun t _ => by rw [on_tuple hf ha]; split <;> simp

open DirichletCharacter ArithmeticFunction

variable {q : ℕ} {a : ℤ}

/-- Separate the full conductor from counts modulo all divisors, keeping the parent unit test. -/
theorem exact_projection [NeZero q] (ha : IsCoprime a (q : ℤ)) (I J L : Finset ℤ) :
    (∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive, weight a I J L χ) =
      ∑ f ∈ q.divisors, (moebius (q / f) : ℂ) * (f.totient * restricted q f a I J L) := by
  let U (n : ℕ) := ∑ χ : DirichletCharacter ℂ q with χ.conductor = n, weight a I J L χ
  let V (n : ℕ) := (n.totient : ℂ) * restricted q n a I J L
  have hs : ∀ n > 0, n ∈ {n : ℕ | n ∣ q} → ∑ i ∈ n.divisors, U i = V n := by
    intro n hn hd
    change n ∣ q at hd
    unfold V
    rw [← level_identity hd ha]
    refine Eq.trans ?_ (sum_fiberwise_of_maps_to (t := n.divisors)
      (g := fun χ : DirichletCharacter ℂ q => χ.conductor)
      (s := univ.filter fun χ => χ.conductor ∣ n)
      (fun χ h => Nat.mem_divisors.mpr ⟨(mem_filter.mp h).2, hn.ne'⟩) (weight a I J L))
    apply sum_congr rfl
    intro i hi
    unfold U
    rw [filter_filter]
    apply sum_congr _ (fun _ _ => rfl)
    apply filter_congr
    intro χ _
    exact ⟨fun h => ⟨by rw [h]; exact Nat.dvd_of_mem_divisors hi, h⟩, And.right⟩
  have hm := (sum_eq_iff_sum_mul_moebius_eq_on (f := U) (g := V)
    {n : ℕ | n ∣ q} (fun _ _ h1 h2 => dvd_trans h1 h2)).mp hs q (NeZero.pos q) (dvd_refl q)
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x y => (moebius x : ℂ) * V y)] at hm
  simpa only [U, V, DirichletCharacter.isPrimitive_def] using hm.symm

theorem projected_real [NeZero q] (ha : IsCoprime a (q : ℤ)) (M N K : ℕ) :
    P q a M N K =
      ∑ f ∈ q.divisors, (moebius (q / f) : ℝ) *
        ((f.totient : ℝ) * restricted q f a (initial M) (initial N) (initial K) /
          (D q M N K * q.totient)) := by
  rw [P, exact_projection ha, Complex.re_sum, Finset.sum_div]
  apply sum_congr rfl
  intro f _
  rw [← mul_div_assoc]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

theorem sum_moebius_compl (hq : 1 < q) :
    ∑ f ∈ q.divisors, (moebius (q / f) : ℝ) = 0 := by
  have hs : ∀ n > 0, (∑ d ∈ n.divisors, if d = 1 then (1 : ℝ) else 0) = 1 := by
    intro n hn
    simp [Nat.mem_divisors, hn.ne']
  have hm := (sum_eq_iff_sum_mul_moebius_eq (f := fun d => if d = 1 then (1 : ℝ) else 0)
    (g := fun _ => (1 : ℝ))).mp hs q (by omega)
  rw [Nat.sum_divisorsAntidiagonal' (f := fun x _ => (moebius x : ℝ) * 1)] at hm
  simpa [hq.ne'] using hm

variable {M N K : ℕ} {T z : ℝ}

theorem prime_count_le (hq : 0 < q) :
    q.primeFactors.card ≤ q.divisors.card :=
  card_le_card fun _ hp => Nat.mem_divisors.mpr ⟨Nat.dvd_of_mem_primeFactors hp, hq.ne'⟩

theorem totient_lower (hT : (q.divisors.card : ℝ) ≤ T) (hq : 0 < q) :
    (q : ℝ) ≤ T * q.totient := by
  have hh : q ≤ q.divisors.card * q.totient := by
    calc
      q = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
      _ ≤ ∑ _d ∈ q.divisors, q.totient := sum_le_sum fun d hd =>
        Nat.le_of_dvd (Nat.totient_pos.mpr hq) (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by simp
  exact (show (q : ℝ) ≤ q.divisors.card * (q.totient : ℝ) by exact_mod_cast hh).trans
    (mul_le_mul_of_nonneg_right hT (by positivity))

theorem proper_small (hq : 0 < q) (hz : 0 < z)
    (hr : ∀ p ∈ q.primeFactors, z ≤ (p : ℝ)) (hd : f ∣ q) (hne : f ≠ q) :
    (f : ℝ) ≤ (q : ℝ) / z := by
  obtain ⟨d, h⟩ := hd
  have h1 : d ≠ 1 := by intro he; rw [he, mul_one] at h; exact hne h.symm
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
  have hpq : p ∣ q := h.symm ▸ dvd_mul_of_dvd_right hpd f
  have hh : z ≤ (d : ℝ) :=
    (hr p (Nat.mem_primeFactors.mpr ⟨hp, hpq, hq.ne'⟩)).trans
      (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (by intro he; rw [he, mul_zero] at h; exact hq.ne' h)) hpd))
  rw [le_div_iff₀ hz]
  exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans_eq (by exact_mod_cast h.symm)

theorem totient_deficit (hT : (q.divisors.card : ℝ) ≤ T) (hq : 0 < q) (hz : 0 < z)
    (hr : ∀ p ∈ q.primeFactors, z ≤ (p : ℝ)) :
    |(q.totient : ℝ) / q - 1| ≤ T / z := by
  have hd := Nat.mem_divisors.mpr ⟨dvd_refl q, hq.ne'⟩
  have hh : ∑ d ∈ q.divisors.erase q, (d.totient : ℝ) ≤ T * ((q : ℝ) / z) := by
    refine (sum_le_sum (g := fun _ => (q : ℝ) / z) fun d he =>
      (Nat.cast_le.mpr (Nat.totient_le d)).trans (proper_small hq hz hr
        (Nat.dvd_of_mem_divisors (mem_erase.mp he).2) (mem_erase.mp he).1)).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans hT)
      (by positivity)
  have he : (q.totient : ℝ) + ∑ d ∈ q.divisors.erase q, (d.totient : ℝ) = (q : ℝ) := by
    rw [add_sum_erase _ (fun d : ℕ => (d.totient : ℝ)) hd, ← Nat.cast_sum, Nat.sum_totient]
  have hp : 0 < (q : ℝ) := by positivity
  have hl : (q.totient : ℝ) / q ≤ 1 :=
    (div_le_one hp).mpr (Nat.cast_le.mpr (Nat.totient_le _))
  rw [abs_of_nonpos (sub_nonpos.mpr hl), neg_sub, one_sub_div hp.ne',
    div_le_iff₀ hp, div_mul_eq_mul_div, mul_div_assoc]
  linarith

def densityRatio (q f : ℕ) : ℝ := (f.totient : ℝ) / f * (q / (q.totient : ℝ))

theorem ratio_close (hT : Cost q T) (hq : 0 < q) (hz : 0 < z)
    (hr : ∀ p ∈ q.primeFactors, z ≤ (p : ℝ)) (hf : f ∣ q) :
    |densityRatio q f - 1| ≤ 2 * T ^ 2 / z := by
  have hfp := Nat.pos_of_dvd_of_pos hf hq
  have hp := Nat.totient_pos.mpr hq
  have htp : (0 : ℝ) < q.totient := by exact_mod_cast hp
  have hd := totient_deficit (hT.tau q le_rfl) hq hz hr
  have he := totient_deficit (hT.tau f (Nat.le_of_dvd hq hf)) hfp hz
    (fun p h => hr p (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors h,
      (Nat.dvd_of_mem_primeFactors h).trans hf, hq.ne'⟩))
  have ht := (div_le_iff₀ htp).mpr (totient_lower (hT.tau q le_rfl) hq)
  have hdiff := (abs_sub_le ((f.totient : ℝ) / f) 1 (q.totient / (q : ℝ))).trans
    (add_le_add he ((abs_sub_comm _ _).le.trans hd))
  rw [show densityRatio q f - 1 =
      ((f.totient : ℝ) / f - q.totient / q) * (q / (q.totient : ℝ)) by
        unfold densityRatio; rw [sub_mul, div_mul_div_cancel₀ (by positivity), div_self htp.ne'],
    abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ) / q.totient)]
  exact (mul_le_mul hdiff ht (by positivity) ((abs_nonneg _).trans hdiff)).trans_eq (by ring)

open BeyondBox.Pairs BeyondBox.Pairs.Targets

open Size

variable {α β : Type*} {s : Finset α} {t : Finset β} [DecidableEq β]

/-- Sum an upper bound on fibre cardinalities against nonnegative weights. -/
theorem sum_fibres_le (g : α → β) (hg : ∀ a ∈ s, g a ∈ t)
    (hb : ∀ b ∈ t, ((s.filter fun a => g a = b).card : ℝ) ≤ T)
    (w : β → ℝ) (hw : ∀ b ∈ t, 0 ≤ w b) :
    ∑ a ∈ s, w (g a) ≤ T * ∑ b ∈ t, w b := by
  rw [← sum_fiberwise_of_maps_to hg, mul_sum]
  refine sum_le_sum fun b hb' => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hb b hb') (hw b hb'))
  rw [← nsmul_eq_mul, ← sum_const]
  exact (sum_congr rfl fun a ha => congrArg w (mem_filter.mp ha).2).le

theorem card_fibres_le (g : α → β) (hg : ∀ a ∈ s, g a ∈ t)
    (hb : ∀ b ∈ t, ((s.filter fun a => g a = b).card : ℝ) ≤ T) :
    (s.card : ℝ) ≤ T * t.card := by
  simpa using sum_fibres_le g hg hb (fun _ => 1) (by intros; norm_num)

/-- Distinct positive products in one progression. -/
theorem sparse_products {h B : ℕ} (hh : 0 < h) (u : Finset ℕ)
    (hb : ∀ w ∈ u, 1 ≤ w ∧ w ≤ B)
    (hc : ∀ x ∈ u, ∀ y ∈ u, (h : ℤ) ∣ (x : ℤ) - y) :
    (u.card : ℝ) ≤ (B : ℝ) / h + 1 := by
  rcases u.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp only [card_empty, Nat.cast_zero]; positivity
  have hs : u ⊆ Hyperbola.track (h * (B / h + 1)) h x := by
    intro y hy
    obtain ⟨hl, hu⟩ := hb y hy
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨hl, hu.trans ?_⟩, hc x hx y hy⟩
    rw [mul_add, mul_one, mul_comm h]
    exact (Nat.lt_div_mul_add hh).le
  have ht := card_le_card hs
  rw [Hyperbola.exact_period hh] at ht
  refine (Nat.cast_le.mpr ht).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add_left Nat.cast_div_le _

/-- Fixing a positive product bounds the multiplicity by the ordinary divisor function. -/
theorem product_fibre {B : ℕ} (hT : Cost B T) (x y : α → ℕ)
    (hxy : ∀ i ∈ s, 1 ≤ x i ∧ 1 ≤ y i ∧ x i * y i ≤ B)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, x i = x j → y i = y j → i = j) (w : ℕ) (hw : w ≤ B) :
    ((s.filter fun i => x i * y i = w).card : ℝ) ≤ T := by
  refine le_trans ?_ (hT.tau _ hw)
  apply Nat.cast_le.mpr
  refine card_le_card_of_injOn x ?_ ?_
  · intro i hi
    obtain ⟨hmem, he⟩ := mem_filter.mp hi
    have hpair := hxy i hmem
    rw [← he]
    exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, Nat.mul_ne_zero (by omega) (by omega)⟩
  intro i hi j hj hij
  obtain ⟨hi, he⟩ := mem_filter.mp hi
  obtain ⟨hj, he'⟩ := mem_filter.mp hj
  apply hinj i hi j hj hij
  apply Nat.eq_of_mul_eq_mul_left (hxy i hi).1
  rw [he, hij, he']

theorem count_products {B h : ℕ} (hT : Cost B T) (hh : 0 < h) (x y : α → ℕ)
    (hxy : ∀ i ∈ s, 1 ≤ x i ∧ 1 ≤ y i ∧ x i * y i ≤ B)
    (hinj : ∀ i ∈ s, ∀ j ∈ s, x i = x j → y i = y j → i = j)
    (hc : ∀ i ∈ s, ∀ j ∈ s, (h : ℤ) ∣ ((x i * y i : ℕ) : ℤ) - (x j * y j : ℕ)) :
    (s.card : ℝ) ≤ T * ((B : ℝ) / h + 1) := by
  let u := s.image (fun i => x i * y i)
  have hb : ∀ w ∈ u, 1 ≤ w ∧ w ≤ B := by
    rintro w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
    obtain ⟨hl, hr, hu⟩ := hxy i hi
    exact ⟨Nat.mul_pos hl hr, hu⟩
  refine (card_fibres_le (T := T) (t := u) (fun i => x i * y i)
    (fun i hi => mem_image_of_mem _ hi)
    (fun w hw => product_fibre hT x y hxy hinj w (hb w hw).2)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hT.pos.le
  refine sparse_products hh u hb ?_
  intro w hw w' hw'
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hw
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hw'
  exact hc i hi j hj

end BeyondBox.MultiplierMoment
