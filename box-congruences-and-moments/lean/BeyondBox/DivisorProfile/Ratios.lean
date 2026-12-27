module

public import BeyondBox.DivisorProfile.LocalLaw

/-!
# The reduced-ratio bijection for divisors of a square
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Filter
open scoped Classical

namespace BeyondBox.DivisorProfile

section

def ratioPairs (n : ℕ) (h : ℝ) : Finset (ℕ × ℕ) :=
  (n.divisors ×ˢ n.divisors).filter fun p =>
    p.1 < p.2 ∧ Nat.Coprime p.1 p.2 ∧ p.1*p.2 ∣ n ∧ Real.log ((p.2:ℝ)/p.1) ≤ h

def reducePair (n d : ℕ) : ℕ × ℕ := (n / n.gcd d, d / n.gcd d)

def liftPair (n : ℕ) (p : ℕ × ℕ) : ℕ := (n/p.1)*p.2

theorem reduced_product {n d : ℕ} (hn : 0 < n) (hd : d ∣ n^2) :
    (reducePair n d).1 * (reducePair n d).2 ∣ n := by
  let g := n.gcd d
  let a := n / g
  let b := d / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left d hn
  have ha : g * a = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hb : g * b = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hab : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  have hd' : g*b ∣ g*(g*a^2) := by
    rw [hb, show g*(g*a^2) = (g*a)^2 by ring, ha]
    exact hd
  have hbg : b ∣ g := (hab.symm.pow_right 2).dvd_of_dvd_mul_right
    ((Nat.mul_dvd_mul_iff_left hg).mp hd')
  change a*b ∣ n
  rw [← ha, mul_comm a]
  exact mul_dvd_mul_right hbg _

theorem lift_reduced {n d : ℕ} (hn : 0 < n) :
    liftPair n (reducePair n d) = d := by
  have hg := Nat.gcd_pos_of_pos_left d hn
  have h := Nat.gcd_dvd_left n d
  have ha := Nat.div_pos (Nat.le_of_dvd hn h) hg
  change n / (n / n.gcd d) * (d / n.gcd d) = d
  have e : n / (n / n.gcd d) = n.gcd d :=
    Nat.mul_right_cancel ha
      ((Nat.div_mul_cancel (Nat.div_dvd_of_dvd h)).trans (Nat.mul_div_cancel' h).symm)
  rw [e, Nat.mul_div_cancel' (Nat.gcd_dvd_right n d)]

theorem reduce_lift {n a b : ℕ} (hn : 0 < n) (ha : a ∣ n) (hab : Nat.Coprime a b) :
    reducePair n (liftPair n (a,b)) = (a,b) := by
  let g := n / a
  have hg := Nat.div_pos (Nat.le_of_dvd hn ha) (Nat.pos_of_dvd_of_pos ha hn)
  have ha' : g * a = n := Nat.div_mul_cancel ha
  have he : n.gcd (g*b) = g := by
    rw [← ha', Nat.gcd_mul_left, hab.gcd_eq_one, mul_one]
  change (n / n.gcd (g*b), (g*b) / n.gcd (g*b)) = _
  rw [he, ← ha', Nat.mul_div_cancel_left a hg, Nat.mul_div_cancel_left b hg]

theorem lift_divides {n a b : ℕ} (hn : 0 < n) (hab : a*b ∣ n) :
    liftPair n (a,b) ∣ n^2 := by
  have ha := Nat.pos_of_dvd_of_pos (dvd_of_mul_right_dvd hab) hn
  obtain ⟨c, rfl⟩ := hab
  refine ⟨a^2*c, ?_⟩
  change (a*b*c)^2 = (a*b*c/a*b)*(a^2*c)
  rw [mul_assoc a b c, Nat.mul_div_cancel_left _ ha]
  ring

theorem ratio_position {n a b : ℕ} (hn : 0 < n) (ha : a ∣ n) (hb : b ∣ n)
    (X : ℝ) : divPos 2 X n (liftPair n (a,b)) = Real.log ((b:ℝ)/a) / Real.log X := by
  have ha' : (0:ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos ha hn)
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hb hn)
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have he : (↑(liftPair n (a,b)):ℝ) = (n:ℝ) * ((b:ℝ)/a) := by
    rw [← mul_div_assoc, eq_div_iff ha'.ne']
    exact_mod_cast (show liftPair n (a,b) * a = n*b by
      change n/a*b*a = n*b
      rw [mul_right_comm, Nat.div_mul_cancel ha])
  unfold divPos
  rw [he, Real.log_mul hn'.ne' (by positivity)]
  push_cast
  ring

theorem ratio_test {n a b : ℕ} (hn : 0 < n) (ha : a ∣ n) (hb : b ∣ n)
    {X : ℝ} (hX : 1 < X) (h : ℝ) :
    divPos 2 X n (liftPair n (a,b)) ∈ Set.Ioc 0 (h / Real.log X) ↔
      a < b ∧ Real.log ((b:ℝ)/a) ≤ h := by
  have ha' : (0:ℝ) < a := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos ha hn)
  have hb' : (0:ℝ) < b := Nat.cast_pos.mpr (Nat.pos_of_dvd_of_pos hb hn)
  have hl := Real.log_pos hX
  rw [ratio_position hn ha hb, Set.mem_Ioc, div_le_div_iff_of_pos_right hl,
    lt_div_iff₀ hl, zero_mul, Real.log_pos_iff (by positivity), one_lt_div ha']
  norm_cast

theorem ratio_count_eq {n : ℕ} (hn : 0 < n) {X : ℝ} (hX : 1 < X) (h : ℝ) :
    (ratioPairs n h).card = countDiv 2 X n (Set.Ioc 0 (h / Real.log X)) := by
  unfold countDiv ratioPairs
  have hmem (d : ℕ) (s : Set ℝ) :
      d ∈ (n^2).divisors.filter (fun y => divPos 2 X n y ∈ s) ↔
        d ∈ (n^2).divisors ∧ divPos 2 X n d ∈ s := mem_filter
  refine card_bij' (fun p _ => liftPair n p) (fun d _ => reducePair n d) ?_ ?_ ?_ ?_
  · rintro ⟨a,b⟩ hp
    obtain ⟨_, hab, _, hd, hl⟩ := mem_filter.mp hp
    exact (hmem _ _).mpr ⟨Nat.mem_divisors.mpr ⟨lift_divides hn hd, by positivity⟩,
      (ratio_test hn (dvd_of_mul_right_dvd hd) (dvd_of_mul_left_dvd hd) hX h).mpr ⟨hab,hl⟩⟩
  · intro d hd
    obtain ⟨hd', hx⟩ := (hmem _ _).mp hd
    have hab := reduced_product hn (Nat.mem_divisors.mp hd').1
    have ha := dvd_of_mul_right_dvd hab
    have hb := dvd_of_mul_left_dvd hab
    have hp := (ratio_test hn ha hb hX h).mp (by
      rw [Prod.mk.eta, lift_reduced hn]; exact hx)
    exact mem_filter.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha,hn.ne'⟩,
      Nat.mem_divisors.mpr ⟨hb,hn.ne'⟩⟩, hp.1,
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left d hn), hab, hp.2⟩
  · rintro ⟨a,b⟩ hp
    obtain ⟨_, _, hc, hd, _⟩ := mem_filter.mp hp
    exact reduce_lift hn (dvd_of_mul_right_dvd hd) hc
  · exact fun _ _ => lift_reduced hn

end

/-! ## The distribution of close divisor ratios -/

section

def ratioStatistic (δ X : ℝ) (n : ℕ) :=
  Real.log X / (scale δ X * (n^2).divisors.card) * (ratioPairs n (scale δ X)).card

theorem WindowApprox.ratio_estimate {n : ℕ} {X δ ε : ℝ} {f : ℝ → ℝ}
    (h : WindowApprox 2 X n (scale (1+δ) X) ε f) (hX : 1 < X) (hn : 0 < n) :
    |ratioStatistic δ X n - f 0| ≤ ε := by
  have h₀ := h 0 _ measurableSet_Ioc Set.Ioo_subset_Ioc_self Set.Ioc_subset_Icc_self
  rw [zero_add, scale_delta δ hX, ← ratio_count_eq hn hX] at h₀
  have ht : (0:ℝ) < (n^2).divisors.card := Nat.cast_pos.mpr (tau_pos 2 hn)
  have hl := Real.log_pos hX
  have hs := scale_pos δ hX
  have he : ratioStatistic δ X n = (↑(ratioPairs n (scale δ X)).card : ℝ) /
      (n^2).divisors.card / (scale δ X / Real.log X) := by
    unfold ratioStatistic
    field_simp
  rw [he]
  exact h₀

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n : ℝ → Ω → ℕ} {f : Ω → ℝ → ℝ} {δ : ℝ}

theorem LocalLaw.ratio_in_probability (hl : LocalLaw μ n 2 δ f) (hu : UniformInteger μ n) :
    InProb μ (fun X ω => ratioStatistic δ X (n X ω)) (fun ω => f ω 0) := by
  intro ε hε η hη
  filter_upwards [hu, hl ε hε η hη, eventually_gt_atTop (1:ℝ)] with X huX hlX hX
  refine (hlX.and_ae huX.2.1).mono ?_
  exact fun _ h => h.1.ratio_estimate hX (Finset.mem_Icc.mp h.2).1

theorem LocalLaw.ratio_distribution (hl : LocalLaw μ n 2 δ f) (hu : UniformInteger μ n) :
    LawLimit μ (fun X ω => ratioStatistic δ X (n X ω))
      (fun x => μ.real {ω | f ω 0 ≤ x}) :=
  (hl.ratio_in_probability hu).lawLimit

end

end BeyondBox.DivisorProfile
