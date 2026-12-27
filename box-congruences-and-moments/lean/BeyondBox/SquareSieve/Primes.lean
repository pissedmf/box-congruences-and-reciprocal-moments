module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.GCD.Basic

/-!
# Three dyadic progression primes and their products
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open scoped Topology

/-- The progression is fixed throughout the construction. -/
def progression (X : ℝ) : Finset ℕ :=
  (range (⌊X⌋₊ + 1)).filter (fun p => p.Prime ∧ p % 15 = 2)

/-- The fixed-progression prime number theorem for 2 mod 15. -/
def PNT15 : Prop :=
  Tendsto (fun X : ℝ => ((progression X).card : ℝ) * Real.log X / X)
    atTop (𝓝 (1 / 8))

def BoxPrime (H α : ℝ) (p : ℕ) : Prop :=
  p.Prime ∧ p % 15 = 2 ∧ H ^ α ≤ p ∧ (p : ℝ) ≤ 2 * H ^ α

def Qrange (H κ : ℝ) (q : ℕ) : Prop :=
  ∃ a b c : ℕ, BoxPrime H (7 / 16) a ∧ BoxPrime H (3 / 8) b ∧
    BoxPrime H (κ - 13 / 16) c ∧ q = a * b * c

theorem mem_progression {X : ℝ} (hX : 0 ≤ X) {p : ℕ} :
    p ∈ progression X ↔ (p : ℝ) ≤ X ∧ p.Prime ∧ p % 15 = 2 := by
  simp only [progression, mem_filter, mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hX]

theorem PNT15.dyadic (pnt : PNT15) :
    ∀ᶠ X : ℝ in atTop, ∃ s : Finset ℕ,
      (∀ p ∈ s, p.Prime ∧ p % 15 = 2 ∧ X ≤ p ∧ (p : ℝ) ≤ 2 * X) ∧
      X / (64 * Real.log X) ≤ s.card := by
  have hu := pnt.eventually (gt_mem_nhds (show (1 : ℝ) / 8 < 9 / 64 by norm_num))
  have hl := pnt.eventually (lt_mem_nhds (show (7 : ℝ) / 64 < 1 / 8 by norm_num))
  have ht : Tendsto (fun X : ℝ => 2 * X) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop
    (3 * Real.log 2), hu, ht.eventually hl] with X hx hx' hu' hl'
  have hp : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos hx
  have h2 : 0 < 2 * X := by positivity
  let s := progression (2 * X) \ progression X
  refine ⟨s, ?_, ?_⟩
  · intro p hmem
    obtain ⟨hp1, hp2⟩ := mem_sdiff.mp hmem
    obtain ⟨hp3, hp4, hp5⟩ := (mem_progression h2.le).mp hp1
    exact ⟨hp4, hp5, le_of_not_ge fun h =>
      hp2 ((mem_progression hp.le).mpr ⟨h, hp4, hp5⟩), hp3⟩
  · have hc : ((progression (2 * X)).card : ℝ) ≤ s.card + ((progression X).card : ℝ) := by
      have hsub : progression (2 * X) ⊆ s ∪ progression X := by
        intro p h
        by_cases hp' : p ∈ progression X
        · exact mem_union_right _ hp'
        · exact mem_union_left _ (mem_sdiff.mpr ⟨h, hp'⟩)
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    have hu'' : ((progression X).card : ℝ) * Real.log X < 9 / 64 * X :=
      (div_lt_iff₀ hp).mp hu'
    have hl'' : 7 / 64 * (2 * X) < ((progression (2 * X)).card : ℝ) * Real.log (2 * X) :=
      (lt_div_iff₀ h2).mp hl'
    have hlog' : Real.log (2 * X) ≤ (4 / 3) * Real.log X := by
      rw [Real.log_mul (by norm_num) hp.ne']
      linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hlog'
      (Nat.cast_nonneg (α := ℝ) (progression (2 * X)).card),
      mul_le_mul_of_nonneg_right hc hlog.le]

theorem PNT15.box (pnt : PNT15) {α : ℝ} (hα : 0 < α) (ha : α ≤ 1) :
    ∀ᶠ H : ℝ in atTop, ∃ s : Finset ℕ, (∀ p ∈ s, BoxPrime H α p) ∧
      H ^ α / (64 * Real.log H) ≤ s.card := by
  filter_upwards [(tendsto_rpow_atTop hα).eventually pnt.dyadic,
    eventually_gt_atTop (1 : ℝ)] with H hs hh
  have hlog := Real.log_pos hh
  obtain ⟨s, hs, hc⟩ := hs
  refine ⟨s, hs, le_trans ?_ hc⟩
  rw [Real.log_rpow (by linarith : 0 < H)]
  have hp : 0 < H := by linarith
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hlog.le ha) (by norm_num))

end BeyondBox.SquareSieve

open Filter Finset
open scoped Classical

namespace BeyondBox.SquareSieve

theorem separate_scales {a b : ℝ} (h : a < b) :
    ∀ᶠ H : ℝ in atTop, 2 * H ^ a < H ^ b := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h)).eventually_gt_atTop 2,
    eventually_gt_atTop (0 : ℝ)] with H hH hp
  rw [Real.rpow_sub hp] at hH
  exact (lt_div_iff₀ (by positivity)).mp hH

def Separated (H κ : ℝ) : Prop :=
  2 * H ^ (3 / 8 : ℝ) < H ^ (7 / 16 : ℝ) ∧
  2 * H ^ (7 / 16 : ℝ) < H ^ (κ - 13 / 16)

theorem separated {κ : ℝ} (h : 5 / 4 < κ) :
    ∀ᶠ H : ℝ in atTop, Separated H κ :=
  (separate_scales (show (3 / 8 : ℝ) < 7 / 16 by norm_num)).and
    (separate_scales (show (7 / 16 : ℝ) < κ - 13 / 16 by linarith))

theorem Separated.order {H κ : ℝ} (h : Separated H κ) {a b c : ℕ}
    (ha : BoxPrime H (7 / 16) a) (hb : BoxPrime H (3 / 8) b)
    (hc : BoxPrime H (κ - 13 / 16) c) : b < a ∧ a < c := by
  constructor
  · exact_mod_cast hb.2.2.2.trans_lt (h.1.trans_le ha.2.2.1)
  · exact_mod_cast ha.2.2.2.trans_lt (h.2.trans_le hc.2.2.1)

theorem scale_product {H : ℝ} (h : 0 < H) (κ : ℝ) :
    H ^ (7 / 16 : ℝ) * H ^ (3 / 8 : ℝ) * H ^ (κ - 13 / 16) = H ^ κ := by
  rw [← Real.rpow_add h, ← Real.rpow_add h]
  congr 1
  ring

theorem Qrange.bounds {H κ : ℝ} {q : ℕ} (hq : Qrange H κ q) (h : 0 < H) :
    H ^ κ ≤ q ∧ (q : ℝ) ≤ 8 * H ^ κ := by
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := hq
  push_cast
  rw [← scale_product h κ]
  constructor
  · exact mul_le_mul (mul_le_mul ha.2.2.1 hb.2.2.1 (by positivity) (by positivity))
      hc.2.2.1 (by positivity) (by positivity)
  · calc
      _ ≤ 2 * H ^ (7 / 16 : ℝ) * (2 * H ^ (3 / 8 : ℝ)) *
          (2 * H ^ (κ - 13 / 16)) :=
        mul_le_mul (mul_le_mul ha.2.2.2 hb.2.2.2 (by positivity) (by positivity))
          hc.2.2.2 (by positivity) (by positivity)
      _ = _ := by ring

theorem Qrange.squarefree {H κ : ℝ} {q : ℕ} (hq : Qrange H κ q) (h : Separated H κ) :
    Squarefree q := by
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := hq
  obtain ⟨hba, hac⟩ := h.order ha hb hc
  rw [Nat.squarefree_mul_iff, Nat.squarefree_mul_iff, Nat.coprime_mul_iff_left]
  exact ⟨⟨(Nat.coprime_primes ha.1 hc.1).mpr hac.ne,
    (Nat.coprime_primes hb.1 hc.1).mpr (hba.trans hac).ne⟩,
    ⟨(Nat.coprime_primes ha.1 hb.1).mpr hba.ne', (Nat.prime_iff.mp ha.1).squarefree,
      (Nat.prime_iff.mp hb.1).squarefree⟩, (Nat.prime_iff.mp hc.1).squarefree⟩

private theorem prime_eq_one_of_three {p a b c : ℕ} (hp : p.Prime)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) (hd : p ∣ a * b * c) :
    p = a ∨ p = b ∨ p = c := by
  rw [hp.dvd_mul, hp.dvd_mul, Nat.prime_dvd_prime_iff_eq hp ha,
    Nat.prime_dvd_prime_iff_eq hp hb, Nat.prime_dvd_prime_iff_eq hp hc, or_assoc] at hd
  exact hd

theorem Qrange.rough {H κ : ℝ} {q : ℕ} (hq : Qrange H κ q) (h : Separated H κ)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ q) : H ^ (3 / 8 : ℝ) ≤ p := by
  obtain ⟨a, b, c, ha, hb, hc, rfl⟩ := hq
  obtain ⟨hba, hac⟩ := h.order ha hb hc
  refine hb.2.2.1.trans ?_
  rcases prime_eq_one_of_three hp ha.1 hb.1 hc.1 hd with rfl | rfl | rfl
  · exact_mod_cast hba.le
  · exact le_rfl
  · exact_mod_cast (hba.trans hac).le

theorem product_unique {H κ : ℝ} (h : Separated H κ) {a b c x y z : ℕ}
    (ha : BoxPrime H (7 / 16) a) (hb : BoxPrime H (3 / 8) b)
    (hc : BoxPrime H (κ - 13 / 16) c) (hx : BoxPrime H (7 / 16) x)
    (hy : BoxPrime H (3 / 8) y) (hz : BoxPrime H (κ - 13 / 16) z)
    (he : a * b * c = x * y * z) : (a,b,c) = (x,y,z) := by
  have h1 := prime_eq_one_of_three ha.1 hx.1 hy.1 hz.1
    (show a ∣ x * y * z by rw [← he]; exact dvd_mul_of_dvd_left (dvd_mul_right a b) c)
  have h2 := prime_eq_one_of_three hb.1 hx.1 hy.1 hz.1
    (show b ∣ x * y * z by rw [← he]; exact dvd_mul_of_dvd_left (dvd_mul_left b a) c)
  have hax := h1.resolve_right (not_or.mpr
    ⟨(h.order ha hy hc).1.ne', (h.order ha hb hz).2.ne⟩)
  have hby := (h2.resolve_left (h.order hx hb hc).1.ne).resolve_right
    ((h.order hx hb hz).1.trans (h.order hx hb hz).2).ne
  subst x
  subst y
  have hcz := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha.1.pos hb.1.pos) he
  rw [hcz]

end BeyondBox.SquareSieve

open Filter Finset
open scoped Classical

namespace BeyondBox.SquareSieve

theorem PNT15.products (pnt : PNT15) {κ : ℝ} (hk : 5 / 4 < κ) (hk' : κ < 25 / 16) :
    ∀ᶠ H : ℝ in atTop, ∃ Q : Finset ℕ, (∀ q ∈ Q, Qrange H κ q) ∧
      H ^ κ / (64 ^ 3 * Real.log H ^ 3) ≤ Q.card := by
  filter_upwards [pnt.box (show (0 : ℝ) < 7 / 16 by norm_num) (by norm_num),
    pnt.box (show (0 : ℝ) < 3 / 8 by norm_num) (by norm_num),
    pnt.box (show 0 < κ - 13 / 16 by linarith) (by linarith),
    separated hk, eventually_gt_atTop (1 : ℝ)] with H hA hB hC hsep hH
  have hp : 0 < H := by linarith
  have hl := Real.log_pos hH
  obtain ⟨A, hA, ha⟩ := hA
  obtain ⟨B, hB, hb⟩ := hB
  obtain ⟨C, hC, hc⟩ := hC
  let f (t : ℕ × ℕ × ℕ) := t.1 * t.2.1 * t.2.2
  have inj : Set.InjOn f ↑(A ×ˢ B ×ˢ C) := by
    rintro ⟨a,b,c⟩ h ⟨x,y,z⟩ h' he
    obtain ⟨ha', hbc⟩ := mem_product.mp h
    obtain ⟨hb', hc'⟩ := mem_product.mp hbc
    obtain ⟨hx', hyz⟩ := mem_product.mp h'
    obtain ⟨hy', hz'⟩ := mem_product.mp hyz
    exact product_unique hsep (hA a ha') (hB b hb') (hC c hc')
      (hA x hx') (hB y hy') (hC z hz') he
  refine ⟨(A ×ˢ B ×ˢ C).image f, ?_, ?_⟩
  · intro q hq
    obtain ⟨⟨a,b,c⟩, habc, rfl⟩ := mem_image.mp hq
    obtain ⟨ha', hbc⟩ := mem_product.mp habc
    obtain ⟨hb', hc'⟩ := mem_product.mp hbc
    exact ⟨a,b,c,hA a ha',hB b hb',hC c hc',rfl⟩
  · rw [card_image_of_injOn inj, card_product, card_product, Nat.cast_mul, Nat.cast_mul]
    calc
      _ = H ^ (7 / 16 : ℝ) / (64 * Real.log H) *
            (H ^ (3 / 8 : ℝ) / (64 * Real.log H) * (H ^ (κ - 13 / 16) / (64 * Real.log H))) := by
        rw [← scale_product hp κ]
        ring
      _ ≤ _ := by gcongr

theorem Qrange.coprime {H κ : ℝ} {m q : ℕ} (hq : Qrange H κ q) (h : Separated H κ)
    (hm : 0 < m) (hu : (m : ℝ) < H ^ (3 / 8 : ℝ)) : m.Coprime q := by
  by_contra hfail
  obtain ⟨p, hp, hpm, hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hfail
  have hle : (p : ℝ) ≤ m := by exact_mod_cast Nat.le_of_dvd hm hpm
  exact not_lt_of_ge ((hq.rough h hp hpq).trans hle) hu

end BeyondBox.SquareSieve
