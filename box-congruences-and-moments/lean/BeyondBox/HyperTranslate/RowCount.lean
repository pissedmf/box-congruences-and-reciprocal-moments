module

public import BeyondBox.HyperTranslate.Critical
public import BeyondBox.HyperTranslate.Counting

/-!
# Exact decomposition by the gcd of the first coordinate
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Size (segmentN segment_card)
open Pairs.Hyperbola

variable {a : ℤ} {q x y U H K g : ℕ}

def entry (a : ℤ) (q H K y u : ℕ) : ℝ :=
  ∑ r ∈ segmentN K, ∑ v ∈ segmentN H,
    if Pairs.Hyperbola.congr a r q (u,y+v) then (1:ℝ) else 0

theorem rect_entries (a : ℤ) (q x y U H K : ℕ) :
    rectSum a q U H K x y = ∑ u ∈ Ioc x (x+U), entry a q H K y u := by
  unfold rectSum count box domain
  simp only [← sum_boole, sum_product, strip_shift, sum_image (add_right_injective y).injOn]
  rw [sum_comm]
  have hs : (segmentN U).image (x+·) = Ioc x (x+U) := by
    rw [← strip_shift, strip, ← Nat.cast_add, Nat.floor_natCast, Nat.floor_natCast]
  rw [hs]
  rfl

theorem entries_by_gcd (hq : 0 < q) (x U : ℕ) (f : ℕ → ℝ) :
    (∑ u ∈ Ioc x (x+U), f u) =
      ∑ g ∈ q.divisors, ∑ w ∈ unitsIn (q/g) x U g, f (g*w) := by
  have ht : ∀ u ∈ Ioc x (x+U), q.gcd u ∈ q.divisors :=
    fun u _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hq.ne'⟩
  rw [← sum_fiberwise_of_maps_to ht]
  refine sum_congr rfl fun g hg => ?_
  have hp := Nat.pos_of_mem_divisors hg
  have hd := Nat.dvd_of_mem_divisors hg
  have hs (w : ℕ) : w ∈ Ioc (x/g) ((x+U)/g) ↔ g*w ∈ Ioc x (x+U) := by
    rw [mem_Ioc, mem_Ioc, Nat.div_lt_iff_lt_mul hp, Nat.le_div_iff_mul_le hp, mul_comm w]
  symm
  refine sum_bij (fun w _ => g*w) ?_ (fun _ _ _ _ h => Nat.mul_left_cancel hp h) ?_
    (fun _ _ => rfl)
  · intro w hw
    obtain ⟨hw', hc⟩ := mem_filter.mp hw
    refine mem_filter.mpr ⟨(hs w).mp hw', ?_⟩
    have hm := Nat.gcd_mul_left g (q/g) w
    rw [Nat.mul_div_cancel' hd, hc.symm.gcd_eq_one, mul_one] at hm
    exact hm
  · intro u hu
    obtain ⟨hu', He⟩ := mem_filter.mp hu
    have he : g ∣ u := He ▸ Nat.gcd_dvd_right q u
    have hc : (u/g).Coprime (q/g) := by
      rw [← He]
      exact (Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left u hq)).symm
    exact ⟨u/g, mem_filter.mpr ⟨(hs _).mpr (by rwa [Nat.mul_div_cancel' he]), hc⟩,
      Nat.mul_div_cancel' he⟩

theorem entry_filter (a : ℤ) (q H K y u : ℕ) (g : ℕ) (hg : g ∣ q) (hu : g ∣ u) :
    entry a q H K y u = ∑ r ∈ segmentN K with g ∣ r, ∑ v ∈ segmentN H,
      if Pairs.Hyperbola.congr a r q (u,y+v) then (1:ℝ) else 0 := by
  rw [entry]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro r hr hnr
  refine sum_eq_zero fun v _ => ite_eq_right ?_
  intro hc
  have hd : (q.gcd u:ℤ) ∣ r := required hc
  have hd' : q.gcd u ∣ r := by exact_mod_cast hd
  exact hnr (mem_filter.mpr ⟨hr, (Nat.dvd_gcd hg hu).trans hd'⟩)

theorem sum_multiples {M : Type*} [AddCommMonoid M] (hg : 0 < g) (K : ℕ) (f : ℕ → M) :
    (∑ r ∈ segmentN K with g ∣ r, f r) = ∑ r ∈ segmentN (K/g), f (g*r) := by
  symm
  refine sum_bij (fun r _ => g*r) ?_ (fun _ _ _ _ h => Nat.mul_left_cancel hg h) ?_
    (fun _ _ => rfl)
  · intro r hr
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hr
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hg h₁,?_⟩, dvd_mul_right _ _⟩
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le hg).mp h₂
  · intro r hr
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hr
    obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp h₁
    exact ⟨r/g, mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr₁ h₂) hg,
      Nat.div_le_div_right hr₂⟩, Nat.mul_div_cancel' h₂⟩

def rowGroups (q K : ℕ) := q.divisors.filter (· ≤ K)

theorem rect_groups (hq : 0 < q) (a : ℤ) (x y U H K : ℕ) :
    rectSum a q U H K x y =
      ∑ g ∈ rowGroups q K, ∑ w ∈ unitsIn (q/g) x U g, entry a q H K y (g*w) := by
  rw [rect_entries, entries_by_gcd hq]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro g hg hng
  have hd := Nat.dvd_of_mem_divisors hg
  refine sum_eq_zero fun w _ => ?_
  rw [entry_filter a _ _ _ _ _ g hd (dvd_mul_right _ _)]
  refine sum_eq_zero fun r hr => ?_
  obtain ⟨hr', hdr⟩ := mem_filter.mp hr
  obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp hr'
  exact (hng (mem_filter.mpr ⟨hg, (Nat.le_of_dvd hr₁ hdr).trans hr₂⟩)).elim

end BeyondBox.HyperTranslate
