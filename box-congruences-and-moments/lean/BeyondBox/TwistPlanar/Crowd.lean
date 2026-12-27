module

public import BeyondBox.TwistFrames.Basic
public import BeyondBox.TwistDirections.Spacing

/-!
# Primitive directions in a single congruence class
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.TwistFrames BeyondBox.TwistDirections
open scoped Classical

namespace BeyondBox.TwistPlanar

private def orient (b : Bool) (v : Vec) : Vec := if b then v.swap else v

private def half (s : Bool) (a : ℤ) := if s then 0 < a else a < 0

private def chart (j : Bool × Bool) (v : Vec) : Prop :=
  |(orient j.1 v).2| ≤ |(orient j.1 v).1| ∧ half j.2 (orient j.1 v).1

private theorem exists_chart {v : Vec} (hp : VPrim v) : ∃ j, chart j v := by
  have hne : v.1 = 0 → v.2 = 0 → False := by
    intro h k
    simp [VPrim, h, k] at hp
  rcases le_total |v.2| |v.1| with h | h
  · by_cases hx : 0 < v.1
    · exact ⟨(false,true), h, hx⟩
    have hz : v.1 ≠ 0 := by
      intro h₁
      rw [h₁, abs_zero] at h
      exact hne h₁ (abs_nonpos_iff.mp h)
    exact ⟨(false,false), h, show v.1 < 0 by omega⟩
  by_cases hx : 0 < v.2
  · exact ⟨(true,true), h, hx⟩
  have hz : v.2 ≠ 0 := by
    intro h₂
    rw [h₂, abs_zero] at h
    exact hne (abs_nonpos_iff.mp h) h₂
  exact ⟨(true,false), h, show v.2 < 0 by omega⟩

private theorem half_ne {s : Bool} {x : ℤ} (hx : half s x) : x ≠ 0 := by
  unfold half at hx
  split at hx <;> omega

private theorem nonparallel {v w : Vec} {s : Bool} (hv : VPrim v) (hw : VPrim w)
    (hv' : half s v.1) (hw' : half s w.1) (hne : v ≠ w) : cross v w ≠ 0 := by
  intro hz
  unfold cross at hz
  have he := sub_eq_zero.mp hz
  have hn := congrArg Int.natAbs he
  rw [Int.natAbs_mul, Int.natAbs_mul] at hn
  have eqabs : v.1.natAbs = w.1.natAbs := by
    apply Nat.dvd_antisymm
    · apply Nat.Coprime.dvd_of_dvd_mul_right hv
      rw [← hn]
      exact dvd_mul_right _ _
    · apply Nat.Coprime.dvd_of_dvd_mul_right hw
      rw [hn]
      exact dvd_mul_right _ _
  have hx : v.1 = w.1 := by
    cases s <;> simp only [half, ite_false, ite_true, Bool.false_eq_true] at hv' hw' <;> omega
  apply hne
  refine Prod.ext hx ?_
  apply mul_left_cancel₀ (half_ne hv')
  rw [← hx] at he
  exact he.symm

private theorem chart_bound (j : Bool × Bool) {q : ℕ} {Y : ℝ}
    (hq : 0 < q) (hY : 0 < Y) (S : Finset Vec)
    (hs : ∀ v ∈ S, VPrim v ∧ H v ≤ Y ∧ chart j v)
    (hc : ∀ v ∈ S, ∀ w ∈ S, (q:ℤ)^2 ∣ cross v w) :
    (S.card:ℝ) ≤ 1 + 2 * Y^2 / (q:ℝ)^2 := by
  let f := orient j.1
  have hd (v) (hv : v ∈ S) : (f v).1 ≠ 0 := half_ne (hs v hv).2.2.2
  have hy (v) (hv : v ∈ S) : |((f v).1:ℝ)| ≤ Y := by
    have h := max_le_iff.mp (hs v hv).2.1
    unfold f orient
    split
    · exact h.2
    · exact h.1
  have hp (v) (hv : v ∈ S) : VPrim (f v) := by
    unfold f orient
    split
    · exact Nat.Coprime.symm (hs v hv).1
    · exact (hs v hv).1
  have hinj : Function.Injective f := by
    unfold f orient
    intro v w h
    split at h
    · exact Prod.swap_injective h
    · exact h
  have hi (v) (hv : v ∈ S) : TwistDirections.slope (f v) ∈ Set.Icc (-1:ℝ) 1 := by
    have h : |((f v).2:ℝ)| ≤ |((f v).1:ℝ)| := by exact_mod_cast (hs v hv).2.2.1
    apply abs_le.mp
    unfold TwistDirections.slope
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr (by exact_mod_cast hd v hv))).mpr h
  have hg (v) (hv : v ∈ S) (w) (hw : w ∈ S) (hne : v ≠ w) :
      (q:ℝ)^2 / Y^2 ≤ |TwistDirections.slope (f v) - TwistDirections.slope (f w)| := by
    have hdet := nonparallel (hp v hv) (hp w hw) (hs v hv).2.2.2 (hs w hw).2.2.2
      (fun h => hne (hinj h))
    have hdiv : (q:ℤ)^2 ∣ cross (f v) (f w) := by
      unfold f orient
      split
      · rw [show cross v.swap w.swap = -cross v w by simp [cross]; ring]
        exact dvd_neg.mpr (hc v hv w hw)
      exact hc v hv w hw
    have hh : (q:ℝ)^2 ≤ |(cross (f v) (f w):ℝ)| := by
      have hdv : (q:ℤ)^2 ∣ |cross (f v) (f w)| := by
        rcases le_total 0 (cross (f v) (f w)) with h | h
        · rwa [abs_of_nonneg h]
        rw [abs_of_nonpos h]
        exact dvd_neg.mpr hdiv
      exact_mod_cast Int.le_of_dvd (abs_pos.mpr hdet) hdv
    have he : (cross (f v) (f w):ℝ) =
        (TwistDirections.slope (f w) - TwistDirections.slope (f v)) * (((f v).1:ℝ)*(f w).1) := by
      have hv0 : ((f v).1:ℝ) ≠ 0 := by exact_mod_cast hd v hv
      have hw0 : ((f w).1:ℝ) ≠ 0 := by exact_mod_cast hd w hw
      unfold TwistDirections.slope cross
      push_cast
      field_simp
    rw [he, abs_mul, abs_mul, abs_sub_comm] at hh
    rw [div_le_iff₀ (by positivity : 0 < Y^2), sq Y]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul (hy v hv) (hy w hw) (abs_nonneg _) hY.le) (abs_nonneg _))
  refine (separated_in_interval S (fun v => TwistDirections.slope (f v)) (by norm_num : (-1:ℝ) ≤ 1)
    (by positivity : 0 < (q:ℝ)^2 / Y^2) hi hg).trans_eq ?_
  field_simp
  ring

/-- Two coordinate charts and two possible signs cover all primitive vectors. -/
theorem single_class {q : ℕ} {Y : ℝ} (hq : 0 < q) (hY : 0 < Y) (S : Finset Vec)
    (hs : ∀ v ∈ S, VPrim v ∧ H v ≤ Y)
    (hc : ∀ v ∈ S, ∀ w ∈ S, (q:ℤ)^2 ∣ cross v w) :
    (S.card:ℝ) ≤ 8 * (1 + Y^2 / (q:ℝ)^2) := by
  let C (j : Bool × Bool) := S.filter (chart j)
  have hsub : S ⊆ univ.biUnion C := by
    intro v hv
    obtain ⟨j, hj⟩ := exists_chart (hs v hv).1
    exact mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨hv, hj⟩⟩
  have hh : (S.card:ℝ) ≤ ∑ j, ((C j).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have h (j) : ((C j).card:ℝ) ≤ 1 + 2 * Y^2 / (q:ℝ)^2 := by
    apply chart_bound j hq hY
    · intro v hv
      obtain ⟨hv,hj⟩ := mem_filter.mp hv
      exact ⟨(hs v hv).1, (hs v hv).2, hj⟩
    exact fun v hv w hw => hc v (mem_filter.mp hv).1 w (mem_filter.mp hw).1
  refine (hh.trans (sum_le_sum fun j _ => h j)).trans ?_
  simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  simp only [div_eq_mul_inv]
  linarith

/-- The single-square crowd estimate before accounting for repeated tags. -/
theorem crowd (A B : ℤ) (hspec : ∀ {v : Vec} {u : ℕ}, VPrim v → 0 < u →
    u^2 ∣ (Q A B v).natAbs → IsRoot A B u (tag A B u v) ∧ Span u (tag A B u v) v)
    (hcross : ∀ {u : ℕ} {r : Root} {v w : Vec}, IsRoot A B u r →
      Span u r v → Span u r w → (u:ℤ)^2 ∣ cross v w)
    (q : ℕ) (hq : 0 < q) (Y : ℝ) (hY : 0 < Y) (S : Finset Vec)
    (hs : ∀ v ∈ S, VPrim v ∧ H v ≤ Y ∧ q^2 ∣ (Q A B v).natAbs) :
    (S.card:ℝ) ≤ 8 * ((rootSet A B q).card:ℝ) * (1 + Y^2 / (q:ℝ)^2) := by
  let C (r : Root) := S.filter (Span q r)
  have hsub : S ⊆ (rootSet A B q).biUnion C := by
    intro v hv
    have hh := hspec (hs v hv).1 hq (hs v hv).2.2
    exact mem_biUnion.mpr ⟨_, root_mem.mpr hh.1, mem_filter.mpr ⟨hv, hh.2⟩⟩
  have hh : (S.card:ℝ) ≤ ∑ r ∈ rootSet A B q, ((C r).card:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans card_biUnion_le
  have h (r) (hr : r ∈ rootSet A B q) :
      ((C r).card:ℝ) ≤ 8 * (1 + Y^2 / (q:ℝ)^2) := by
    apply single_class hq hY
    · intro v hv
      have hv' := hs v (mem_filter.mp hv).1
      exact ⟨hv'.1, hv'.2.1⟩
    exact fun _ hv _ hw => hcross (root_mem.mp hr) (mem_filter.mp hv).2 (mem_filter.mp hw).2
  refine (hh.trans (sum_le_sum h)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]
  ring

end BeyondBox.TwistPlanar
