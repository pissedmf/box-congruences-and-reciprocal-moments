module

public import BeyondBox.Icosahedron.Critical
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Six simple critical points, grouped into the three branch fibres
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.Icosahedron

variable {K : Type*} [Field K]

def points (u : K) := (WPoly u).roots.toFinset
def values (u : K) := (FPoly u).roots.toFinset
def fibre (u v : K) := (points u).filter fun x => criticalValue u x = v

theorem fibre_iff (u v x : K) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hAB : A₀ u * B₀ u ≠ 0) :
    x ∈ fibre u v ↔ (fPoly u v).rootMultiplicity x = 2 := by
  have hn : WPoly u ≠ 0 := by
    intro e
    have h := WPoly_deg u h3
    rw [e, natDegree_zero] at h
    contradiction
  simp only [fibre, points, mem_filter, Multiset.mem_toFinset, mem_roots hn, IsRoot]
  constructor
  · rintro ⟨hx, rfl⟩
    exact critical_double u x h2 h3 hAB hx
  · intro h
    exact multiple_critical u v x (mul_ne_zero_iff.mp hAB).2 (by omega)

private theorem fibre_le_two (u v : K) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hAB : A₀ u * B₀ u ≠ 0) : (fibre u v).card ≤ 2 := by
  let r := (fPoly u v).roots
  have he (x : K) (hx : x ∈ fibre u v) : r.count x = 2 := by
    rw [show r = (fPoly u v).roots from rfl, count_roots]
    exact (fibre_iff u v x h2 h3 hAB).mp hx
  have hsub : fibre u v ⊆ r.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, ← Multiset.count_pos, he x hx]
    decide
  have h : (fibre u v).card * 2 ≤ 5 := calc
    _ = ∑ _ ∈ fibre u v, 2 := by simp
    _ = ∑ x ∈ fibre u v, r.count x := sum_congr rfl fun x hx => (he x hx).symm
    _ ≤ ∑ x ∈ r.toFinset, r.count x := sum_le_sum_of_subset hsub
    _ = r.card := Multiset.toFinset_sum_count_eq r
    _ ≤ 5 := (card_roots' _).trans (fPoly_deg u v).le
  omega

/-- The branch polynomial need not be assumed to split. It already has
all three distinct roots over any field splitting the critical sextic. -/
theorem critical_configuration (u : K) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hAB : A₀ u * B₀ u ≠ 0) (hs : (WPoly u).Splits) :
    (points u).card = 6 ∧ (values u).card = 3 ∧
      ∀ v ∈ values u, (fibre u v).card = 2 := by
  have hp : (points u).card = 6 := by
    rw [points, Multiset.toFinset_card_of_nodup (nodup_roots (separable_W u h2 h3 hAB)),
      ← hs.natDegree_eq_card_roots, WPoly_deg u h3]
  have hv : (values u).card ≤ 3 := (Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans (FPoly_deg u h3).le)
  have hne : FPoly u ≠ 0 := by
    intro e
    have h := FPoly_deg u h3
    rw [e, natDegree_zero] at h
    contradiction
  have hmaps : Set.MapsTo (criticalValue u) (↑(points u)) (↑(values u)) := by
    intro x hx
    have hx₀ : (WPoly u).eval x = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.mp hx)
    rw [values, mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_FPoly]
    exact critical_branch u x h3 (mul_ne_zero_iff.mp hAB).2 hx₀
  have hsum : (∑ v ∈ values u, (fibre u v).card) = 6 :=
    (card_eq_sum_card_fiberwise hmaps).symm.trans hp
  have hle (v : K) (_ : v ∈ values u) := fibre_le_two u v h2 h3 hAB
  have hbound : (∑ v ∈ values u, (fibre u v).card) ≤ ∑ _ ∈ values u, 2 :=
    sum_le_sum hle
  rw [hsum, sum_const, smul_eq_mul] at hbound
  refine ⟨hp, by omega, ?_⟩
  intro v h
  by_contra hbad
  have hlt : (∑ v ∈ values u, (fibre u v).card) < ∑ _ ∈ values u, 2 :=
    sum_lt_sum hle ⟨v, h, lt_of_le_of_ne (hle v h) hbad⟩
  rw [hsum, sum_const, smul_eq_mul] at hlt
  omega

private theorem factor_two_double {p : K[X]} (hm : p.Monic) (hn : p.natDegree = 5)
    {a b : K} (hab : a ≠ b) (ha : p.rootMultiplicity a = 2) (hb : p.rootMultiplicity b = 2) :
    ∃ c : K, c ≠ a ∧ c ≠ b ∧ p = (X - C a)^2 * (X - C b)^2 * (X - C c) := by
  have hcop : IsCoprime ((X - C a)^2) ((X - C b)^2) :=
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr hab).isUnit).pow
  have hq := ((monic_X_sub_C a).pow 2).mul ((monic_X_sub_C b).pow 2)
  obtain ⟨r, e⟩ := hcop.mul_dvd ((le_rootMultiplicity_iff hm.ne_zero).mp ha.ge)
    ((le_rootMultiplicity_iff hm.ne_zero).mp hb.ge)
  have hr : r.Monic := hq.of_mul_monic_left (by rw [← e]; exact hm)
  have hd : r.natDegree = 1 := by
    rw [e, natDegree_mul hq.ne_zero hr.ne_zero, natDegree_mul ((monic_X_sub_C a).pow 2).ne_zero
      ((monic_X_sub_C b).pow 2).ne_zero, natDegree_pow, natDegree_pow, natDegree_X_sub_C,
      natDegree_X_sub_C] at hn
    omega
  let c := -r.coeff 0
  have ec : p = (X - C a)^2 * (X - C b)^2 * (X - C c) := by
    rw [e, show X - C c = r by simpa [c] using (hr.eq_X_add_C hd).symm]
  refine ⟨c, ?_, ?_, ec⟩
  · intro h
    have h3 : 3 ≤ p.rootMultiplicity a := (le_rootMultiplicity_iff hm.ne_zero).mpr
      ⟨(X - C b)^2, by rw [ec, h]; ring⟩
    omega
  · intro h
    have h3 : 3 ≤ p.rootMultiplicity b := (le_rootMultiplicity_iff hm.ne_zero).mpr
      ⟨(X - C a)^2, by rw [ec, h]; ring⟩
    omega

theorem branch_factorization [IsAlgClosed K] (u v : K)
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (hAB : A₀ u * B₀ u ≠ 0) (hF : F u v = 0) :
    ∃ a b c : K, a ≠ b ∧ c ≠ a ∧ c ≠ b ∧
      fPoly u v = (X - C a)^2 * (X - C b)^2 * (X - C c) := by
  have hne : FPoly u ≠ 0 := by
    intro e
    have h := FPoly_deg u h3
    rw [e, natDegree_zero] at h
    contradiction
  have hv : v ∈ values u := by
    rw [values, Multiset.mem_toFinset, mem_roots hne, IsRoot, eval_FPoly]
    exact hF
  have h := (critical_configuration u h2 h3 hAB (IsAlgClosed.splits _)).2.2 v hv
  obtain ⟨a, b, hab, he⟩ := card_eq_two.mp h
  have ha := (fibre_iff u v a h2 h3 hAB).mp (by simp [he])
  have hb := (fibre_iff u v b h2 h3 hAB).mp (by simp [he])
  obtain ⟨c, hc⟩ := factor_two_double (fPoly_monic u v) (fPoly_deg u v) hab ha hb
  exact ⟨a, b, c, hab, hc⟩

end BeyondBox.Icosahedron
