module

public import BeyondBox.ExpansionReduction.Separated
public import BeyondBox.ExpansionReduction.Components
public import BeyondBox.ExpansionReduction.Regular

/-!
# Descent of the exceptional lines and the remaining row estimate
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ExpansionReduction

open Polynomial
open scoped Polynomial.Bivariate

open BeyondBox.StructuredEnergy

variable {p d e : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
variable {P Q : (ZMod p)[X]} {a b : Geo p} {R : ℝ}

private lemma descend {u v : ZMod p × ZMod p} (hne : u ≠ v)
    (hu : up p u.2 = a * up p u.1 + b) (hv : up p v.2 = a * up p v.1 + b)
    (ha : a ≠ 0) (hh : P.map (up p) = (Q.map (up p)).comp (C a * X + C b)) :
    ∃ ℓ ∈ lines P Q, onLine ℓ u := by
  have hd : u.1 ≠ v.1 := by
    intro he
    exact hne (Prod.ext he ((up p).injective (by rw [hu,hv,he])))
  let a' := (u.2-v.2)/(u.1-v.1)
  let b' := u.2-a'*u.1
  have ha' : up p a' = a := by
    rw [show a' = (u.2-v.2)/(u.1-v.1) from rfl, map_div₀, map_sub, map_sub]
    apply (div_eq_iff (sub_ne_zero.mpr (fun h => hd ((up p).injective h)))).mpr
    rw [hu,hv]
    ring
  have hb' : up p b' = b := by
    rw [show b' = u.2-a'*u.1 from rfl, map_sub, map_mul, ha', hu]
    ring
  refine ⟨(a',b'), mem_lines.mpr ⟨?_, ?_⟩, ?_⟩
  · intro he
    change a' = 0 at he
    exact ha (by rw [← ha', he, map_zero])
  · apply Polynomial.map_injective (up p) (up p).injective
    simpa only [map_comp, Polynomial.map_add, Polynomial.map_mul, map_X, map_C,
      ha', hb'] using hh
  · change u.2 = a'*u.1+(u.2-a'*u.1)
    ring

private lemma small_line {G : (Geo p)[X][Y]} {S : Finset (ZMod p × ZMod p)}
    (hp : P.natDegree = e) (hq : Q.natDegree = e) (he : 0 < e)
    (hc : (e : Geo p) ≠ 0) (hir : Irreducible G)
    (hd : G ∣ separated (P.map (up p)) (Q.map (up p))) (hf : ¬ PathFree G)
    (hs : ∀ w ∈ S, ∀ ℓ ∈ lines P Q, ¬onLine ℓ w) :
    (sites p A A G ∩ S).card ≤ 1 := by
  obtain ⟨a,b,ha,hh,hl⟩ := separated_line ((natDegree_map _).trans hp)
    ((natDegree_map _).trans hq) he hc hir hd hf
  apply card_le_one.mpr
  intro u hu v hv
  by_contra hne
  obtain ⟨hu,hsu⟩ := mem_inter.mp hu
  obtain ⟨ℓ,hl',hon⟩ := descend hne (hl _ _ (mem_filter.mp hu).2)
    (hl _ _ (mem_filter.mp (mem_inter.mp hv).1).2) ha hh
  exact hs u hsu ℓ hl' hon

lemma cast_nonzero (he : 0 < e) (hp : e < p) : (e : ZMod p) ≠ 0 :=
  fun hz => (Nat.not_dvd_of_pos_of_lt he hp) ((ZMod.natCast_eq_zero_iff e p).mp hz)

lemma separated_count (hp : P.natDegree = e) (hq : Q.natDegree = e)
    (he : 0 < e) (hd : e ≤ d) (hchar : d < p)
    (hR : 0 ≤ R) (pc : PlaneEstimate p d A A R)
    (S : Finset (ZMod p × ZMod p)) (hs : ∀ w ∈ S, ∀ ℓ ∈ lines P Q, ¬onLine ℓ w)
    (hS : ∀ w ∈ S, w ∈ A ×ˢ A ∧ P.eval w.1 = Q.eval w.2) :
    (S.card : ℝ) ≤ (d:ℝ)*(1+R+2*d^3) := by
  let F := separated (P.map (up p)) (Q.map (up p))
  have hp' := (natDegree_map (up p) (p := P)).trans hp
  have hq' := (natDegree_map (up p) (p := Q)).trans hq
  have hdF : F.natDegree = e := separated_degree hp' he
  have hb : BoxDeg F d := separated_box hp' hq' he hd
  have hn : F ≠ 0 := ne_zero_of_natDegree_gt (he.trans_eq hdF.symm)
  have hc : (e : Geo p) ≠ 0 := by
    simpa only [map_natCast] using ((_root_.map_ne_zero (up p)).mpr (cast_nonzero he (hd.trans_lt hchar)))
  have ht : S ⊆ sites p A A F ∩ S := by
    intro w hw
    obtain ⟨hw',heq⟩ := hS w hw
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨hw', by
      rw [show F = separated (P.map (up p)) (Q.map (up p)) from rfl, separated_value,
        eval_map_apply, eval_map_apply, heq, sub_self]⟩,hw⟩
  have hM : (0:ℝ) ≤ 1+R+2*d^3 := by positivity
  refine le_trans (Nat.cast_le.mpr (card_le_card ht))
    ((count_components S hM (separated_section_ne hp' he) ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hb.1) hM))
  intro G hir hg he'
  by_cases hf : PathFree G
  · have hh := irreducible_bound hR pc hir he' hf (hb.of_dvd hn hg)
    exact (Nat.cast_le.mpr (card_le_card inter_subset_left)).trans (hh.trans (by linarith))
  · have hh := small_line (A := A) hp hq he hc hir hg hf hs
    exact (show ((sites p A A G ∩ S).card : ℝ) ≤ 1 by exact_mod_cast hh).trans
      (by linarith [show (0:ℝ) ≤ 2*d^3 by positivity])

private lemma off_mem {K : Type*} [Field K] {T S : Finset (K × K)} {w : K × K}
    (h : w ∈ S.filter fun v => ∀ ℓ ∈ T, ¬onLine ℓ v) :
    w ∈ S ∧ ∀ ℓ ∈ T, ¬onLine ℓ w := mem_filter.mp h

lemma good_cover {F : (ZMod p)[X][Y]} (h : BoxDeg F d)
    (he : 0 < F.natDegree) (hp : d < p) (hR : 0 ≤ R) (pc : PlaneEstimate p d A A R)
    {y z : ZMod p} (hy : y ∈ good F B) (hz : z ∈ good F B) :
    Cover (row A (value F) y z) F.natDegree (F.leadingCoeff.eval y)
      (F.leadingCoeff.eval z) ((d:ℝ)*(1+R+2*d^3)) := by
  refine ⟨lines (sectionAt F y) (sectionAt F z),
    lines_card (good_degree hz) he (cast_nonzero he (h.1.trans_lt hp)), ?_, ?_⟩
  · intro ℓ hℓ
    rw [← good_lead hy, ← good_lead hz]
    exact lines_slope (good_degree hz) hℓ
  · refine separated_count (good_degree hy) (good_degree hz) he h.1 hp hR pc _
      (fun _ hw => (off_mem hw).2) ?_
    intro w hw
    simp only [sectionAt_eval]
    exact mem_filter.mp (off_mem hw).1

end BeyondBox.ExpansionReduction
