module

public import BeyondBox.PlaneEstimate.Exceptional

/-!
# The plane area estimate including bounded exceptional sets
-/

@[expose] public section

noncomputable section

open Finset Polynomial BeyondBox.ExpansionReduction
open scoped Classical

namespace BeyondBox.PlaneEstimate

open scoped Polynomial.Bivariate

variable {p d k m l : ℕ} [Fact p.Prime] {A B : Finset (ZMod p)}
  {F : (Geo p)[X][Y]} {δ C : ℝ}

def factor (p : ℕ) (A B : Finset (ZMod p)) (δ : ℝ) : ℝ :=
  ((A.card:ℝ)*B.card)^δ * (1 + (A.card:ℝ)*B.card/p)

theorem factor_one (ha : Small A k) (hb : Small B k) (h : 0 < δ) :
    1 ≤ factor p A B δ := by
  apply one_le_mul_of_one_le_of_one_le
  · exact Real.one_le_rpow (one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.mpr ha.1.card_pos) (Nat.one_le_cast.mpr hb.1.card_pos)) h.le
  · exact le_add_of_nonneg_right (by positivity)

theorem large_prime (hs : d + m < p)
    (hf : Irreducible F) (ht : F ∣ twist p F) (hfree : PathFree F)
    (hd : BoxDeg F d) (hn : F.natDegree ≠ 0)
    (hc : ∀ P : MV (Geo p), P.totalDegree ≤ d+d+1 →
      ∃ S : Finset (Fin 2 → Geo p), S.card ≤ m ∧ Captures P l S)
    (he : ∀ G : MV (ZMod p), G.totalDegree ≤ d+d+1 →
      ∀ E ⊆ A ×ˢ B, (∀ x ∈ E, Regular l G (pair x)) → (E.card:ℝ) ≤ C * factor p A B δ) :
    ((sites p A B F).card : ℝ) ≤ C * factor p A B δ + ((2*d^3+m : ℕ):ℝ) := by
  obtain ⟨G,u,hu,hG,hP⟩ := descend hf.ne_zero ht hd
  have hg : (G.map (up p)).totalDegree ≤ d+d+1 := by
    rw [MvPolynomial.totalDegree,MvPolynomial.support_map_of_injective _ (up p).injective]
    exact hG
  obtain ⟨S,hS,hq⟩ := hc _ hg
  have hp : d < p := by omega
  refine le_trans (Nat.cast_le.mpr (count_after hd hp hf hfree hn S)) ?_
  rw [Nat.cast_add]
  refine add_le_add (he G hG _ ((filter_subset _ _).trans (filter_subset _ _)) ?_)
    (Nat.cast_le.mpr (Nat.add_le_add_left hS _))
  intro x hx
  obtain ⟨hx,hv,hw⟩ := mem_filter.mp hx
  exact regular_at hfree hu hP hq hw (mem_filter.mp hx).2 hv

theorem from_regular (hδ : 0 < δ) (h : RegularBound (d+d+1) k δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (A B : Finset (ZMod p)),
      Small A k → Small B k →
      ExpansionReduction.PlaneEstimate p d A B
        (C * ((A.card:ℝ)*B.card)^δ * (1+(A.card:ℝ)*B.card/p)) := by
  obtain ⟨l,C,hC,he⟩ := h
  obtain ⟨m,hm⟩ := Osculation.bound.{0} (d+d+1) l
  let J := 2*d^3+m+(d+m)^2
  refine ⟨C+J,by positivity,?_⟩
  intro p hp A B ha hb F hf ht hfree hd
  have ht₁ := factor_one ha hb hδ
  have hpos := zero_lt_one.trans_le ht₁
  rw [mul_assoc]
  change _ ≤ (C+J) * factor p A B δ
  rw [add_mul]
  refine le_trans ?_ (add_le_add le_rfl
    (le_mul_of_one_le_right (show 0 ≤ (J:ℝ) by positivity) ht₁))
  rcases le_or_gt p (d+m) with hsmall|hlarge
  · refine le_trans (Nat.cast_le.mpr ?_) (le_add_of_nonneg_left (by positivity))
    have hn : (sites p A B F).card ≤ p^2 := by
      simpa only [Fintype.card_prod,ZMod.card,sq] using card_le_univ (sites p A B F)
    exact (hn.trans (Nat.pow_le_pow_left hsmall 2)).trans (Nat.le_add_left _ _)
  by_cases hn : F.natDegree = 0
  · rw [sites_of_degree_zero hn hfree.section_ne,card_empty,Nat.cast_zero]
    positivity
  have hc (n : ℕ) (hn : 0 < n) (hn' : n ≤ m) : (n : Geo p) ≠ 0 := by
    rw [ne_eq,CharP.cast_eq_zero_iff _ p]
    exact Nat.not_dvd_of_pos_of_lt hn (by omega)
  refine le_trans (large_prime hlarge hf ht hfree hd hn (l := l) (hm (Geo p) hc)
    (C := C) (δ := δ) ?_) (add_le_add le_rfl (Nat.cast_le.mpr (Nat.le_add_right _ _)))
  intro G hG E hE hsol
  rw [factor,← mul_assoc]
  exact he p A B ha hb G hG E hE hsol

/-- Only the padded ranks supplied by the proper progression cover are
needed. All prime and volume thresholds have been eliminated. -/
theorem plane_input (hA : Additive) (h : ∀ r e : ℕ, 0 < e → StrictBoxes (Rank r) e) :
    ExpansionReduction.PlaneInput := by
  intro d k δ hδ
  obtain ⟨r,C,hC,hR⟩ := hA k
  have hc : BaseCase.ProgressionCover (Rank r) PlaneRows (fun _ => C) k :=
    by
      convert! ArithmeticChart.progressions (W := PlaneRows) (r := fun _ => r)
        (C := fun _ => C) (K := (k:ℝ)) (fun _ => hR) using 1
  exact from_regular hδ (regular_bound (from_strict (h r (d+d+1) (Nat.succ_pos _))
    (fun _ => hC) hc hδ))

end BeyondBox.PlaneEstimate
