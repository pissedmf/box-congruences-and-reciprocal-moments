module

public import BeyondBox.SignedTest.Planar
public import BeyondBox.SignedTest.Spacing
public import BeyondBox.SignedTest.Budget

/-!
# Uniform remainder from the distribution of short vectors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest


open SparseSieve Plane

def congruences (q d : ℕ) (a : ℤ) : (ℤ × ℤ) →+ ZMod d × ZMod q where
  toFun p := (p.1,((p.2-a*p.1:ℤ) : ZMod q))
  map_zero' := by simp
  map_add' p y := by
    ext <;> simp
    ring

variable {d q : ℕ} {a : ℤ} {U L D H T : ℝ}

theorem congruences_onto (q d : ℕ) (a : ℤ) :
    Function.Surjective (congruences q d a) := by
  rintro ⟨u,v⟩
  obtain ⟨x,rfl⟩ := ZMod.intCast_surjective u
  obtain ⟨y,rfl⟩ := ZMod.intCast_surjective v
  exact ⟨(x,y+a*x),by simp [congruences]⟩

theorem congruences_zero {p : ℤ × ℤ} :
    congruences q d a p = 0 ↔ (d:ℤ) ∣ p.1 ∧ a*p.1 ≡ p.2 [ZMOD q] := by
  change ((p.1:ZMod d),((p.2-a*p.1:ℤ) : ZMod q)) = ((0:ZMod d),(0:ZMod q)) ↔ _
  rw [Prod.mk.injEq,ZMod.intCast_zmod_eq_zero_iff_dvd,
    ZMod.intCast_zmod_eq_zero_iff_dvd,Int.modEq_iff_dvd]

def Witness (q d : ℕ) (a : ℤ) (U L t : ℝ) : Prop :=
  ∃ p ∈ box U L t, (d:ℤ) ∣ p.1 ∧ a*p.1 ≡ p.2 [ZMOD q] ∧ p ≠ 0

theorem shortest_remainder (hq : 0 < q) (hd : 0 < d) (a : ℤ)
    (hU : 0 < U) (hL : 0 < L) :
    ∃ t : ℝ, 0 < t ∧ Witness q d a U L t ∧
      remainder (pairs U L q a) den (size U L q) d ≤ 1000*(1+1/t) := by
  let : NeZero q := ⟨hq.ne'⟩
  let : NeZero d := ⟨hd.ne'⟩
  let φ := congruences q d a
  have hn : ∃ p : ℤ × ℤ, φ p = 0 ∧ p ≠ 0 := by
    refine ⟨(0,(q:ℤ)),congruences_zero.mpr ⟨dvd_zero _,?_⟩,by simp [hq.ne']⟩
    rw [Int.modEq_iff_dvd]
    simp
  obtain ⟨t,ht,hker,p,hp,hne,hb⟩ := shortest φ hU hL hn
  obtain ⟨hp₁,hp₂⟩ := congruences_zero.mp hp
  refine ⟨t,ht,⟨p,mem_box.mpr hb,hp₁,hp₂,hne⟩,?_⟩
  have he (dec : DecidablePred fun p => φ p = 0) :
      @Finset.filter _ (fun p => φ p = 0) dec (rect U 0 U L) =
        ((pairs U L q a).filter fun p => d ∣ den p) := by
    symm
    ext x
    simp only [pairs,mem_filter,φ,congruences_zero]
    constructor
    · rintro ⟨⟨hx,hc⟩,hdx⟩
      have hh := den_eq hU.le (show x ∈ pairs U L q a from mem_filter.mpr ⟨hx,hc⟩)
      exact ⟨hx,hh ▸ (show (d:ℤ) ∣ den x by exact_mod_cast hdx),hc⟩
    · rintro ⟨hx,hdx,hc⟩
      have hh := den_eq hU.le (show x ∈ pairs U L q a from mem_filter.mpr ⟨hx,hc⟩)
      rw [← hh] at hdx
      exact ⟨⟨hx,hc⟩,by exact_mod_cast hdx⟩
  have hp' := planar φ (congruences_onto _ _ _) U 0 hU hL ht hker
  rw [Fintype.card_prod,ZMod.card,ZMod.card,Nat.cast_mul,he] at hp'
  rw [remainder,show size U L q/d = U*L/((d:ℝ)*q) by unfold size; ring]
  exact hp'

theorem Witness.vector {t u : ℝ} (hw : Witness q d a U L t)
    (hU : 0 < U) (hL : 0 < L) (hl : L < q) (h : t ≤ u) (hu : u ≤ 1) :
    ∃ p ∈ short q a U L u, d ∈ p.1.natAbs.divisors := by
  obtain ⟨p,hb,hd,hc,hne⟩ := hw
  have hb' := box_mono hU.le hL.le h hb
  have hx : p.1 ≠ 0 := by
    intro he
    have hy : p.2 ≠ 0 := fun h => hne (Prod.ext he h)
    rw [he,mul_zero] at hc
    have hp := Int.natAbs_le_of_dvd_ne_zero (Int.modEq_zero_iff_dvd.mp hc.symm) hy
    rw [Int.natAbs_natCast] at hp
    have ht : (q:ℝ) ≤ |(p.2:ℝ)| := by
      rw [← Int.cast_abs,← Nat.cast_natAbs]
      exact_mod_cast hp
    exact (not_lt_of_ge (ht.trans ((mem_box.mp hb').2.trans
      (mul_le_of_le_one_left hL.le hu)))) hl
  refine ⟨p,mem_filter.mpr ⟨hb',hx,hc⟩,Nat.mem_divisors.mpr ⟨?_,?_⟩⟩
  · simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
  · exact (Int.natAbs_pos.mpr hx).ne'

theorem short_distribution (hq : 0 < q) (ha : IsCoprime a (q:ℤ))
    (hU : 0 < U) (hL : 0 < L) (hl : L < q) (hH : 0 ≤ H)
    (hb : DivisorBudget U H) {s : Finset ℕ} {t : ℕ → ℝ}
    (hw : ∀ d ∈ s, Witness q d a U L (t d)) {u : ℝ} (hu : 0 < u) (hu' : u ≤ 1) :
    ((s.filter fun d => t d ≤ u).card:ℝ) ≤
      (4*H*size U L q)*u^2 + (2*H*(U/q+L))*u := by
  let V := short q a U L u
  let A (p : ℤ × ℤ) := p.1.natAbs.divisors
  have hsub : (s.filter fun d => t d ≤ u) ⊆ V.biUnion A := by
    intro d hd
    obtain ⟨hd,hdu⟩ := mem_filter.mp hd
    exact mem_biUnion.mpr ((hw d hd).vector hU hL hl hdu hu')
  have hc (p) (hp : p ∈ V) : ((A p).card:ℝ) ≤ H := by
    obtain ⟨hp,hne,_⟩ := mem_filter.mp hp
    refine hb _ (Int.natAbs_pos.mpr hne) ?_
    rw [Nat.cast_natAbs,Int.cast_abs]
    exact (mem_box.mp hp).1.trans (mul_le_of_le_one_left hU.le hu')
  calc
    _ ≤ ((∑ p ∈ V, (A p).card : ℕ):ℝ) :=
      Nat.cast_le.mpr ((card_le_card hsub).trans (card_biUnion_le))
    _ ≤ ∑ _p ∈ V, H := by rw [Nat.cast_sum]; exact sum_le_sum hc
    _ = V.card*H := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply (mul_le_mul_of_nonneg_right (short_bound hq ha hU hL hu) hH).trans_eq
      unfold size
      ring

/-- A dyadic remainder estimate with a free positive cutoff. -/
theorem remainder_sum (hq : 0 < q) (ha : IsCoprime a (q:ℤ))
    (hU : 0 < U) (hL : 0 < L) (hl : L < q) (hH : 0 ≤ H)
    (hb : DivisorBudget U H) (hD : 0 ≤ D) {k : ℕ} (hk : U ≤ 2^k)
    (hT : 0 < T) (hT' : T ≤ 1) :
    cost (pairs U L q a) den (size U L q) D 1 ≤
    1000 * (D + (D/T + 4*(4*H*size U L q)*T + 2*k*(2*H*(U/q+L)))) := by
  let s := Icc 1 ⌊D⌋₊
  have hs : (s.card:ℝ) ≤ D := by
    rw [show s.card = ⌊D⌋₊ by simp [s,Nat.card_Icc]]
    exact Nat.floor_le hD
  have hall (d : ℕ) : ∃ t : ℝ, d ∈ s → 0 < t ∧ Witness q d a U L t ∧
      remainder (pairs U L q a) den (size U L q) d ≤ 1000*(1+1/t) := by
    by_cases hd : d ∈ s
    · obtain ⟨t,h⟩ := shortest_remainder hq (mem_Icc.mp hd).1 a hU hL
      exact ⟨t,fun _ => h⟩
    exact ⟨1,fun h => (hd h).elim⟩
  choose t ht using hall
  have hw (d) (hd : d ∈ s) : Witness q d a U L (t d) := (ht d hd).2.1
  have hlo (d) (hd : d ∈ s) : T/2^k ≤ t d := by
    by_cases hd' : t d ≤ 1
    · obtain ⟨p,hp,_⟩ := (hw d hd).vector hU hL hl le_rfl hd'
      obtain ⟨hp,hne,_⟩ := mem_filter.mp hp
      have hpn : (1:ℝ) ≤ |(p.1:ℝ)| := by
        rw [← Int.cast_abs,← Nat.cast_natAbs]
        exact_mod_cast Int.natAbs_pos.mpr hne
      exact (div_le_iff₀ (by positivity)).mpr
        ((hT'.trans (hpn.trans (mem_box.mp hp).1)).trans
          (mul_le_mul_of_nonneg_left hk (ht d hd).1.le))
    exact (div_le_self hT.le (one_le_pow₀ (by norm_num))).trans
      (hT'.trans (le_of_not_ge hd'))
  have hd := dyadic s t (A := 4*H*size U L q) (B := 2*H*(U/q+L))
    (by unfold size; positivity) hT hlo
    (fun _ hu hu' => short_distribution hq ha hU hL hl hH hb hw hu (hu'.trans hT'))
  rw [cost_one]
  calc
    _ ≤ ∑ d ∈ s, 1000*(1+1/t d) := sum_le_sum fun d h => (ht d h).2.2
    _ = 1000*((s.card:ℝ) + ∑ d ∈ s, 1/t d) := by
      rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
    _ ≤ _ := by
      have ht' := div_le_div_of_nonneg_right hs hT.le
      linarith only [ht',hs,hd]

end BeyondBox.SignedTest
