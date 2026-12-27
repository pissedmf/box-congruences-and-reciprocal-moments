module

public import BeyondBox.TwistLogTest.Slots

/-!
# Congruence grid for four linear factors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLogTest

/-- A progression bound allowing a common square divisor in the step and modulus. -/
theorem progression_le {a s t r p N : ℕ} {S : Finset ℕ} (hp : 0 < p) (ht : 0 < t)
    (hs : s = t*r) (hc : p.Coprime r)
    (hS : ∀ i ∈ S, i < N ∧ t*p ∣ a+s*i) :
    (S.card : ℝ) ≤ N * wt p + 1 := by
  have hi : Set.InjOn (fun i => i / p) (↑S : Set ℕ) := by
    intro i h j h' he
    have hmod := Nat.ModEq.add_left_cancel' a
      ((hS i h).2.modEq_zero_nat.trans (hS j h').2.zero_modEq_nat)
    rw [hs, mul_assoc, mul_assoc] at hmod
    have hm : i % p = j % p :=
      Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.mul_left_cancel' ht.ne' hmod)
    change i / p = j / p at he
    exact (Nat.mod_add_div i p).symm.trans (by rw [he, hm, Nat.mod_add_div])
  have hsub : S.image (fun i => i / p) ⊆ range (N/p+1) := by
    intro i hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hS j hj).1.le))
  have hcard := card_le_card hsub
  rw [card_image_of_injOn hi, card_range] at hcard
  apply (show (S.card : ℝ) ≤ (↑(N/p) : ℝ) + 1 by exact_mod_cast hcard).trans
  gcongr
  rw [wt, mul_one_div, le_div_iff₀ (by positivity : (0 : ℝ) < p)]
  exact_mod_cast Nat.div_mul_le_self N p

lemma simple_progression_le {a s p N : ℕ} {S : Finset ℕ} (hp : 0 < p)
    (hc : p.Coprime s) (hS : ∀ i ∈ S, i < N ∧ p ∣ a+s*i) :
    (S.card : ℝ) ≤ N * wt p + 1 :=
  progression_le (a := a) hp (by decide : 0 < 1) (one_mul s).symm hc (by simpa using hS)

def row (W H i : ℕ) := 1 + W * H + W*i

def col (W H m : ℕ) (r : ℕ → ℕ) (i j : ℕ) := W * H + r i + W*m^2*j

def fits (v : Quad) (u b : ℕ) : Prop :=
  v.1^2 ∣ b ∧ v.2.1^2 ∣ b + 4*u ∧ v.2.2.1^2 ∣ b + 6*u ∧ v.2.2.2^2 ∣ b + 12*u

structure Grid (W H : ℕ) (v : Quad) (r : ℕ → ℕ) : Prop where
  small : ∀ i, r i < W * modulus v ^ 2
  atOne : ∀ i, r i ≡ 1 [MOD W]
  assigned : ∀ i j, fits v (row W H i) (col W H (modulus v) r i j)

private lemma build_crt {A B C D W : ℕ} (hAB : A.Coprime B)
    (hC : (A*B).Coprime C) (hD : (A*B*C).Coprime D) (hW : W.Coprime (A*B*C*D))
    (hw : 0 < W) (hp : 0 < A*B*C*D) (a b c d : ℕ) :
    ∃ z < W*(A*B*C*D), z ≡ 1 [MOD W] ∧ z ≡ a [MOD A] ∧ z ≡ b [MOD B] ∧
      z ≡ c [MOD C] ∧ z ≡ d [MOD D] := by
  let x := Nat.chineseRemainder hAB a b
  let y := Nat.chineseRemainder hC x c
  let u := Nat.chineseRemainder hD y d
  let z := Nat.chineseRemainder hW 1 u
  obtain ⟨hC', hd⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hD).mpr z.prop.2
  obtain ⟨hB', hc⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hC).mpr (hC'.trans u.prop.1)
  obtain ⟨ha,hb⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hAB).mpr (hB'.trans y.prop.1)
  exact ⟨z, Nat.chineseRemainder_lt_mul hW 1 u hw.ne' hp.ne', z.prop.1, ha.trans x.prop.1,
    hb.trans x.prop.2, hc.trans y.prop.2, hd.trans u.prop.2⟩

private lemma fit_shift {A t z H W M : ℕ} (hp : 0 < A) (hd : A ∣ M)
    (hz : z ≡ (A-1)*(W*H+t) [MOD A]) (j : ℕ) :
    A ∣ W*H+z+W*M*j+t := by
  have hh : A ∣ (A-1)*(W*H+t) + (W*H+t) := by
    rw [← Nat.succ_mul, show (A-1).succ = A by omega]
    exact dvd_mul_right _ _
  have h' : A ∣ z + (W*H+t) := ((hz.add_right _).dvd_iff (dvd_refl _)).mpr hh
  rw [show W*H+z+W*M*j+t = (z+(W*H+t)) + W*M*j by ring]
  exact dvd_add h' (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd W) j)

theorem exists_grid {W Y : ℕ} {v : Quad} (hW : SmallMod W) (hv : Pack W Y v) (H : ℕ) :
    ∃ r, Grid W H v r := by
  rcases v with ⟨a,b,c,d⟩
  obtain ⟨ha,hb,hc,hd⟩ := hv.factors_pos
  obtain ⟨h1,h2,h3⟩ := hv.pairwise
  simp only at ha hb hc hd h1 h2 h3
  have h2' : (a^2 * b^2).Coprime (c^2) := by
    rw [← mul_pow]; exact (h2.pow_left _).pow_right _
  have h3' : (a^2*b^2*c^2).Coprime (d^2) := by
    rw [← mul_pow, ← mul_pow]; exact (h3.pow_left _).pow_right _
  have hc' := hv.cop.symm.pow_right 2
  simp only [modulus, mul_pow] at hc'
  let target := fun (i n k : ℕ) => (n^2-1)*(W*H+k*row W H i)
  have hex (i : ℕ) := build_crt ((h1.pow_left 2).pow_right 2) h2' h3' hc' hW.pos
    (by positivity) (target i a 0) (target i b 4) (target i c 6) (target i d 12)
  choose r hr hrest using hex
  refine ⟨r, ?_, fun i => (hrest i).1, ?_⟩
  · simp only [modulus, mul_pow]; exact hr
  · intro i j
    obtain ⟨_, hA,hB,hC,hD⟩ := hrest i
    let M := a^2 * b^2 * c^2 * d^2
    have hA' : a^2 ∣ M :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
    have hB' : b^2 ∣ M :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
    have hC' : c^2 ∣ M := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
    have hD' : d^2 ∣ M := dvd_mul_left _ _
    simp only [target] at hA hB hC hD
    simp only [fits, col, modulus, mul_pow]
    exact ⟨by simpa only [zero_mul, add_zero, M] using fit_shift (by positivity) hA' hA j,
      fit_shift (by positivity) hB' hB j, fit_shift (by positivity) hC' hC j,
      fit_shift (by positivity) hD' hD j⟩



def offsets : Finset ℕ := {0,4,6,12}

lemma offset_spec {k : ℕ} (hk : k ∈ offsets) :
    k ≤ 12 ∧ Squarefree (1+k) ∧ (1+k).Coprime 6 := by
  simp only [offsets, mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact ⟨by decide,squarefree_one,by decide⟩
  · exact ⟨by decide,(by decide : Nat.Prime 5).prime.squarefree,by decide⟩
  · exact ⟨by decide,(by decide : Nat.Prime 7).prime.squarefree,by decide⟩
  · exact ⟨by decide,(by decide : Nat.Prime 13).prime.squarefree,by decide⟩

structure Primitive (W u b : ℕ) : Prop where
  rowOne : u ≡ 1 [MOD W]
  colOne : b ≡ 1 [MOD W]
  cop : u.Coprime b

lemma row_mod (W H i : ℕ) : row W H i ≡ 1 [MOD W] := by
  unfold row
  rw [add_assoc]
  have hd : W ∣ W*H + W*i := dvd_add (dvd_mul_right _ _) (dvd_mul_right _ _)
  simpa only [add_zero] using hd.modEq_zero_nat.add_left 1

lemma col_mod {W H : ℕ} {v : Quad} {r : ℕ → ℕ}
    (hr : Grid W H v r) (i j : ℕ) :
    col W H (modulus v) r i j ≡ 1 [MOD W] := by
  have hh : W ∣ W*H := dvd_mul_right _ _
  have hd : W ∣ W*modulus v^2*j := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  simpa only [zero_add, add_zero, col] using
    (hh.modEq_zero_nat.add (hr.atOne i)).add hd.modEq_zero_nat

lemma Primitive.lin {W u b : ℕ} (h : Primitive W u b) (k : ℕ) :
    b + k*u ≡ 1+k [MOD W] := by
  simpa only [mul_one] using h.colOne.add (h.rowOne.mul_left k)

lemma Primitive.cop_six {W u b k : ℕ} (hv : Primitive W u b)
    (hW : SmallMod W) (hk : k ∈ offsets) : (b+k*u).Coprime 6 := by
  apply Nat.coprime_of_dvd
  intro p hp hd hd'
  have he := ((hv.lin k).dvd_iff (hd'.trans (hW.dvd (by decide) (by decide)))).mp hd
  exact (hp.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_left he (offset_spec hk).2.2)) hd'

lemma Primitive.cop_distinct {W u b k l : ℕ} (hv : Primitive W u b)
    (hW : SmallMod W) (hk : k ∈ offsets) (hl : l ∈ offsets) (hne : k ≠ l) :
    (b+k*u).Coprime (b+l*u) := by
  apply Nat.coprime_of_dvd
  intro p hp hd hd'
  have hu : p.Coprime u := Nat.Coprime.of_dvd_left hd
    ((Nat.coprime_add_mul_right_left _ _ _).mpr hv.cop.symm)
  have hlk := Nat.ModEq.add_left_cancel' b (hd.modEq_zero_nat.trans hd'.zero_modEq_nat)
  have hlt : 12 < p := by
    by_contra! h
    have hpW := hW.dvd hp.pos (show p ≤ 1000 by omega)
    have hc := ((hv.lin k).dvd_iff hpW).mp hd
    have hcd := ((hv.lin l).dvd_iff hpW).mp hd'
    have hcop : (1+k).Coprime (1+l) := by
      simp only [offsets, mem_insert, mem_singleton] at hk hl
      rcases hk with rfl | rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl | rfl <;>
        first | exact (hne rfl).elim | decide
    exact (hp.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hc hcop)) hcd
  have he : k % p = l % p := Nat.ModEq.cancel_right_of_coprime hu hlk
  rw [Nat.mod_eq_of_lt ((offset_spec hk).1.trans_lt hlt),
      Nat.mod_eq_of_lt ((offset_spec hl).1.trans_lt hlt)] at he
  exact hne he

lemma Primitive.square_prime {W u b k p : ℕ} (hv : Primitive W u b)
    (hW : SmallMod W) (hk : k ∈ offsets) (hp : Nat.Prime p) (hd : p^2 ∣ b+k*u) :
    1000 < p ∧ p.Coprime W := by
  have hn : ¬p^2 ∣ W := by
    intro h
    have hh := ((hv.lin k).dvd_iff h).mp hd
    rw [sq] at hh
    exact (Nat.squarefree_iff_prime_squarefree.mp (offset_spec hk).2.1 p hp) hh
  have hi : 1000 < p := by
    by_contra! hc
    exact hn (hW.absorbs _ hp.pos hc)
  refine ⟨hi, hp.coprime_iff_not_dvd.mpr fun h => ?_⟩
  have hk' := (offset_spec hk).1
  have hd' := ((hv.lin k).dvd_iff h).mp ((dvd_pow_self p two_ne_zero).trans hd)
  have := Nat.le_of_dvd (by omega : 0 < 1+k) hd'
  omega


end BeyondBox.TwistLogTest
