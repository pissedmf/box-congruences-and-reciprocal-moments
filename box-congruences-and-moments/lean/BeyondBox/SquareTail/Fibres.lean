module

public import BeyondBox.SquareTail.Local
public import BeyondBox.SquareTail.Tree
public import BeyondBox.SquareAlgebra.Lift
public import Mathlib.Data.Int.Interval
public import Mathlib.Tactic.GCongr

/-!
# The long fibre over a fixed pair D,U
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareTail

open Icosahedron SquareAlgebra Real

variable {H κ δ σ C : ℝ} {a b c q p : ℕ} {d u v x y : ℤ}

theorem three_coprime (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ea : (x : ZMod (a^2)) = y) (eb : (x : ZMod (b^2)) = y)
    (ec : (x : ZMod (c^2)) = y) :
    (x : ZMod ((a*b*c)^2)) = y := by
  have h (m : ℕ) (he : (x : ZMod (m^2)) = y) : m^2 ∣ (y-x).natAbs := by
    have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
    rw [← Int.natAbs_dvd_natAbs,Int.natAbs_natCast] at hd
    exact hd
  have ha' := ((Nat.coprime_primes ha hb).mpr hab).pow 2 2
  have hb' := ((Nat.coprime_primes ha hc).mpr hac).pow 2 2
  have hc' := ((Nat.coprime_primes hb hc).mpr hbc).pow 2 2
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← Int.natAbs_dvd_natAbs,
    Int.natAbs_natCast, mul_pow, mul_pow]
  exact (Nat.coprime_mul_iff_left.mpr ⟨hb',hc'⟩).mul_dvd_of_dvd_of_dvd
    (ha'.mul_dvd_of_dvd_of_dvd (h a ea) (h b eb)) (h c ec)

def window (L : ℕ) := Icc (-(L : ℤ)) (L : ℤ)

theorem window_card (L : ℕ) : (window L).card = 2*L+1 := by
  rw [window, Int.card_Icc]
  omega

theorem bounds {L : ℕ} (hq : 0 < q) (h : v.natAbs ≤ L*q^2) :
    v / (q:ℤ)^2 ∈ window L := by
  have hq' : 0 < (q:ℤ)^2 := by positivity
  have h' : |v| ≤ (L:ℤ)*q^2 := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast h
  obtain ⟨hl,hu⟩ := abs_le.mp h'
  apply mem_Icc.mpr
  rw [Int.le_ediv_iff_mul_le hq',neg_mul, Int.le_iff_lt_add_one (b := (L : ℤ)),
    Int.ediv_lt_iff_lt_mul hq', add_mul, one_mul]
  exact ⟨hl, by linarith⟩

/-- This exponent also covers the shorter-modulus range in D05. -/
def fibreExponent (κ : ℝ) := max κ (3-κ)

def radius (H κ C : ℝ) : ℕ := ⌈C^3 * H^(fibreExponent κ - κ)⌉₊

theorem normalized (hH : 1 ≤ H) (hC : 1 ≤ C)
    (h : Conditions H κ δ σ C q (d,u,v)) :
    v.natAbs ≤ radius H κ C * q^2 := by
  have hc : 0 < C := by linarith
  have h₀ : 0 < H := by linarith
  have hq : H^κ ≤ (q:ℝ)*C := (div_le_iff₀ hc).mp h.lower
  let L := H^(fibreExponent κ - κ)
  have hL : 0 < L := rpow_pos_of_pos h₀ _
  have he : H^3 ≤ L*(H^κ)^2 := by
    unfold L
    rw [← rpow_mul_natCast h₀.le,← rpow_add h₀,← rpow_natCast H 3]
    apply rpow_le_rpow_of_exponent_le hH
    push_cast
    linarith [show 3-κ ≤ fibreExponent κ from le_max_right _ _]
  have hv : (v.natAbs:ℝ) ≤ C*H^3 := h.v_bound
  have hw : (v.natAbs:ℝ) ≤ (radius H κ C:ℝ) * q^2 := calc
    _ ≤ C*(L*(H^κ)^2) := hv.trans (mul_le_mul_of_nonneg_left he hc.le)
    _ ≤ C*(L*((q:ℝ)*C)^2) := by gcongr
    _ = (C^3*L)*(q:ℝ)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (sq_nonneg _)
  exact_mod_cast hw

def residueRoots (p : ℕ) [Fact p.Prime] (d u : ℤ) :=
  (univ : Finset (ZMod (p^2))).filter (fun z => R (d : ZMod (p^2)) u z = 0)

theorem residue_mem [Fact p.Prime] (h : Imposed (d,u,v) q) (hp : p ∣ q) :
    (v : ZMod (p^2)) ∈ residueRoots p d u := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [← cast_R, ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_pow]
  exact h.square hp

def fibreSize (H κ C : ℝ) : ℕ := 27 * (2 * radius H κ C + 1)

theorem fixed_fibre (hH : 1 ≤ H) (hC : 1 ≤ C)
    (hσ : 5 ≤ H^σ) (V : Finset ℤ)
    (h : ∀ v ∈ V, Conditions H κ δ σ C q (d,u,v)) :
    V.card ≤ fibreSize H κ C := by
  rcases V.eq_empty_or_nonempty with he|⟨v,hv⟩
  · simp [he]
  obtain ⟨a,b,c,rfl,ha,hb,hc,hab,hac,hbc,la,lb,lc⟩ := (h _ hv).factors.product
  let : Fact a.Prime := ⟨ha⟩
  let : Fact b.Prime := ⟨hb⟩
  let : Fact c.Prime := ⟨hc⟩
  have da : a ∣ a*b*c := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have db : b ∣ a*b*c := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have dc : c ∣ a*b*c := dvd_mul_left _ _
  have hq : 0 < a*b*c := Nat.mul_pos (Nat.mul_pos ha.pos hb.pos) hc.pos
  let G := residueRoots a d u ×ˢ residueRoots b d u ×ˢ residueRoots c d u ×ˢ window (radius H κ C)
  let F (v : ℤ) : ZMod (a^2) × ZMod (b^2) × ZMod (c^2) × ℤ :=
    (v,v,v,v / (↑(a*b*c:ℕ) : ℤ)^2)
  have hcard : V.card ≤ G.card := by
    refine card_le_card_of_injOn F ?_ ?_
    · intro w hw
      have hi := (h _ hw).toImposed
      exact mem_product.mpr ⟨residue_mem hi da, mem_product.mpr ⟨residue_mem hi db,
        mem_product.mpr ⟨residue_mem hi dc, bounds hq (normalized hH hC (h _ hw))⟩⟩⟩
    · intro x _ y _ he
      simp only [F, Prod.mk.injEq] at he
      have ht := three_coprime ha hb hc hab hac hbc he.1 he.2.1 he.2.2.1
      rw [ZMod.intCast_eq_intCast_iff', Nat.cast_pow] at ht
      exact (Int.emod_add_mul_ediv x ((↑(a*b*c:ℕ) : ℤ)^2)).symm.trans
        (by rw [ht,he.2.2.2,Int.emod_add_mul_ediv])
  have small {p : ℕ} [Fact p.Prime] (hp : p.Prime) (lp : H^σ ≤ p) (hd : p ∣ a*b*c) :
      (residueRoots p d u).card ≤ 3 :=
    roots_card_int (by exact_mod_cast hσ.trans lp) d u ((h _ hv).unit _ hp hd)
  refine hcard.trans ?_
  simp only [G,card_product,window_card,fibreSize]
  have he := Nat.mul_le_mul (small ha la da) (Nat.mul_le_mul (small hb lb db)
    (Nat.mul_le_mul_right (2 * radius H κ C + 1) (small hc lc dc)))
  exact he.trans_eq (by ring)

def fibreConstant (C : ℝ) : ℝ := 27 * (2 * C^3 + 3)

theorem fibre_size_le (hH : 1 ≤ H) (hC : 1 ≤ C) (κ : ℝ) :
    (fibreSize H κ C : ℝ) ≤ H^(fibreExponent κ - κ)*fibreConstant C := by
  have h₀ : 0 < H := by linarith
  have hc : 0 < C := by linarith
  have he : κ ≤ fibreExponent κ := le_max_left _ _
  have hr : (radius H κ C:ℝ) ≤ C^3 * H^(fibreExponent κ-κ) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have h₁ : 1 ≤ H^(fibreExponent κ-κ) := one_le_rpow hH (sub_nonneg.mpr he)
  unfold fibreSize fibreConstant
  push_cast
  linarith

end BeyondBox.SquareTail
