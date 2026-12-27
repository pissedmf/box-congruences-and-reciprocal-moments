module

public import BeyondBox.TwistLogTest.Data

/-!
# Pairwise coprimality of the four shifted factors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLogTest

structure Separated (v : Quad) : Prop where
  ab : v.1.Coprime v.2.1
  ac : v.1.Coprime v.2.2.1
  ad : v.1.Coprime v.2.2.2
  bc : v.2.1.Coprime v.2.2.1
  bd : v.2.1.Coprime v.2.2.2
  cd : v.2.2.1.Coprime v.2.2.2
  six : (modulus v).Coprime 6

lemma Primitive.separated {W u b : ℕ} (hp : Primitive W u b) (hW : SmallMod W) :
    Separated (factors u b) := by
  have h0 : 0 ∈ offsets := by decide
  have h4 : 4 ∈ offsets := by decide
  have h6 : 6 ∈ offsets := by decide
  have h12 : 12 ∈ offsets := by decide
  have hz (k) (hk : k ∈ offsets) (hne : 0 ≠ k) : b.Coprime (b+k*u) := by
    simpa only [zero_mul,add_zero] using hp.cop_distinct hW h0 hk hne
  have h : b.Coprime 6 := by simpa using hp.cop_six hW h0
  exact ⟨hz _ h4 (by decide),hz _ h6 (by decide),hz _ h12 (by decide),
    hp.cop_distinct hW h4 h6 (by decide), hp.cop_distinct hW h4 h12 (by decide),
    hp.cop_distinct hW h6 h12 (by decide),
    ((h.mul_left (hp.cop_six hW h4)).mul_left (hp.cop_six hW h6)).mul_left
      (hp.cop_six hW h12)⟩

lemma Separated.of_dvd {x y : Quad} (h : Separated y)
    (ha : x.1 ∣ y.1) (hb : x.2.1 ∣ y.2.1)
    (hc : x.2.2.1 ∣ y.2.2.1) (hd : x.2.2.2 ∣ y.2.2.2) :
    Separated x :=
  ⟨h.ab.of_dvd ha hb,h.ac.of_dvd ha hc,h.ad.of_dvd ha hd,
    h.bc.of_dvd hb hc,h.bd.of_dvd hb hd,h.cd.of_dvd hc hd,
    h.six.of_dvd_left (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul ha hb) hc) hd)⟩

lemma Separated.sf_prod {v : Quad} (h : Separated v) (hv : sf v) :
    Squarefree (6*modulus v) := by
  obtain ⟨ha,hb,hc,hd⟩ := hv
  refine (Nat.squarefree_mul h.six.symm).mpr ⟨?_, ?_⟩
  · exact (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr
      ⟨Nat.squarefree_two,(by decide : Nat.Prime 3).prime.squarefree⟩
  refine (Nat.squarefree_mul ((h.ad.mul_left h.bd).mul_left h.cd)).mpr ⟨?_,hd⟩
  refine (Nat.squarefree_mul (h.ac.mul_left h.bc)).mpr ⟨?_,hc⟩
  exact (Nat.squarefree_mul h.ab).mpr ⟨ha,hb⟩

lemma Primitive.sf_quotient {W u b : ℕ} {v : Quad} (hp : Primitive W u b)
    (hW : SmallMod W) (hf : fits v u b) (hs : sf (quotients v u b)) :
    Squarefree (6 * modulus (quotients v u b)) := by
  obtain ⟨h1,h2,h3,h4⟩ := hf
  exact Separated.sf_prod ((hp.separated hW).of_dvd (Nat.div_dvd_of_dvd h1)
    (Nat.div_dvd_of_dvd h2) (Nat.div_dvd_of_dvd h3) (Nat.div_dvd_of_dvd h4)) hs

lemma slots_coprime {W u b : ℕ} {v : Quad} (hW : SmallMod W)
    (hp : Primitive W u b) (hf : fits v u b) :
    b.Coprime (v.2.1*v.2.2.1*v.2.2.2) ∧
    (b+4*u).Coprime (v.1*v.2.2.1*v.2.2.2) ∧
    (b+6*u).Coprime (v.1*v.2.1*v.2.2.2) ∧
    (b+12*u).Coprime (v.1*v.2.1*v.2.2.1) := by
  obtain ⟨h1,h2,h3,h4⟩ := hf
  have ha := (dvd_pow_self _ two_ne_zero).trans h1
  have hb := (dvd_pow_self _ two_ne_zero).trans h2
  have hc := (dvd_pow_self _ two_ne_zero).trans h3
  have hd := (dvd_pow_self _ two_ne_zero).trans h4
  have h := hp.separated hW
  exact ⟨((h.ab.of_dvd_right hb).mul_right (h.ac.of_dvd_right hc)).mul_right
      (h.ad.of_dvd_right hd),
    ((h.ab.symm.of_dvd_right ha).mul_right (h.bc.of_dvd_right hc)).mul_right
      (h.bd.of_dvd_right hd),
    ((h.ac.symm.of_dvd_right ha).mul_right (h.bc.symm.of_dvd_right hb)).mul_right
      (h.cd.of_dvd_right hd),
    ((h.ad.symm.of_dvd_right ha).mul_right (h.bd.symm.of_dvd_right hb)).mul_right
      (h.cd.symm.of_dvd_right hc)⟩

end BeyondBox.TwistLogTest
