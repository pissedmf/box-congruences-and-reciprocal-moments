module

public import BeyondBox.CrossCensus.Rates
public import BeyondBox.CrossCensus.Basic
public import BeyondBox.CrossPrime.Main

/-!
# The three families of rejections and the resulting arithmetic conditions
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossCensus

open BeyondBox.CrossBase BeyondBox.TwistAsymptotic

variable {A B : ℤ} {K : ℝ} {L P p : ℕ} {s : Scale} {z : Triple} {x : Row}

def rejected (A B : ℤ) (K : ℝ) (s : Scale) (L P : ℕ) (z : Triple) :=
  ((z.j * z.q).primeFactors.biUnion (divides K s P z)) ∪
    ((primes L (s.t^5)).biUnion (squares A B K s P z)) ∪
    ((primes L (s.t^270)).biUnion (common K s P z))

private lemma not_small (h : Test K s P z.j z.θ 1 1 z.q x) (hp : p.Prime)
    (ha : p ∣ x.1) : ¬p ∣ P := by
  intro hd
  have hd' : (p:ℤ) ∣ (P:ℤ) := by exact_mod_cast hd
  have ha' : (p:ℤ) ∣ (x.1:ℤ) := by exact_mod_cast ha
  have hu : (p:ℤ) ∣ 1 := by
    simpa using dvd_sub ha' (hd'.trans h.unit)
  exact hp.not_dvd_one (by exact_mod_cast hu)

private lemma coprime (hz : Good A B P s z) (h : Test K s P z.j z.θ 1 1 z.q x)
    (he : x ∉ (z.j*z.q).primeFactors.biUnion (divides K s P z)) :
    z.q.Coprime (b z x) ∧ z.j.Coprime x.1 := by
  have hn : z.j * z.q ≠ 0 := (mul_pos (jpos hz) (qpos hz)).ne'
  have hu : P ∣ x.2 := by simpa using h.vdvd
  have hc : z.q.Coprime x.2 := by
    refine Nat.coprime_of_dvd fun p hp hd hd' => he ?_
    refine mem_biUnion.mpr ⟨p,hp.mem_primeFactors (hd.trans (dvd_mul_left _ _)) hn,?_⟩
    rw [divides,ite_eq_left hd,mem_rows]
    exact ⟨h.toInBox,h.rdvd,((pq_cop hz).symm.of_dvd_left hd).mul_dvd_of_dvd_of_dvd hd' hu,
      h.unit,h.cong⟩
  refine ⟨Nat.coprime_mul_iff_right.mpr ⟨hz.cop.symm,hc.pow_right 2⟩,?_⟩
  refine Nat.coprime_of_dvd fun p hp hd hd' => he ?_
  refine mem_biUnion.mpr ⟨p,hp.mem_primeFactors (hd.trans (dvd_mul_right _ _)) hn,?_⟩
  rw [divides,ite_eq_right (hp.coprime_iff_not_dvd.mp (hz.cop.of_dvd_left hd)),mem_rows]
  exact ⟨h.toInBox,hd',h.vdvd,h.unit,h.cong⟩

theorem regular (hPL : P = primorial L) (hz : Good A B P s z)
    (hx : x ∈ base K s P z) (he : x ∉ rejected A B K s L P z) :
    Regular A B K P s z x := by
  have h := mem_rows.mp hx
  obtain ⟨hc,hj⟩ := coprime hz h (fun hd => he <|
    mem_union.mpr (.inl (mem_union.mpr (.inl hd))))
  have ht := one_pos.trans_le s.start
  refine ⟨h,hc,hj,?_,?_⟩
  · intro p hp hb hf hs
    by_cases hv : p ≤ L
    · have hd : p ∣ P := hPL ▸ (small_prime hp).mpr hv
      exact CrossPrime.small hp hd h
        ((dvd_pow (dvd_mul_right (p:ℤ) (z.q:ℤ)) (by decide : 2 ≠ 0)).trans hs)
    apply he
    refine mem_union.mpr (.inl (mem_union.mpr (.inr ?_)))
    exact mem_biUnion.mpr ⟨p,(mem_primes (by positivity)).mpr ⟨hp,lt_of_not_ge hv,hb⟩,
      mem_filter.mpr ⟨hx,hf,hs⟩⟩
  · intro p hp hb ha
    have h1 : p.Coprime z.j :=
      hp.coprime_iff_not_dvd.mpr fun hd =>
        hp.coprime_iff_not_dvd.mp (hj.of_dvd_left hd) ha.1
    have h2 : p.Coprime z.q :=
      hp.coprime_iff_not_dvd.mpr fun hd =>
        hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hd)
          ((dvd_pow_self p (by decide : 2 ≠ 0)).trans
            ((pow_dvd_pow_of_dvd ha.2 2).trans (dvd_mul_left _ _)))
    have hjq := Nat.coprime_mul_iff_right.mpr ⟨h1,h2⟩
    have hnp := not_small h hp ha.1
    have hpl : L < p := lt_of_not_ge fun hl => hnp (hPL ▸ (small_prime hp).mpr hl)
    refine ⟨hjq,?_⟩
    by_contra hnr
    apply he
    refine mem_union.mpr (.inr (mem_biUnion.mpr
      ⟨p,(mem_primes (by positivity)).mpr ⟨hp,hpl,hb⟩,?_⟩))
    rw [common,ite_eq_left ⟨hjq,hnr⟩,mem_rows]
    exact ⟨h.toInBox,ha.1,(hp.coprime_iff_not_dvd.mpr hnp).mul_dvd_of_dvd_of_dvd
      ha.2 (by simpa using h.vdvd),h.unit,h.cong⟩

end BeyondBox.CrossCensus
