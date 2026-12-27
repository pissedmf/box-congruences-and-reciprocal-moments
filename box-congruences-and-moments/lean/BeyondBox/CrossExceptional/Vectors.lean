module

public import BeyondBox.CrossExceptional.Budget

/-!
# Primitive vectors grouped by the common factor
-/

@[expose] public section

noncomputable section

open Finset Filter Real BeyondBox.CrossBase BeyondBox.TwistAsymptotic
open scoped Classical

namespace BeyondBox.CrossExceptional


open BeyondBox.CrossSmall BeyondBox.GranvilleTwists

variable {A B : ℤ} {K L M : ℝ} {P g : ℕ} {s : Scale}

def volume (s : Scale) (M : ℝ) := s.t^62 * M^2

def factors (s : Scale) (P : ℕ) (M : ℝ) := Icc 1 ⌊C P * volume s M⌋₊

theorem volume_le (hM : M ≤ s.t^270) (hm : 1 ≤ M) :
    volume s M ≤ s.t^602 := by
  have ht := tpos s
  have hm' := zero_le_one.trans hm
  unfold volume
  rw [show (602:ℕ) = 62 + 270 * 2 by decide,pow_add,pow_mul]
  gcongr

theorem full_le (D : Budget A B K P s.t L) (hm : 1 ≤ M) (hM : M ≤ s.t^270) :
    C P * volume s M ≤ s.t^1000 := by
  have ht := tpos s
  have hv : 0 ≤ volume s M := by unfold volume; positivity
  refine (mul_le_mul (C_le D.threshold) (volume_le hM hm) hv ht.le).trans ?_
  rw [← pow_succ']
  exact pow_le_pow_right₀ s.start (by decide)

theorem factors_card (D : Budget A B K P s.t L) :
    ((factors s P M).card:ℝ) ≤ L^4 * volume s M := by
  have ht := tpos s
  have hv : 0 ≤ volume s M := by unfold volume; positivity
  rw [factors,Nat.card_Icc,Nat.add_sub_cancel]
  refine (Nat.floor_le (mul_nonneg (by unfold C; positivity) hv)).trans ?_
  exact mul_le_mul_of_nonneg_right (D.small.trans (le_self_pow₀ D.one (by decide))) hv

theorem factors_harmonic (D : Budget A B K P s.t L) (hm : 1 ≤ M) (hM : M ≤ s.t^270) :
    (∑ g ∈ factors s P M, (g:ℝ)⁻¹) ≤ L^4 := by
  have hh := harmonic_floor_le_one_add_log (s.t^1000) (one_le_pow₀ s.start)
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  refine le_trans ?_ (hh.trans (D.harmonic.trans (pow_le_pow_right₀ D.one (by decide))))
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
  exact Icc_subset_Icc le_rfl (Nat.floor_mono (full_le D hm hM))

/-- Include exactly the primitive vectors arising from a short resonance.
This predicate may quantify over all triples. Its finiteness follows below. -/
def relevant (A B : ℤ) (P : ℕ) (s : Scale) (M : ℝ) (g : ℕ) : Set (ℤ × ℤ) :=
  {v | ∃ z p w m, Good A B P s z ∧ Witness A B P s z p M w g v m}

theorem witness_size (hm : 1 ≤ M)
    {z : Triple} {p m : ℕ} {w : ℤ × ℕ} {v : ℤ × ℤ}
    (h : Witness A B P s z p M w g v m) :
    |(w.1:ℝ)| ≤ C P * volume s M ∧ (w.2:ℝ) ≤ C P * volume s M := by
  have ht := tpos s
  have hc : 0 ≤ C P := by unfold C; positivity
  unfold volume
  rw [← mul_assoc]
  exact ⟨h.xle.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ s.start (by decide)) hc) (sq_nonneg _)),
    h.yle.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hm (by decide)) (by positivity))⟩

theorem witness_scale {z : Triple} {p m : ℕ} {w : ℤ × ℕ} {v : ℤ × ℤ}
    (h : Witness A B P s z p M w g v m) :
    |(w.1:ℝ)| = |(v.1:ℝ)| * g ∧ (w.2:ℝ) = |(v.2:ℝ)| * g := by
  have hr := congrArg (fun x : ℤ => (x:ℝ)) h.right
  have hv : 0 ≤ (v.2:ℝ) := by exact_mod_cast h.vpos.le
  push_cast at hr
  rw [h.left,Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_nonneg (Nat.cast_nonneg g),
    abs_of_nonneg hv,mul_comm (g:ℝ),hr,mul_comm (g:ℝ)]
  exact ⟨rfl,rfl⟩

theorem witness_factor (hm : 1 ≤ M)
    {z : Triple} {p m : ℕ} {w : ℤ × ℕ} {v : ℤ × ℤ}
    (h : Witness A B P s z p M w g v m) : g ∈ factors s P M := by
  have hv : (1:ℝ) ≤ v.2 := by exact_mod_cast h.vpos
  have hy := (witness_size hm h).2
  rw [(witness_scale h).2] at hy
  exact mem_Icc.mpr ⟨h.gpos,Nat.le_floor ((le_mul_of_one_le_left (Nat.cast_nonneg _)
    (hv.trans (le_abs_self _))).trans hy)⟩

theorem vector_cost (D : Budget A B K P s.t L) (hP : 0 < P) (hm : 1 ≤ M)
    (hM : M ≤ s.t^270) (hg : 0 < g) (S : Finset (ℤ × ℤ))
    (hS : ∀ v ∈ S, v ∈ relevant A B P s M g) :
    (S.card:ℝ) ≤ L^4*(1 + volume s M ^ 2 / ((g:ℝ)*s.R)) := by
  have ht := tpos s
  have hr : 0 < s.R := (pow_pos ht _).trans_le s.r
  have hc := C_pos hP
  have hl := D.pos
  have hg' : (0:ℝ) < g := by exact_mod_cast hg
  have hm' := zero_lt_one.trans_le hm
  have hv : 0 < volume s M := by unfold volume; positivity
  have hb : C P * volume s M / g ≤ C P * s.t^1000 :=
    (div_le_self (by positivity) (by exact_mod_cast hg : (1:ℝ) ≤ g)).trans
      (mul_le_mul_of_nonneg_left ((volume_le hM hm).trans
        (pow_le_pow_right₀ s.start (by decide))) hc.le)
  refine (D.radical _ (s.R/g) (by positivity) hb (by positivity) S ?_).trans ?_
  · intro v hx
    obtain ⟨z,p,w,m,hz,h⟩ := hS v hx
    obtain ⟨hx',hy'⟩ := witness_size hm h
    obtain ⟨he,hf⟩ := witness_scale h
    have hn : TwistKummer.binary A B v.1 v.2 ≠ 0 := mul_ne_zero h.vpos.ne' h.vnz
    refine ⟨h.prim,hn,(le_div_iff₀ hg').mpr (he.ge.trans hx'),
      (le_div_iff₀ hg').mpr (hf.ge.trans hy'),(div_le_iff₀ hg').mpr ?_⟩
    rw [mul_comm, ← Nat.cast_mul]
    exact hz.q.trans (Nat.cast_le.mpr (h.qle.trans (Nat.mul_le_mul_left _
      (Nat.le_of_dvd (part_pos hn) ((sq_dvd_iff hn m).mp h.sq)))))
  · let u := volume s M ^ 2 / ((g:ℝ)*s.R)
    have hu : 0 ≤ u := by unfold u; positivity
    have he : (C P * volume s M / g)^2 / (s.R/g) = C P^2 * u := by
      unfold u
      field_simp
    rw [he]
    calc
      _ ≤ L * (L^2 + L^2 * u) := by
        have := D.small
        have := one_le_pow₀ D.one (n := 2)
        gcongr
      _ = L^3 * (1 + u) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ D.one (by decide)) (by positivity)

def vectors (A B : ℤ) (P : ℕ) (s : Scale) (M : ℝ) (g : ℕ) : Finset (ℤ × ℤ) :=
  if h : (relevant A B P s M g).Finite then h.toFinset else ∅

theorem mem_vectors (D : Budget A B K P s.t L) (hP : 0 < P) (hm : 1 ≤ M)
    (hM : M ≤ s.t^270) (hg : 0 < g) {v : ℤ × ℤ} :
    v ∈ vectors A B P s M g ↔ v ∈ relevant A B P s M g := by
  have h := RadicalBound.finite_of_card_bound (vector_cost D hP hm hM hg)
  rw [vectors,dite_eq_left h]
  exact h.mem_toFinset

end BeyondBox.CrossExceptional
