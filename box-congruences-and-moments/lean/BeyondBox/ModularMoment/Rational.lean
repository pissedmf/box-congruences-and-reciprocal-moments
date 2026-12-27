module

public import BeyondBox.ModularMoment.Aggregate
public import BeyondBox.Limit.Shadow

/-!
# Uniformity on all short arcs at a reduced rational rotation
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.ModularMoment.Pair

open Hyperbola
open scoped Topology

open Arc

variable {r : ℚ} {u c N R A B : ℝ} {q H : ℕ}

theorem transfer_arc (r : ℚ) (u c : ℝ) (i j : ℕ) :
    inside r u (c/N) (i*j) ↔ ∃ h ∈ integers (u*r.den) (u*r.den+c*r.den/N),
      Hyperbola.congr r.num h r.den (i,j) := by
  have hp : 0 < (r.den:ℝ) := Nat.cast_pos.mpr r.den_pos
  have he (z : ℤ) :
      (r:ℝ) * ((i*j:ℕ):ℝ) - z =
        ((r.num*i*j-(r.den:ℤ)*z:ℤ):ℝ)/r.den := by
    rw [Rat.cast_def]
    push_cast
    field_simp
  have he' (z : ℤ) :
      (r:ℝ) * ((i*j:ℕ):ℝ) - z ∈ Set.Ico u (u+c/N) ↔
      r.num*i*j-(r.den:ℤ)*z ∈ integers (u*r.den) (u*r.den+c*r.den/N) := by
    rw [he, Set.mem_Ico,le_div_iff₀ hp,div_lt_iff₀ hp,
      mem_integers,Set.mem_Ico, add_mul,div_mul_eq_mul_div]
  constructor
  · rintro ⟨z,hz⟩
    refine ⟨_,(he' z).mp hz,?_⟩
    exact ⟨z,by simp⟩
  · rintro ⟨h,hh,z,hz⟩
    change r.num*i*j-h = (r.den:ℤ)*z at hz
    exact ⟨z,(he' z).mpr (by rwa [← hz,sub_sub_cancel])⟩

theorem unique {a h k : ℤ} {i j : ℕ} {L : ℝ} (hl : L ≤ (q:ℝ))
    (hh : h ∈ integers u (u+L)) (hk : k ∈ integers u (u+L))
    (hx : Hyperbola.congr a h q (i,j)) (hy : Hyperbola.congr a k q (i,j)) : h = k := by
  have hd : (q:ℤ) ∣ h-k := by simpa [Hyperbola.congr] using dvd_sub hy hx
  obtain ⟨h₁,h₂⟩ := mem_integers.mp hh
  obtain ⟨h₃,h₄⟩ := mem_integers.mp hk
  have he : |(h:ℝ)-k| < q := by rw [abs_lt]; constructor <;> linarith
  have hv : |h-k| < (q:ℤ) := by exact_mod_cast he
  rw [← Int.natCast_natAbs,Int.ofNat_lt] at hv
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hv))

theorem decomposition (u A B : ℝ) (hL : c*r.den/N ≤ (r.den:ℝ)) :
    ((Dilation.tile r u c N A B).card:ℝ) =
      ∑ h ∈ integers (u*r.den) (u*r.den+c*r.den/N),
        Hyperbola.count r.num h r.den 0 (A*N) 0 (B*N) := by
  simp only [Dilation.tile,Hyperbola.count,Hyperbola.box,domain,strip_zero,← sum_boole]
  rw [sum_comm]
  refine sum_congr rfl ?_
  rintro ⟨i,j⟩ _
  by_cases he : inside r u (c/N) (i*j)
  · rw [ite_eq_left he]
    obtain ⟨h,hh,hx⟩ := (transfer_arc r u c i j).mp he
    symm
    rw [sum_eq_single_of_mem h hh]
    · exact ite_eq_left hx
    intro k hk hne
    exact ite_eq_right fun hy => hne (unique hL hk hh hy hx)
  rw [ite_eq_right he]
  symm
  exact sum_eq_zero fun h hh => ite_eq_right fun hx =>
    he ((transfer_arc r u c i j).mpr ⟨h,hh,hx⟩)

theorem rational (s : Supply R N r.den H) (hc : 0 < c) (hc' : c ≤ R)
    (ha : 0 < A) (ha' : A ≤ R) (hb : 0 < B) (hb' : B ≤ R) (hN : R ≤ N) (u : ℝ) :
    |((Dilation.tile r u c N A B).card:ℝ)/N - c*(A*B)| ≤ 33/R^3 := by
  have hn := zero_lt_one.trans_le s.site
  have hp := r.den_pos
  have he : c*r.den/N ≤ (r.den:ℝ) := (div_le_iff₀ hn).mpr
    ((mul_le_mul_of_nonneg_right (hc'.trans hN) (Nat.cast_nonneg _)).trans_eq (mul_comm _ _))
  have ht := s.aggregate (reduced r) (u*r.den) (by positivity : 0 ≤ c*r.den/N)
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg _)) hn.le)
    (by positivity) (mul_le_mul_of_nonneg_right ha' hn.le)
    (by positivity) (mul_le_mul_of_nonneg_right hb' hn.le)
  rw [show A*N*(B*N)/r.den*(c*r.den/N)= N*(c*(A*B)) by field_simp] at ht
  rw [decomposition u A B he,div_sub' hn.ne',abs_div,abs_of_pos hn]
  exact (div_le_div_of_nonneg_right ht hn.le).trans_eq (by
    rw [div_right_comm, mul_div_cancel_right₀ _ hn.ne'])

end BeyondBox.ModularMoment.Pair
