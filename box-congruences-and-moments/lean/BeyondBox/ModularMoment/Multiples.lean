module

public import BeyondBox.ModularMoment.Bad
public import BeyondBox.Drift.Sweep

/-!
# Multiples in moving bands and the exceptional residues
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.ModularMoment.Pair

open Hyperbola
open scoped Topology

open Arc

variable {R N u L : ℝ} {q H d : ℕ}

def multiples (d : ℕ) (u L : ℝ) :=
  (integers u (u+L)).filter fun c => (d:ℤ) ∣ c

theorem multiples_bound (hd : 0 < d) (u : ℝ) (hL : 0 ≤ L) :
    |((multiples d u L).card:ℝ) - L/d| ≤ 1 := by
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd
  have hm : (multiples d u L).card = (integers (u/d) ((u+L)/d)).card := by
    symm
    apply card_bij (fun b _ => (d:ℤ)*b)
    · intro b hb
      refine mem_filter.mpr ⟨?_,dvd_mul_right _ _⟩
      rw [mem_integers,Set.mem_Ico,div_le_iff₀ hp,lt_div_iff₀ hp] at hb
      rwa [mem_integers,Set.mem_Ico,Int.cast_mul,Int.cast_natCast,mul_comm (d:ℝ)]
    · exact fun _ _ _ _ he => mul_left_cancel₀ (by positivity : (d:ℤ) ≠ 0) he
    · intro c hc
      obtain ⟨hc,⟨b,rfl⟩⟩ := mem_filter.mp hc
      refine ⟨b,?_,rfl⟩
      rw [mem_integers,Set.mem_Ico,Int.cast_mul,Int.cast_natCast,mul_comm (d:ℝ)] at hc
      rwa [mem_integers,Set.mem_Ico,div_le_iff₀ hp,lt_div_iff₀ hp]
  rw [hm,← Drift.phi_card d u hL]
  exact Drift.phi_error d u L

theorem band_size (s : Supply R N q H) (u : ℝ) (hL : 0 ≤ L) (hl : L ≤ R*q/N) :
    ((integers u (u+L)).card:ℝ) ≤ 2*R*q/N := by
  have hn := zero_lt_one.trans_le s.site
  have h : 1 ≤ R*q/N := (one_le_div hn).mpr
    (s.n_le.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) s.large))
  refine (upper_count (le_add_of_nonneg_right hL)).trans ?_
  rw [mul_assoc 2, mul_div_assoc 2]
  linarith

theorem sparse_band (s : Supply R N q H) (u : ℝ) (hL : 0 ≤ L) (hl : L ≤ R*q/N) :
    (((integers u (u+L)).filter fun c => ¬ (common c q:ℝ) ≤ R^8).card:ℝ)
      ≤ 2*(q:ℝ)/(N*R^6) := by
  let D := q.divisors.filter (fun d : ℕ => R^8 < (d:ℝ))
  let B := (integers u (u+L)).filter fun c => ¬ (common c q:ℝ) ≤ R^8
  have hs : B ⊆ D.biUnion (fun d => multiples d u L) := by
    intro c hc
    obtain ⟨hi,hj⟩ := mem_filter.mp hc
    refine mem_biUnion.mpr ⟨common c q,?_,mem_filter.mpr ⟨hi,left_dvd c q⟩⟩
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨right_dvd c q,s.pos.ne'⟩,lt_of_not_ge hj⟩
  have hn := zero_lt_one.trans_le s.site
  have hr := zero_lt_one.trans_le s.large
  have he : 1 ≤ (q:ℝ)/(N*R^7) := by
    rw [one_le_div (by positivity),mul_comm]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ s.large (by decide : 7 ≤ (8:ℕ)))
      hn.le).trans s.lower
  have hm (d) (hd : d ∈ D) : ((multiples d u L).card:ℝ) ≤ 2*((q:ℝ)/(N*R^7)) := by
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    have hi : L/d ≤ (q:ℝ)/(N*R^7) :=
      ((div_le_div_of_nonneg_left hL (by positivity) h.le).trans
        (div_le_div_of_nonneg_right hl (by positivity))).trans_eq (by field_simp)
    linarith only [he,hi,(abs_le.mp (multiples_bound (Nat.pos_of_mem_divisors hd) u hL)).2]
  have hv := Nat.cast_le (α:=ℝ) |>.mpr ((card_le_card hs).trans card_biUnion_le)
  rw [Nat.cast_sum] at hv
  refine hv.trans ((sum_le_card_nsmul _ _ _ hm).trans ?_)
  rw [nsmul_eq_mul]
  have hc : (D.card:ℝ) ≤ R :=
    (Nat.cast_le.mpr (card_filter_le _ _)).trans (s.divisors (dvd_refl _))
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by field_simp)

end BeyondBox.ModularMoment.Pair
