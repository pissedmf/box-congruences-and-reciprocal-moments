module

public import BeyondBox.CrossDistribution.Intervals
public import BeyondBox.CrossDistribution.Lift

/-!
# The exact fiber cardinality of the divisibility tests
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.CrossBase
open scoped Classical

namespace BeyondBox.CrossDistribution

namespace Lift

variable {P j θ r v n : ℕ} {K : ℝ} {s : Scale} (l : Lift P j θ r v n)

def phase (z : ℕ) := l.leading * (z:ℝ)^2 + l.offset

def number (z : ℕ) (y : ℤ) := modulus P r n * y + l.residue z

private theorem number_eq (hp : 0 < P) (hr : 0 < r) (hn : 0 < n) (z : ℕ) (y : ℤ) :
    (l.number z y:ℝ) / ((r:ℝ)*P*(n:ℝ)^2) = (y:ℝ) + l.phase z := by
  unfold number modulus residue phase leading offset
  push_cast
  field_simp

theorem slice_iff (hp : 0 < P) (hr : 0 < r) (hn : 0 < n) (Y : ℝ) (z : ℕ) (y : ℤ) :
    y ∈ slice (Y / ((r:ℝ)*P*(n:ℝ)^2)) (l.phase z) ↔
      Y ≤ (l.number z y:ℝ) ∧ (l.number z y:ℝ) < 2*Y := by
  have hd : 0 < (r:ℝ)*P*(n:ℝ)^2 := by positivity
  rw [mem_slice, ← l.number_eq hp hr hn, ← mul_div_assoc,
    div_le_div_iff_of_pos_right hd, div_lt_div_iff_of_pos_right hd]

private theorem coord {z : ℕ} (hs : z ∈ block (s.W / ((v:ℝ)*P))) (hp : 0 < P)
    (hv : 0 < v) : s.W ≤ ((v*P*z:ℕ):ℝ) ∧ ((v*P*z:ℕ):ℝ) < 2*s.W := by
  have h := mem_block.mp hs
  rw [div_le_iff₀ (by positivity), ← mul_div_assoc, lt_div_iff₀ (by positivity)] at h
  push_cast
  rw [mul_comm ((v:ℝ)*P)]
  exact h

private theorem row_iff (hp : 0 < P) (hr : 0 < r) (hv : 0 < v) (hn : 0 < n)
    (hc : r.Coprime P) (hg : (r*P).Coprime n) (a : ℕ) {z : ℕ}
    (hz : z ∈ block (s.W / ((v:ℝ)*P))) :
    Test K s P j θ r v n (a,v*P*z) ↔
    ∃ y ∈ slice (K*s.H / ((r:ℝ)*P*(n:ℝ)^2)) (l.phase z), (a:ℤ) = l.number z y := by
  have hu := coord hz hp hv
  constructor
  · intro h
    have hq : (n:ℤ)^2 ∣ (a:ℤ) - (θ:ℤ)*j*((v:ℤ)*P*z)^2 := by
      simpa only [Nat.cast_mul] using h.cong
    obtain ⟨y,he⟩ := (l.iff_residue hc hg a z).mpr ⟨h.rdvd,h.unit,hq⟩
    have ha : (a:ℤ) = l.number z y := sub_eq_iff_eq_add.mp he
    refine ⟨y,(l.slice_iff hp hr hn _ _ _).mpr ?_,ha⟩
    rw [← ha,Int.cast_natCast]
    exact ⟨h.a,h.alt⟩
  rintro ⟨y,hy,ha⟩
  have hh := (l.slice_iff hp hr hn _ _ _).mp hy
  rw [← ha,Int.cast_natCast] at hh
  obtain ⟨hd,ht,hq⟩ := (l.iff_residue hc hg a z).mp ⟨y, sub_eq_iff_eq_add.mpr ha⟩
  exact ⟨⟨hh.1,hh.2,hu.1,hu.2⟩,hd,dvd_mul_right _ _,ht,by
    simpa only [Nat.cast_mul] using hq⟩

variable {S : Finset Row}

private theorem fiber (hp : 0 < P) (hr : 0 < r) (hv : 0 < v) (hn : 0 < n)
    (hc : r.Coprime P) (hg : (r*P).Coprime n) (hK : 0 < K)
    (hS : ∀ x, x ∈ S ↔ Test K s P j θ r v n x) {z : ℕ}
    (hz : z ∈ block (s.W / ((v:ℝ)*P))) :
    (S.filter fun x => x.2 / (v*P) = z).card =
      (slice (K*s.H / ((r:ℝ)*P*(n:ℝ)^2)) (l.phase z)).card := by
  let A (y : ℤ) := (l.number z y).toNat
  have ha (y) (hy : y ∈ slice (K*s.H / ((r:ℝ)*P*(n:ℝ)^2)) (l.phase z)) :
      (A y:ℤ) = l.number z y := by
    have hh := (l.slice_iff hp hr hn _ _ _).mp hy
    have hpos := (show 0 ≤ K*s.H by unfold Scale.H; positivity).trans hh.1
    exact Int.toNat_of_nonneg (by exact_mod_cast hpos)
  symm
  apply card_bij (fun y _ => (A y,v*P*z))
  · intro y hy
    exact mem_filter.mpr ⟨(hS _).mpr ((l.row_iff hp hr hv hn hc hg _ hz).mpr
      ⟨y,hy,ha y hy⟩), Nat.mul_div_cancel_left _ (by positivity)⟩
  · intro y hy y' hy' he
    have he' : l.number z y = l.number z y' := by
      rw [← ha y hy, ← ha y' hy', show A y = A y' from congrArg Prod.fst he]
    exact mul_left_cancel₀ (show modulus P r n ≠ 0 by unfold modulus; positivity)
      (add_right_cancel he')
  rintro ⟨a,u⟩ hu
  obtain ⟨h,hz'⟩ := mem_filter.mp hu
  have he : u = v*P*z := by
    rw [← hz']
    exact (Nat.mul_div_cancel' ((hS _).mp h).vdvd).symm
  subst u
  obtain ⟨y,hy,hx⟩ := (l.row_iff hp hr hv hn hc hg a hz).mp ((hS _).mp h)
  refine ⟨y,hy,Prod.ext ?_ rfl⟩
  change A y = a
  rw [show A y = (l.number z y).toNat from rfl, ← hx, Int.toNat_natCast]

theorem rows_eq (hp : 0 < P) (hr : 0 < r) (hv : 0 < v) (hn : 0 < n)
    (hc : r.Coprime P) (hg : (r*P).Coprime n) (hK : 0 < K)
    (hS : ∀ x, x ∈ S ↔ Test K s P j θ r v n x) :
    (S.card:ℝ) = ∑ z ∈ block (s.W / ((v:ℝ)*P)),
      ((slice (K*s.H / ((r:ℝ)*P*(n:ℝ)^2)) (l.phase z)).card:ℝ) := by
  have hmap : Set.MapsTo (fun x : Row => x.2 / (v*P)) (S : Set Row)
      (block (s.W / ((v:ℝ)*P))) := by
    intro x hx
    have h := (hS x).mp hx
    have he : ((x.2/(v*P):ℕ):ℝ) * ((v:ℝ)*P) = x.2 := by
      exact_mod_cast Nat.div_mul_cancel h.vdvd
    apply mem_block.mpr
    rw [div_le_iff₀ (by positivity), ← mul_div_assoc,lt_div_iff₀ (by positivity),he]
    exact ⟨h.u,h.ult⟩
  rw [card_eq_sum_card_fiberwise hmap,Nat.cast_sum]
  exact sum_congr rfl fun _ hz => congrArg Nat.cast (l.fiber hp hr hv hn hc hg hK hS hz)

end Lift

end BeyondBox.CrossDistribution
