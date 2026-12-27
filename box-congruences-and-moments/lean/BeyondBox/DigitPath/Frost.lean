module

public import BeyondBox.DigitPath.Route

/-!
# A stopping argument using the lengths of disjoint continued-fraction cells
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


open MeasureTheory

namespace Law

/-- At each daughter cylinder compare its mass with its length.
The allowance is evaluated at the parent denominator. -/
def Density (A : Law) (s K : ℝ) : Prop :=
  ∀ v, A.Legal v → ∀ j ∈ A.kids v,
    ((A.child v j).mass:ℝ) ≤ K * ((v.p.den:ℝ)^2)^(1-s) * width (A.child v j).p

variable {A : Law} {v : Node} {E J : Set ℝ} {s K z r : ℝ}

theorem Legal.split (h : A.Legal v) (E : Set ℝ) :
    volume.real (E ∩ v.room) ≤ ∑ j ∈ A.kids v, volume.real (E ∩ (A.child v j).room) := by
  have he : E ∩ v.room = ⋃ j ∈ A.kids v, E ∩ (A.child v j).room := by
    ext x
    rw [Set.mem_iUnion₂]
    constructor
    · rintro ⟨hx,hy⟩
      obtain ⟨j,hj,hv⟩ := h.cover hy
      exact ⟨j,hj,hx,hv⟩
    rintro ⟨j,hj,hx,hy⟩
    exact ⟨hx,h.sub hj hy⟩
  rw [he]
  exact measureReal_biUnion_finset_le _ _

theorem Legal.pack (h : A.Legal v) (hJ : MeasurableSet J) :
    (∑ j ∈ A.kids v, volume.real (cell (A.child v j).p ∩ J)) ≤
      volume.real (cell v.p ∩ J) := by
  have hf (p : Frame) (hp : Sound p) : volume (cell p ∩ J) ≠ ⊤ :=
    ne_top_of_le_ne_top hp.finite (measure_mono Set.inter_subset_left)
  have hd : (↑(A.kids v) : Set ℕ).PairwiseDisjoint (fun j => cell (A.child v j).p ∩ J) :=
    fun _ hi _ hj hij => (kid_cells_disjoint h hi hj hij).mono
      Set.inter_subset_left Set.inter_subset_left
  rw [← measureReal_biUnion_finset hd (fun j hj => (h.step hj).sound.measurable.inter hJ)
    (fun _ hj => hf _ (h.step hj).sound)]
  apply measureReal_mono _ (hf _ h.sound)
  exact Set.iUnion₂_subset fun j hj => Set.inter_subset_inter
    (nested h.sound (mem_Icc.mp hj).1) Set.Subset.rfl

private def wide (z r : ℝ) := Set.Icc (z-2*r) (z+2*r)

private theorem settled (h : A.Legal v)
    (hx : ∀ x ∈ E, |A.imageValue x-z| ≤ r)
    (hs : 1 / (v.p.den:ℝ)^2 ≤ r)
    {t : ℝ} (ht : 0 ≤ t) (hv : (v.mass:ℝ) ≤ t * width v.p) :
    volume.real (E ∩ v.room) ≤ t * volume.real (cell v.p ∩ wide z r) := by
  rcases (E ∩ v.room).eq_empty_or_nonempty with he|⟨x,hxe,hxv⟩
  · rw [he,measureReal_empty]
    exact mul_nonneg ht measureReal_nonneg
  have hh : cell v.p ⊆ wide z r := by
    intro y hy
    have h₁ := abs_le.mp ((h.sound.distance (Set.image_mono Set.Ioo_subset_Icc_self hy)
      (h.limit_mem hxv)).trans hs)
    have h₂ := abs_le.mp (hx x hxe)
    exact ⟨by linarith,by linarith⟩
  rw [Set.inter_eq_self_of_subset_left hh,h.sound.volume_cell]
  exact (measureReal_mono Set.inter_subset_right v.finite).trans (h.room_measure.le.trans hv)

private theorem descend (d : A.Density s K) (hs : s ≤ 1) (hK : 0 ≤ K)
    (hr : 0 < r) (hx : ∀ x ∈ E, |A.imageValue x-z| ≤ r)
    (fuel : ℕ) (h : A.Legal v)
    (hb : 2 / r ≤ ((v.level+fuel : ℕ):ℝ))
    (hv : (v.mass:ℝ) ≤ K * (1/r)^(1-s) * width v.p) :
    volume.real (E ∩ v.room) ≤ K * (1/r)^(1-s) * volume.real (cell v.p ∩ wide z r) := by
  have ht : 0 ≤ K * (1/r)^(1-s) := by positivity
  induction fuel generalizing v with
  | zero =>
    apply settled h hx _ ht hv
    have hl : v.level ≤ 2*v.p.den^2 := (Nat.lt_two_pow_self).le.trans h.exp_lower
    have hu : 2 / r ≤ 2*(v.p.den:ℝ)^2 :=
      hb.trans (by exact_mod_cast (show v.level+0 ≤ 2*v.p.den^2 from hl))
    have hq := h.sound.den_pos
    rw [div_le_iff₀ (by positivity : 0 < (v.p.den:ℝ)^2)]
    nlinarith [(div_le_iff₀ hr).mp hu]
  | succ fuel ih =>
    rcases le_or_gt (1 / (v.p.den:ℝ)^2) r with he|he
    · exact settled h hx he ht hv
    have hq := h.sound.den_pos
    have hu : (v.p.den:ℝ)^2 ≤ 1/r := by
      exact (le_div_iff₀ hr).mpr (by linarith [(lt_div_iff₀
        (by positivity : 0 < (v.p.den:ℝ)^2)).mp he])
    refine (h.split E).trans (le_trans ?_ (mul_le_mul_of_nonneg_left
      (h.pack (show MeasurableSet (wide z r) from measurableSet_Icc)) ht))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    refine ih (h.step hj) ?_ ((d _ h _ hj).trans ?_)
    · change 2/r ≤ ((v.level+1+fuel:ℕ):ℝ)
      rwa [show v.level+1+fuel = v.level+fuel.succ by omega]
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (sq_nonneg _) hu (sub_nonneg.mpr hs)) hK)
    unfold width
    positivity

theorem Density.frost (d : A.Density s K) (hs : 0 < s) (hs' : s ≤ 1) (hK : 1 ≤ K)
    (hr : 0 < r) (he : E ⊆ root.room) (hx : ∀ x ∈ E, |A.imageValue x-z| ≤ r) :
    volume.real E ≤ 4*K*r^s := by
  have hv : volume.real root.room = 1 := by
    simp [Node.room,root,Real.volume_real_Ico]
  have hk : 0 ≤ K := by linarith
  by_cases hu : 1 ≤ r
  · exact (measureReal_mono he root.finite).trans (hv.le.trans
      (one_le_mul_of_one_le_of_one_le (by linarith) (Real.one_le_rpow hu hs.le)))
  obtain ⟨fuel,hfuel⟩ := exists_nat_ge (2/r)
  have ht : 1 ≤ (1/r)^(1-s) :=
    Real.one_le_rpow ((le_div_iff₀ hr).mpr (by linarith)) (sub_nonneg.mpr hs')
  have hv' : (root.mass:ℝ) ≤ K * (1/r)^(1-s) * width root.p := by
    simpa [root,start,width] using one_le_mul_of_one_le_of_one_le hK ht
  have hh := descend d hs' hk hr hx fuel Legal.root
    (by simpa [root] using hfuel) hv'
  rw [Set.inter_eq_self_of_subset_left he] at hh
  have hw : volume.real (wide z r) = 4*r := by
    rw [wide,Real.volume_real_Icc,max_eq_left (by linarith)]
    ring
  refine hh.trans ((mul_le_mul_of_nonneg_left
    (measureReal_mono Set.inter_subset_right (by unfold wide; finiteness) :
      volume.real (cell root.p ∩ wide z r) ≤ volume.real (wide z r))
    (by positivity)).trans ?_)
  rw [hw,one_div,Real.inv_rpow hr.le,← Real.rpow_neg hr.le,neg_sub,Real.rpow_sub_one hr.ne']
  exact le_of_eq (by field_simp)

end Law

end BeyondBox.DigitPath
