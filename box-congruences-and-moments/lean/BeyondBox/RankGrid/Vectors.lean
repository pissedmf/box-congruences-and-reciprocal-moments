module

public import BeyondBox.RankGrid.Membership

/-!
# Primitive ownership of the integer windows
-/

@[expose] public section

noncomputable section

open Finset Polynomial Filter MeasureTheory BeyondBox.TwistParameters BeyondBox.GranvilleCount
open scoped Classical

namespace BeyondBox.RankGrid

open scoped Pointwise

variable {A U J I : Type} [MeasurableSpace A] [MeasurableSpace U] [Fintype I]
  [Fintype J] [Nonempty J] {f : ℤ[X]} {n : ℕ} {positive : Bool}
  {hn : 6 ≤ n} {p : Density f n positive} {D : Degrees J I}
  {accepted : ℝ → Finset (Params f n positive)}
  {points : Params f n positive → J → I → ℝ} {c β : ℝ}
  {B : Binding (A × U) (base hn p) D accepted points c β}
  {S : Binding.Samples B} {ν : Measure U} {R : Local ν}
  {σ : Measure A} {limit : ℕ → A → ℝ}

  {X L Y : ℝ} {q : ℕ} [NeZero q] {e : ℕ × ℕ}

namespace Presentation

variable (P : Presentation R S σ limit)

def vectors (X L Y : ℝ) (b : Bool) (q m : ℕ) (i : ℕ × Residue q) :=
  window Y (scale β X • P.patch L b q m i)

theorem passing_iff (hd : f.natDegree ≤ n) (hL : 1 ≤ L) (hs : (e.1*e.2)^2 ∣ q)
    (b : Bool) (v : Params f n positive) :
    v ∈ Plane.passing ((base hn p).box Y) (base hn p).part (S.pass X L b) e ↔
      Binary.height v.val ≤ Y ∧ P.owner L q v ∈ P.labels L q e.1 e.2 ∧ S.pass X L b e.1 v := by
  simp only [Plane.passing,mem_filter,(base hn p).mem,labels,mem_product,owner,
    and_iff_right (P.G.cover L hL _),param_class hd hs]
  rfl

theorem forward (hd : f.natDegree ≤ n) (hX : 0 < X) (hL : 1 ≤ L)
    (hm : localMod P.bad L ∣ q) (hs : (e.1*e.2)^2 ∣ q)
    (hY : scale β X * S.disk ≤ Y) (b : Bool) (v : Params f n positive)
    (hv : v ∈ Plane.passing ((base hn p).box Y) (base hn p).part (S.pass X L b) e) :
    P.owner L q v ∈ P.labels L q e.1 e.2 ∧
      v.val ∈ P.vectors X L Y b q e.1 (P.owner L q v) ∧
      reduce q v.val = (P.owner L q v).2 ∧ content v.val = 1 := by
  obtain ⟨_,hi,hp⟩ := (P.passing_iff hd hL hs b v).mp hv
  refine ⟨hi, ?_,rfl,v.property.1⟩
  have hT := scale_pos β hX
  have hb := (mul_le_mul_of_nonneg_left (P.radius_bounds hL b (P.owner L q v)).2 hT.le).trans hY
  exact (window_iff hT hb _).mpr
    ((P.patch_iff hd hX hL hm b _ (mem_product.mp hi).1 v rfl).mpr ⟨rfl,hp⟩)

theorem backward (hd : f.natDegree ≤ n) (hX : 0 < X) (hL : 1 ≤ L)
    (hm : localMod P.bad L ∣ q) (hs : (e.1*e.2)^2 ∣ q)
    (hY : scale β X * S.disk ≤ Y) (b : Bool) (i : ℕ × Residue q)
    (hi : i ∈ P.labels L q e.1 e.2) (x : Vector) (hx : x ∈ P.vectors X L Y b q e.1 i)
    (hr : reduce q x = i.2) (hc : content x = 1) :
    ∃ v ∈ Plane.passing ((base hn p).box Y) (base hn p).part (S.pass X L b) e,
      P.owner L q v = i ∧ v.val = x := by
  have hT := scale_pos β hX
  have hb := (mul_le_mul_of_nonneg_left (P.radius_bounds hL b i).2 hT.le).trans hY
  have hx' : embed x ∈ scale β X • P.patch L b q e.1 i := (window_iff hT hb x).mp hx
  have hy : Binary.height x ≤ Y :=
    max_le (region_bound hT hb hx').2.1 (region_bound hT hb hx').2.2
  obtain ⟨z,hz,he⟩ := Set.mem_smul_set.mp hx'
  obtain ⟨hnz,hpos,_⟩ := (clip_iff hd hX he).mp hz.2.2.2.2
  let v : Params f n positive := ⟨x,hc,hnz,hpos⟩
  obtain ⟨ho,hpass⟩ := (P.patch_iff hd hX hL hm b i (mem_product.mp hi).1 v hr).mp
    (Set.mem_smul_set.mpr ⟨z,hz,he⟩)
  exact ⟨v,(P.passing_iff hd hL hs b v).mpr ⟨hy,ho.symm ▸ hi,hpass⟩,ho,rfl⟩

end Presentation

end BeyondBox.RankGrid
