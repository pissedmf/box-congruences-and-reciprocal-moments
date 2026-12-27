module

public import BeyondBox.RankGrid.Regions

/-!
# The primitive vectors in each scaled window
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

  {X L Y : ℝ} {q m k : ℕ}

theorem clip_iff {x : Vector} {z : RealPair} (hd : f.natDegree ≤ n)
    (hX : 0 < X) (hz : scale β X • z = embed x) :
    clip f n positive (β*(n:ℝ) = 2) m z ↔
      Binary.evaluate n f.coeff x ≠ 0 ∧
      (positive = true → 0 < Binary.evaluate n f.coeff x) ∧
      (β*(n:ℝ) = 2 → |(Binary.evaluate n f.coeff x : ℝ)| ≤ X*(m:ℝ)^2) := by
  have he : (Binary.evaluate n f.coeff x : ℝ) = scale β X ^ n * val f n z := by
    rw [RankSlack.evaluate_eq hd,form_cast]
    change val f n (embed x) = _
    rw [← hz]
    simp only [val, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, form_homogeneous hd]
  have hp := pow_pos (scale_pos β hX) n
  have hnz : Binary.evaluate n f.coeff x ≠ 0 ↔ val f n z ≠ 0 := by
    rw [← Int.cast_ne_zero (α := ℝ),he,mul_ne_zero_iff,and_iff_right hp.ne']
  have hpos : 0 < Binary.evaluate n f.coeff x ↔ 0 < val f n z := by
    rw [← Int.cast_pos (R := ℝ),he,mul_pos_iff_of_pos_left hp]
  rw [clip,hnz,hpos,he,abs_mul,abs_of_pos hp]
  by_cases h : β*(n:ℝ) = 2
  · simp only [h,scale_pow hX h,mul_le_mul_iff_right₀ hX]
  simp [h]

theorem param_class [NeZero q] (hd : f.natDegree ≤ n)
    (h : (m*k)^2 ∣ q) (v : Params f n positive) :
    reduce q v.val ∈ primitiveClasses q (rule .all (formZ f n) m k) ↔
      m*k ∣ GranvilleTwists.squarePart (Binary.evaluate n f.coeff v.val) := by
  have hc : content v.val = 1 := v.property.1
  rw [class_iff h,← RankSlack.evaluate_eq hd,hc,GranvilleTwists.sq_dvd_iff v.property.2.1]
  simp

namespace Presentation

variable (P : Presentation R S σ limit)

def patch (L : ℝ) (b : Bool) (q m : ℕ) (i : ℕ × Residue q) :=
  region f n positive (β*(n:ℝ) = 2) (P.G.lo L i.1) (P.G.hi L i.1) (P.radius L b q i) m

def owner (L : ℝ) (q : ℕ) (v : Params f n positive) : ℕ × Residue q :=
  (P.G.label L (P.G.angle (embed v.val)),reduce q v.val)

def labels (L : ℝ) (q m k : ℕ) [NeZero q] := P.G.sectors L ×ˢ
  primitiveClasses q (rule .all (formZ f n) m k)

omit [Fintype I] [Fintype J] [Nonempty J] in
theorem labels_card [NeZero q] (hL : 1 ≤ L) :
    ((P.labels L q m k).card:ℝ) ≤ P.G.H * L * (q:ℝ)^2 := by
  rw [labels,card_product,Nat.cast_mul]
  exact mul_le_mul (P.G.count L hL) (class_card f n m k)
    (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (P.G.count L hL))

omit [Fintype I] [Fintype J] [Nonempty J] in
include P in
theorem scaled {z : RealPair} (v : Params f n positive) (hX : 0 < X)
    (hz : scale β X • z = embed v.val) : B.scaled X v = rho z := by
  rw [Binding.scaled,Real.exp_sub,P.radial,← hz,rho_scale (scale_pos β hX).le,
    mul_comm (β/2),← Real.rpow_def_of_pos hX]
  exact mul_div_cancel_left₀ _ (scale_pos β hX).ne'

theorem patch_iff [NeZero q] (hd : f.natDegree ≤ n) (hX : 0 < X) (hL : 1 ≤ L)
    (hm : localMod P.bad L ∣ q) (b : Bool) (i : ℕ × Residue q) (hi : i.1 ∈ P.G.sectors L)
    (v : Params f n positive) (hr : reduce q v.val = i.2) :
    embed v.val ∈ scale β X • P.patch L b q m i ↔
    P.owner L q v = i ∧ S.pass X L b m v := by
  have hT := scale_pos β hX
  have he (z : RealPair) (hz : scale β X • z = embed v.val) :
      z ∈ P.patch L b q m i ↔ P.owner L q v = i ∧ S.pass X L b m v := by
    have hρ := P.scaled v hX hz
    have h0 : z ≠ 0 := by
      intro e
      have h : 0 < rho z := hρ ▸ Real.exp_pos _
      simp [e,rho] at h
    have ha : P.G.angle (embed v.val) = P.G.angle z := by
      rw [← hz,P.G.scale _ hT]
    have hθ := P.G.wedge L hL i.1 hi z h0
    rw [patch,region, Set.mem_ofPred_eq, and_iff_right h0,← and_assoc,
      ← hθ,clip_iff hd hX hz,and_iff_right v.property.2.1,and_iff_right v.property.2.2,
      owner,Prod.ext_iff,ha,and_iff_left hr]
    apply and_congr_right
    intro hj
    have hc := P.bracket hL b hm (i:=i) (a:=(B.phase v).1) (u:=(B.phase v).2)
      (by rw [P.real_dir,ha,hj]) ((P.local_dir v q (NeZero.pos _)).trans hr)
    rw [Prod.mk.eta] at hc
    rw [Binding.Samples.pass,hρ,hc]
    rfl
  rw [Set.mem_smul_set]
  refine ⟨fun ⟨z,hz,h⟩ => (he z h).mp hz,fun h => ?_⟩
  have hx := smul_inv_smul₀ hT.ne' (embed v.val)
  exact ⟨_,(he _ hx).mpr h,hx⟩

end Presentation

end BeyondBox.RankGrid
