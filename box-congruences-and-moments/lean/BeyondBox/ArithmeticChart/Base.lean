module

public import BeyondBox.ArithmeticChart.Free
public import BeyondBox.ArithmeticChart.Extension
public import Mathlib.Algebra.CharP.Basic

/-!
# Constructible specialization with uniform height and degree bounds
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial Module
open scoped Classical

namespace BeyondBox.ArithmeticChart

variable {σ τ : Type*} {M d o : ℕ}

/-- The field degree, height exponent and large-characteristic exponent are
all chosen *before* the degree and coefficient budget for the open conditions. -/
def Uniform (σ : Type*) (d o : ℕ) : Prop :=
  ∃ n b B : ℕ, 0 < n ∧ 0 < B ∧ ∀ t : ℕ, ∃ m : ℕ, ∀ (M p : ℕ) (F : Type) [Field F] [CharP F p],
    2 ≤ M → m < M → M^B < p → ∀ P T : Finset (Form σ),
    (∀ f ∈ P, Cost M d f) → (∀ f ∈ T, Cost M t f) → T.card ≤ M^o →
    ∀ x : σ → F, x ∈ locus P F → passes x T →
    ∃ y : σ → AlgebraicClosure ℚ, Controlled y M n b ∧
      y ∈ locus P (AlgebraicClosure ℚ) ∧ passes y T

theorem Cost.empty {f : Form (Fin 0)} (h : Cost M d f) : ∃ a : ℤ, f = C a := by
  induction h with
  | const _ => exact ⟨_,rfl⟩
  | add _ _ ih ik =>
    obtain ⟨a,rfl⟩ := ih
    obtain ⟨b,rfl⟩ := ik
    exact ⟨a+b,(map_add _ _ _).symm⟩
  | var _ j _ => exact Fin.elim0 j

theorem controlled_empty (M : ℕ) : Controlled (0 : Fin 0 → AlgebraicClosure ℚ) M 1 0 := by
  let K := (⊥ : IntermediateField ℚ (AlgebraicClosure ℚ))
  refine ⟨K,inferInstance,0,1,⟨IntermediateField.finrank_bot.le,?_,Nat.zero_lt_one,by simp,
    fun j => Fin.elim0 j⟩,funext fun j => Fin.elim0 j⟩
  intro μ ν _
  apply AlgHom.ext
  intro x
  obtain ⟨a,ha⟩ := IntermediateField.mem_bot.mp x.property
  have he : algebraMap ℚ K a = x := Subtype.ext ha
  rw [← he,μ.commutes,ν.commutes]

theorem uniform_zero (d o : ℕ) : Uniform (Fin 0) d o := by
  refine ⟨1,0,d+1,Nat.zero_lt_one,Nat.succ_pos _,fun t => ⟨0,?_⟩⟩
  intro M p F _ _ hM _ hp P T hP hT _ x hx hu
  refine ⟨0,controlled_empty M,?_,?_⟩
  · intro f hf
    have hc := hP f hf
    have he := hx f hf
    obtain ⟨a,rfl⟩ := hc.empty
    have ha := hc.coeff_le hM 0
    rw [coeff_zero_C] at ha
    have hb := ha.trans_lt ((pow_le_pow_right₀ (show 1 ≤ M by omega) (Nat.le_succ _)).trans_lt hp)
    rw [evaluate,eval₂Hom_C,Int.coe_castRingHom,CharP.intCast_eq_zero_iff F p] at he
    have hd : p ∣ a.natAbs := by simpa using (Int.natAbs_dvd_natAbs.mpr he)
    have hv : a.natAbs = 0 := by
      by_contra hn
      exact hb.not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd)
    rw [Int.natAbs_eq_zero.mp hv,map_zero,map_zero]
  · intro f hf
    have he := hu f hf
    obtain ⟨a,rfl⟩ := (hT f hf).empty
    rw [evaluate,eval₂Hom_C,Int.coe_castRingHom,ne_eq,Int.cast_eq_zero]
    rintro rfl
    exact he (by rw [map_zero,map_zero])

theorem uniform_fin (m d o : ℕ) : Uniform (Fin m) d o := by
  induction m generalizing d o with
  | zero => exact uniform_zero d o
  | succ m ih =>
    obtain ⟨n,b,B,hn,hB,h⟩ := ih (nextClosed d) (nextCount d o)
    refine ⟨n*(d+1),towerExp n b (d+1) (nextRelation d o),B,
      Nat.mul_pos hn (Nat.succ_pos _),hB,?_⟩
    intro t
    obtain ⟨m₀,h'⟩ := h (nextOpen d t)
    refine ⟨max m₀ t,?_⟩
    intro M p F _ _ hM hm hp P T hP hT hc x hx hu
    rw [← Fin.cons_self_tail x] at hx hu
    obtain ⟨A,B,hA,hB,hC,hx',hu',hl⟩ := project hM hP hT hc (by omega) hx hu
    obtain ⟨y,hy,he,ht⟩ := h' M p F hM (by omega) hp A B hA hB hC _ hx' hu'
    obtain ⟨w,H,hH,hp',hd,hz,hw,hw'⟩ := hl y he ht
    exact ⟨Fin.cons w y,hy.adjoin hM hH hp' hd hz,hw,hw'⟩

theorem uniform (σ : Type*) [Fintype σ] (d o : ℕ) : Uniform σ d o := by
  let e := Fintype.equivFin σ
  obtain ⟨n,b,B,hn,hB,h⟩ := uniform_fin (Fintype.card σ) d o
  refine ⟨n,b,B,hn,hB,?_⟩
  intro t
  obtain ⟨m,hm⟩ := h t
  refine ⟨m,?_⟩
  intro M p F _ _ hM hm' hp P T hP hT hc x hx hu
  let R := rename (R := ℤ) e
  have hh : (x ∘ e.symm) ∘ e = x := by ext i; simp
  obtain ⟨y,hy,he,ht⟩ := hm M p F hM hm' hp (P.image R) (T.image R)
    (by
      intro f hf
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
      exact (hP g hg).rename e)
    (by
      intro f hf
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
      exact (hT g hg).rename e)
    (card_image_le.trans hc) (x ∘ e.symm)
    (by
      intro f hf
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
      rw [evaluate,show R = rename (R := ℤ) e from rfl,eval₂Hom_rename,hh]
      exact hx g hg)
    (by
      intro f hf
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hf
      rw [evaluate,show R = rename (R := ℤ) e from rfl,eval₂Hom_rename,hh]
      exact hu g hg)
  refine ⟨y ∘ e,hy.reindex e,?_,?_⟩
  · intro f hf
    rw [evaluate,← eval₂Hom_rename]
    exact he _ (mem_image_of_mem R hf)
  · intro f hf
    rw [evaluate,← eval₂Hom_rename]
    exact ht _ (mem_image_of_mem R hf)

end BeyondBox.ArithmeticChart
