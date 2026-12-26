module

public import BeyondBox.Cut.Partition

/-!
# The cost depends only on the number of input digits

One may first restrict the output to the subgroup that is actually
measured. Reduction of each digit modulo p already surjects onto it.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox

variable {α W V : Type*} [AddCommGroup W] [AddCommGroup V] [Finite W] [Finite V]

theorem phi_embedding (A : Finset α) (f : α → W) {t : ℝ} (ht : 0 ≤ t)
    (e : W →+ V) (he : Function.Injective e) :
    phi A (fun x => e (f x)) t = phi A f t := by
  apply le_antisymm _ (phi_le_map A f t e he)
  obtain ⟨T,b,ha⟩ := phi_attained A (fun x => e (f x)) t
  rw [ha]
  rcases (slice A (fun x => e (f x)) T b).eq_empty_or_nonempty with hh | ⟨x,hx⟩
  · rw [hh, card_empty, Nat.cast_zero, zero_div]
    exact phi_nonneg _ _ _
  let U := T.comap e
  have hs : slice A (fun x => e (f x)) T b ⊆ slice A f U (f x) := by
    intro y hy
    refine mem_slice.mpr ⟨(mem_slice.mp hy).1, ?_⟩
    change e (f y - f x) ∈ T
    rw [map_sub]
    simpa using T.sub_mem (mem_slice.mp hy).2 (mem_slice.mp hx).2
  have hcard : Nat.card U ≤ Nat.card T := Nat.card_le_card_of_injective
    (fun w : U => (⟨e w,w.property⟩ : T))
    (fun _ _ h => Subtype.ext (he (congrArg Subtype.val h)))
  have hq : Lattice.charge U t ≤ Lattice.charge T t :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hcard) ht
  exact (div_le_div₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (card_le_card hs))
    (Lattice.charge_pos _ _) hq).trans (slice_le A f t U (f x))

namespace Cut

variable {ι κ : Type*} {p : ℕ} [Fact p.Prime]
  (a : (ι → ℤ) →+ (κ → ZMod p))

theorem period (x y : ι → ℤ) (he : ∀ i, (x i : ZMod p) = (y i : ZMod p)) :
    a x = a y := by
  choose v hv using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (he i)
  have eq : y - x = (p : ℤ) • v := by
    funext i
    rw [Pi.sub_apply, Pi.smul_apply, zsmul_eq_mul]
    exact hv i
  apply Eq.symm
  apply sub_eq_zero.mp
  rw [← map_sub, eq, map_zsmul]
  funext j
  rw [Pi.smul_apply, zsmul_eq_mul]
  simp

variable [Fintype ι] [Fintype κ]

theorem image_size : Nat.card a.range ≤ p ^ Fintype.card ι := by
  let g (y : ι → ZMod p) := a.rangeRestrict fun i => (y i).val
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨x,hx⟩ := z.property
    refine ⟨(fun i => (x i : ZMod p)), Subtype.ext (Eq.trans ?_ hx)⟩
    exact period a (fun i => ((x i : ZMod p).val : ℤ)) x (fun i => by simp)
  simpa [Nat.card_fun, Nat.card_zmod, Nat.card_eq_fintype_card, ZMod.card] using
    Nat.card_le_card_of_surjective g hg

def imageHeight : Height a.range (Fintype.card ι) where
  rank T := Nat.log p (Nat.card T)
  bound T := by
    have hc : Nat.card T ≤ Nat.card a.range :=
      Nat.card_le_card_of_injective _ T.subtype_injective
    have h := Nat.log_mono_right (b := p) (hc.trans (image_size a))
    rwa [Nat.log_pow (Fact.out : p.Prime).one_lt] at h
  strict := by
    have eq (T : AddSubgroup a.range) :
        Nat.log p (Nat.card T) = (primeHeight p κ).rank (T.map a.range.subtype) := by
      rw [Nat.card_congr (T.equivMapOfInjective a.range.subtype a.range.subtype_injective).toEquiv]
      rfl
    intro S T h
    change Nat.log p (Nat.card S) < Nat.log p (Nat.card T)
    rw [eq S, eq T]
    apply (primeHeight p κ).strict
    apply lt_of_le_not_ge (AddSubgroup.map_mono h.le)
    intro hts
    apply h.not_ge
    intro x hx
    obtain ⟨y,hy,he⟩ := AddSubgroup.mem_map.mp (hts
      (AddSubgroup.mem_map.mpr ⟨x,hx,rfl⟩))
    rwa [← a.range.subtype_injective he]

variable [DecidableEq ι]

/-- Finite cut theorem with a bound independent of output dimension. -/
theorem prime_cover {t : ℝ} (ht : 0 ≤ t) {r : ℕ}
    (hr : 2 * overhead (Fintype.card ι) *
      ratio (depth (Fintype.card ι) (Fintype.card ι)) ^ r ≤ 1)
    (h : Widths ι) (b : κ → ZMod p) :
    ∃ (g : Widths ι) (C : Finset (ι → ℤ)), g.grid ⊆ h.grid ∧ Covers h.grid g.grid C ∧
      (C.card : ℝ) ≤ cost r (phi h.grid (fun x => a x + b) t) ∧
      phi g.grid (fun x => a x + b) t ≤ threshold (Fintype.card ι) (Fintype.card ι) := by
  have he (A : Finset (ι → ℤ)) :
      phi A (fun x => a x + b) t = phi A a.rangeRestrict t := by
    rw [phi_translate]
    exact phi_embedding A a.rangeRestrict ht a.range.subtype a.range.subtype_injective
  simp only [he]
  exact normalized_cover (imageHeight a) a.rangeRestrict ht hr h

end Cut

end BeyondBox
