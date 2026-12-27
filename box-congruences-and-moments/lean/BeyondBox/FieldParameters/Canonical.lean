module

public import BeyondBox.FieldParameters.Correction

/-!
# Height balls and both signs in a canonical vector model
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open BranchFactors BoxMoments.Geometry Filter

namespace Canonical
variable {τ ι : Type*} [Fintype ι] {R : Reduced τ} {m B : ℕ}
    {pairs : Datum → Prop} (Z : Cover R ι m B)

theorem finite_ball (R : Reduced τ) (L : ℝ) : {t | R.h t ≤ L}.Finite := by
  obtain ⟨N, hN⟩ := R.finite L
  by_contra h
  obtain ⟨s, hs, he⟩ := Set.Infinite.exists_subset_card_eq h (N+1)
  have hb := hN s (fun _ hx ↦ hs hx)
  omega

def short (R : Reduced τ) (T : ℝ) : Finset τ := (finite_ball R (P T)).toFinset

theorem short_iff (R : Reduced τ) (T : ℝ) (t : τ) : t ∈ short R T ↔ R.h t ≤ P T := by
  simp [short]

theorem finite_discriminant (hv : Truncated pairs) (M : Models pairs R) (X : ℝ) :
    {t | (Z.disc t : ℝ) ≤ X}.Finite := by
  obtain ⟨D, _, h⟩ := height_envelope (radical_tail hv M).1 Z.hyperbolic Z.cost_pos
  obtain ⟨T, he, h1, hX⟩ := (h.and ((eventually_ge_atTop 1).and (eventually_ge_atTop X))).exists
  have hb : 1 ≤ B := by have h := Z.branch.hyperbolic; omega
  have ht : X ≤ T ^ B := by
    refine hX.trans ?_
    rw [show B = B - 1 + 1 by omega, pow_succ]
    exact le_mul_of_one_le_left (by linarith) (one_le_pow₀ h1)
  refine (finite_ball R (T ^ D)).subset fun t hh ↦ ?_
  exact he t (R.h_one t) (Z.lower (zero_lt_one.trans_le h1) (le_trans hh ht))

def discBall (hv : Truncated pairs) (M : Models pairs R) (X : ℝ) : Finset τ :=
  (finite_discriminant Z hv M X).toFinset

/-- Nonzero vectors split as a parameter, a sign and a positive content. -/
abbrev Vector (τ : Type*) := τ × Bool × ℕ

def signedBox (R : Reduced τ) (T : ℝ) : Finset (Vector τ) :=
  short R T ×ˢ (univ ×ˢ {1})

theorem signed_iff (R : Reduced τ) (T : ℝ) (v : Vector τ) :
    v ∈ signedBox R T ↔ R.h v.1 ≤ P T ∧ v.2.2 = 1 := by
  simp only [signedBox, mem_product, mem_univ, mem_singleton, true_and, short_iff]

theorem fibre_size (R : Reduced τ) (T : ℝ) (t : τ) (ht : t ∈ short R T) :
    ((signedBox R T).filter fun v ↦ v.1 = t).card = 2 := by
  have he : (signedBox R T).filter (fun v ↦ v.1 = t) =
      ({t} ×ˢ ((univ : Finset Bool) ×ˢ ({1} : Finset ℕ))) := by
    ext v
    simp only [signedBox, mem_filter, mem_product, mem_univ, mem_singleton, true_and]
    constructor
    · exact fun h ↦ ⟨h.2, h.1.2⟩
    · exact fun h ↦ ⟨⟨h.1.symm ▸ ht, h.2⟩, h.1⟩
  rw [he]
  simp

/-- The integral data used by the sieve can be constructed without
assuming the discriminant sublevel set is finite. -/
def model (hv : Truncated pairs) (M : Models pairs R) {b : ℕ} (hb : 0 < b) (hz : Z.bad ∣ b) :
    Parameters τ (Vector τ) where
  degree := B
  bad := b
  H := R.h
  disc := fun t ↦ Z.disc t
  K := fun t ↦ repeats (R.F t)
  short := short R
  admissible := fun T ↦ discBall Z hv M (T ^ (B : ℝ))
  repr := Prod.fst
  signedBox := signedBox R
  content := fun v ↦ v.2.2
  delta := fun v ↦ (v.2.2 : ℝ) ^ B * Z.branch.delta (Z.f v.1)
  Q := fun v ↦ Q Z b v.1
  pos := fun t ↦ repeats_pos (R.nonzero t)
  mem_short := fun T _ ↦ short_iff R T
  mem_admissible := by
    intro T _ t
    simp [discBall]
  maps := fun T _ v hv' ↦ (mem_product.mp hv').1
  signs := fun T _ ↦ fibre_size R T
  full := by
    intro T _ v hm
    refine ⟨Q_pos Z b v.1 _, ?_⟩
    have hd := Z.dpos v.1
    rw [((signed_iff R T v).mp hm).2, Nat.cast_one, one_pow, one_mul, Q_exact Z hb hz,
      Cover.Q, mul_div_cancel₀ _ (by positivity)]
  growth := power_growth R (fun T _ t ht ↦ (short_iff R T t).mp ht)

def wholeBox (R : Reduced τ) (T : ℝ) : Finset (Vector τ) :=
  ((short R T) ×ˢ (univ ×ˢ cuts ⌊P T⌋₊)).filter fun v ↦ (v.2.2 : ℝ) * R.h v.1 ≤ P T

theorem whole_iff (R : Reduced τ) (T : ℝ) (v : Vector τ) :
    v ∈ wholeBox R T ↔ 0 < v.2.2 ∧ (v.2.2 : ℝ) * R.h v.1 ≤ P T := by
  simp only [wholeBox, mem_filter, mem_product, short_iff, mem_univ, true_and, cuts, mem_Icc]
  constructor
  · exact fun h ↦ ⟨h.1.2.1, h.2⟩
  · rintro ⟨hg, hp⟩
    have h : 1 ≤ (v.2.2 : ℝ) := by exact_mod_cast hg
    exact ⟨⟨(le_mul_of_one_le_left (R.h_pos _).le h).trans hp, hg,
      Nat.le_floor ((le_mul_of_one_le_right (by positivity) (R.h_one _)).trans hp)⟩, hp⟩

theorem primitive_box (R : Reduced τ) (T : ℝ) (v : Vector τ) :
    v ∈ signedBox R T ↔ v ∈ wholeBox R T ∧ v.2.2 = 1 := by
  rw [signed_iff, whole_iff]
  by_cases he : v.2.2 = 1 <;> simp [he]

end Canonical

end BeyondBox.FieldParameters
