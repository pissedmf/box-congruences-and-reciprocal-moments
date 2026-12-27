module

public import BeyondBox.BilliardLaw.Squares
public import BeyondBox.BilliardLaw.Dilations
public import BeyondBox.BilliardLaw.Rich

/-!
# From successful windows to the small-gap liminf
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

open MeasureTheory
open BeyondBox.DoublePell

theorem windows_to_gaps {α β : ℝ} (hβ : 0 < β) (hi : Irrational β)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (he : β = ((a : ℝ) / b) * α) :
    ∃ K : ℕ, 0 < K ∧ ∀ i : ℕ, ∀ t : ℝ, 0 < t → ∀ p : ℕ × ℕ,
      Reduced i p → α ∈ window i t p →
        δ β (K * 2 ^ i) ≤ 16 * a * t / X i := by
  let C := 4 * ((a : ℝ) + b)
  obtain ⟨K,hK,hbound⟩ := δ_upper (b := β) hβ (by unfold C; positivity : 0 < C)
  refine ⟨K,hK,?_⟩
  intro i t ht p hp hw
  obtain ⟨m,r,hr,hmr,hm',hm''⟩ := hp.den.squares hb
  obtain ⟨s,n,hn,hsn,hs',hs''⟩ := hp.num.squares ha
  have hh := X_pos i
  have hm : (m : ℝ) ≤ C * √(X i) :=
    hm'.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith [Nat.cast_nonneg (α := ℝ) a])
      (sqrt_nonneg _))
  have hs : (s : ℝ) ≤ C * √(X i) :=
    hs'.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith [Nat.cast_nonneg (α := ℝ) b])
      (sqrt_nonneg _))
  have hN : K * X i ≤ ((K * 2 ^ i : ℕ) : ℝ) := by simp [X]
  have hgap := hbound le_rfl le_rfl hi hh.le hN (hr.trans hmr) hn hr (hn.trans hsn) hm
    ((Nat.cast_le.mpr hsn.le).trans hs) ((Nat.cast_le.mpr hmr.le).trans hm) hs
    (by exact fun h => hmr.ne (congrArg Prod.fst h.symm))
  have hd : 0 < (p.2 : ℝ) := by exact_mod_cast hp.den.pos
  have hmul : β * b = a * α := by rw [he]; field_simp
  have hid : level β m n - level β r s = 8 * (a : ℝ) * p.2 * (α - center p) := by
    rw [show level β m n - level β r s =
        β * ((m : ℝ) ^ 2 - (r : ℝ) ^ 2) - ((s : ℝ) ^ 2 - (n : ℝ) ^ 2) by unfold level; ring,
        hm'',hs'',center]
    calc
      _ = 8 * a * p.2 * α - 8 * a * (p.1 : ℝ) := by
        linear_combination 8 * (p.2 : ℝ) * hmul
      _ = _ := by field_simp
  rw [hid, abs_mul, abs_of_pos (by positivity : 0 < 8 * (a : ℝ) * p.2)] at hgap
  refine hgap.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hp.den.bounds.2
    (by positivity : 0 ≤ 8 * (a : ℝ))) (mem_window.mp hw) (abs_nonneg _) (by positivity)).trans ?_)
  unfold radius
  field_simp
  norm_num

theorem window_scaledGap {ψ : ℕ → ℝ} (hψ : Gauge ψ) {β : ℝ} {a K L i : ℕ}
    (hK : 0 < K) (hL : K ≤ 2 ^ (L+1)) {ε : ℝ}
    (hε' : 16 * (K : ℝ) * a ≤ ε * ((L : ℝ) + 1))
    (h : δ β (K * 2 ^ i) ≤ 16 * a * tolerance ψ L i / X i) :
    scaledGap ψ β (K * 2 ^ i) ≤ ε := by
  have hN : 0 < K * 2 ^ i := by positivity
  have hps := hψ.pos _ hN
  have hx := X_pos i
  have hshift : K * 2 ^ i ≤ 2 ^ (i + (L+1)) := by
    rw [pow_add, mul_comm K]
    gcongr
  have hsmall := (min_le_right (1 : ℝ) _).trans (hψ.anti hN hshift)
  have ht : tolerance ψ L i ≤ ψ (K * 2 ^ i) / ((L : ℝ) + 1) := by
    unfold tolerance
    refine (div_le_div_of_nonneg_right hsmall (by positivity)).trans ?_
    exact div_le_div_of_nonneg_left hps.le (by positivity)
      (by linarith [Nat.cast_nonneg (α := ℝ) L])
  rw [scaledGap_le hψ hN]
  refine (h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ 16 * (a : ℝ))) hx.le)).trans ?_
  rw [show ((K * 2 ^ i : ℕ) : ℝ) = K * X i by simp [X]]
  field_simp
  linarith

theorem dilated_gap {B : ℕ → Finset ℕ} {ψ : ℕ → ℝ} (hψ : Gauge ψ)
    (hB : ∀ᶠ i in atTop, ∀ n ∈ B i, Balanced i n) {β : ℝ} (hβ : 0 < β)
    (hi : Irrational β) (hr : β ∈ dilates (rich B ψ)) :
    ∀ ε : ℝ, 0 < ε → ∃ᶠ N in atTop, scaledGap ψ β N ≤ ε := by
  obtain ⟨a,b,ha,hb,α,hα,he⟩ := hr
  obtain ⟨K,hK,h⟩ := windows_to_gaps hβ hi ha hb he
  intro ε hε
  obtain ⟨L,hL⟩ := exists_nat_gt (max (K : ℝ) (16 * K * (a : ℝ) / ε))
  have hK' : K ≤ 2 ^ (L+1) := by
    have hm := (le_max_left _ _).trans hL.le
    have h' := one_add_le_scale (L+1)
    change 1 + ((L+1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L+1) at h'
    push_cast at h'
    exact_mod_cast (show (K : ℝ) ≤ (2 : ℝ) ^ (L+1) by linarith)
  have hε' : 16 * (K : ℝ) * a ≤ ε * ((L : ℝ) + 1) := by
    have hh := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hL)
    linarith
  rw [frequently_atTop]
  intro M
  obtain ⟨i,hi',p,hp,hp'⟩ := frequently_atTop.mp (rich_success hB hα L) M
  have hm : i ≤ 2 ^ i := by
    have h' := one_add_le_scale i
    unfold X at h'
    exact_mod_cast (show (i : ℝ) ≤ (2 : ℝ) ^ i by linarith)
  exact ⟨K * 2 ^ i, hi'.trans (hm.trans (Nat.le_mul_of_pos_left _ hK)),
    window_scaledGap hψ hK hK' hε' (h i _ ((hψ.tolerances L).pos i) p hp hp')⟩

open MeasureTheory

theorem scaledGap_liminf {ψ : ℕ → ℝ} (hψ : Gauge ψ) {α : ℝ}
    (hf : ∀ ε : ℝ, 0 < ε → ∃ᶠ N in atTop, scaledGap ψ α N ≤ ε) :
    liminf (scaledGap ψ α) atTop = 0 ∧ smallGapIO ψ α := by
  have hn : ∀ᶠ N in atTop, 0 ≤ scaledGap ψ α N :=
    (eventually_ge_atTop 1).mono fun _ hN => scaledGap_nonneg hψ hN
  have ht := hf 1 zero_lt_one
  constructor
  · apply le_antisymm
    · by_contra! h
      have he := liminf_le_of_frequently_le (hf _ (half_pos h))
        (isBoundedUnder_of_eventually_ge hn)
      linarith
    · exact le_liminf_of_le (IsCoboundedUnder.of_frequently_le ht) hn
  · refine (ht.and_eventually (eventually_ge_atTop 1)).mono fun N h => ?_
    simpa only [one_mul] using (scaledGap_le hψ h.2).mp h.1

/-- Divergence criterion with the sharp vanishing liminf. -/
theorem divergence (hF : FordUpper) (hT : Tables) {ψ : ℕ → ℝ} (hψ : Gauge ψ)
    (hd : ¬ Summable (dyadicTerm ψ)) :
    ∀ᵐ α : ℝ, 0 < α → liminf (scaledGap ψ α) atTop = 0 ∧ smallGapIO ψ α := by
  obtain ⟨B,hB,hs,hv⟩ := rich_positive hF hT hψ hd
  have hpos : rich B ψ ⊆ Set.Ioi 0 := fun x hx =>
    lt_of_lt_of_le (by norm_num) (hs hx).1
  filter_upwards [ae_irrational,ae_dilates hpos (measurable_rich B ψ) hv] with α hi ha
  intro hα
  exact scaledGap_liminf hψ (dilated_gap hψ hB hα hi (ha hα))

end BeyondBox.BilliardLaw
