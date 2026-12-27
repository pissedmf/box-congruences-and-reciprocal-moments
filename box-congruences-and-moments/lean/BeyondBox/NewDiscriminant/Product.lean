module

public import BeyondBox.NewDiscriminant.Choice
public import BeyondBox.NewDiscriminant.Bounds
public import BeyondBox.NewDiscriminant.Comparison
public import BeyondBox.NewDiscriminant.Cover

/-!
# Comparison on a fixed power of the moving family
-/

@[expose] public section

noncomputable section

open scoped Classical

namespace BeyondBox.NewDiscriminant

section

open Finset Filter

variable {P : Type} {s N : ℕ} {X : ℕ → ℝ} {h : P → ℝ} {C₁ : ℝ}

/-- Fixed embedding and parameter readings, independent of the product length.
The parameter itself and its projective projection have separate heights. -/
structure Scale (X : ℕ → ℝ) (h : P → ℝ) (C₁ : ℝ) where
  parameter : ℕ → ℝ
  paramError : ℝ
  parameterBound : ∀ᶠ k in atTop, parameter k ≤ C₁ * Real.log (X k) + paramError
  grassmann : ℕ → ℝ
  slope : ℝ
  constant : ℝ
  grassmannBound : ∀ᶠ k in atTop, grassmann k ≤ slope * Real.log (X k) + constant
  ambient : P → ℝ
  q : ℝ
  nonneg : 0 ≤ q
  error : ℝ
  embedding : ∀ x, ambient x ≤ q * h x + error

namespace Scale

variable (H : Scale X h C₁)

def segre (v : Input P s N) :=
  H.grassmann v.k + (∑ j, H.ambient (v.site j)) + dualHeight v.w

/-- The coefficient L does not depend on the grid degree, which enters
only in the later additive constant D. -/
theorem segre_bound (s N : ℕ) (μ : ℝ) {disc : P → ℕ}
    (hX : ∀ k, 1 ≤ X k) (hd : ∀ x, 0 < disc x) (hc : HeightCutoff disc h) :
    ∃ L : ℝ, 0 < L ∧ ∀ D : ℝ, ∃ B : ℝ, ∀ᶠ k in atTop, ∀ v : Input P s N, v.k = k →
      (∀ j, (disc (v.site j) : ℝ) ≤ X k) →
      dualHeight v.w ≤ μ * Real.log (X k) + D → H.segre v ≤ L * Real.log (X k) + B := by
  obtain ⟨C,hC,h⟩ := hc
  let a := H.slope + s * (H.q * C) + μ
  refine ⟨max 1 a,zero_lt_one.trans_le (le_max_left _ _),fun D =>
    ⟨H.constant + s * (H.q * C + H.error) + D,?_⟩⟩
  filter_upwards [H.grassmannBound] with k hk
  intro v hv hdv hw
  have hsite (j : Fin s) :
      H.ambient (v.site j) ≤ H.q * (C * (1 + Real.log (X k))) + H.error := by
    have ht := Real.log_le_log (Nat.cast_pos.mpr (hd _)) (hdv j)
    have hu := (h (v.site j)).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) hC.le)
    exact (H.embedding _).trans (add_le_add (mul_le_mul_of_nonneg_left hu H.nonneg) le_rfl)
  have hs := sum_le_sum (s := univ) (fun j _ => hsite j)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  have hl := mul_le_mul_of_nonneg_right (le_max_right 1 a) (Real.log_nonneg (hX k))
  rw [segre,hv]
  unfold a at hl ⊢
  linarith only [hk,hw,hs,hl]

end Scale

def budget (i : Option (Fin s)) (b : ℝ) : ℝ :=
  match i with
  | none => (s : ℝ) * b
  | some _ => 1

theorem charge_le_budget (i : Option (Fin s)) {b : ℝ} (hb : 0 ≤ b) {d : Fin s → ℕ}
    {X : ℝ} (hd : ∀ j, 0 < d j) (hX : ∀ j, (d j : ℝ) ≤ X) :
    charge i b (fun j => Real.log (d j)) ≤ budget i b * Real.log X := by
  have h (j) := Real.log_le_log (Nat.cast_pos.mpr (hd j)) (hX j)
  cases i with
  | some j => simpa only [charge,budget,one_mul] using h j
  | none =>
    have hs := sum_le_sum (s := univ) (fun j _ => h j)
    rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
    simp only [charge,budget]
    exact (mul_le_mul_of_nonneg_left hs hb).trans (by rw [mul_comm (s : ℝ) b,mul_assoc])

end

section

open Filter BoxMoments.Geometry

variable {P G : Type} [Group G] {s r n d N : ℕ} {X : ℕ → ℝ} {A : ℕ → Finset P}
  {h : P → ℝ} {disc : P → ℕ} {C₁ α lam μ b : ℝ}

/-- Geometry for one length. A generic tuple can be lifted to the resolved
fixed pair. Only the local incidence ideal, the normal-cover coordinates and
the usual height readings are required on the lift. -/
structure Product (pairs : FixedPair → Prop) (ind : G → ℕ)
    (F : Family P N) (H : Scale X h C₁) (disc : P → ℕ) (s r n d : ℕ) where
  generic : Filter (Input P s N)
  separates : F.Separates generic
  O : Boundary (Input P s N) generic H.segre
  resolve : ∀ T f, Contact.Route O.labels T f →
    ∃ R : Model pairs ind (fun q j => disc (q.site j)) O T f,
      ∃ E : F.Blowup R.base, Nonempty (Cover s n (s * r) (s - 1) d N
        (fun z => R.Y.hKD (R.lift z)) R.correction.effective.height E.E.effective.height
        (fun z => H.parameter (R.base z).k) (fun z => dualHeight (R.base z).w)
        (fun z j => h ((R.base z).site j)))

/-- The geometric family and parameter bounds are fixed before the product
length. Each length may have its own compactifications and bad primes. -/
structure Moving (pairs : FixedPair → Prop) (ind : G → ℕ) (n r : ℕ)
    (X : ℕ → ℝ) (A : ℕ → Finset P) (h : P → ℝ) (disc : P → ℕ)
    (d N : ℕ) (C₁ : ℝ) where
  F : Family P N
  H : Scale X h C₁
  onFibre : ∀ k, ∀ x ∈ A k, x ∈ F.fibre k
  models : ∀ s, 2 ≤ s → Nonempty (Product pairs ind F H disc s r n d)

variable [Fintype G] {pairs : FixedPair → Prop} {ind : G → ℕ} {F : Family P N}
  {H : Scale X h C₁}

namespace Product

/-- Upper and lower bounds at a common tuple and lift. The coefficient
of log X in the upper bound is s*b + 1 for the independent-field estimate
and 2 for the common-field estimate. -/
theorem heights (M : Product pairs ind F H disc s r n d)
    (V : Truncated (FixedPair.dataOf pairs)) (hb : IndexBound ind b)
    (hn : 0 < n) (hs : 2 ≤ s) (hd : ∀ x, 0 < disc x) (hc : HeightCutoff disc h)
    (hX : ∀ k, 2 ≤ X k) (hA : ∀ k, ∀ x ∈ A k,
      (disc x : ℝ) ≤ X k ∧ α * Real.log (X k) ≤ h x ∧ x ∈ F.fibre k)
    (hsp : F.Spanning X A lam μ) (i : Option (Fin s))
    (hcommon : ∀ t, i = some t → ∀ k, ∀ x ∈ A k, ∀ y ∈ A k, disc x = disc y) :
    ∃ C : ℝ, ∀ᶠ k in atTop, ∃ K : ℝ,
      K ≤ (budget i b + 1) * Real.log (X k) + C ∧
      (((s : ℝ) - 1) * lam + (s : ℝ) * ((r : ℝ) / n) * α) * Real.log (X k) ≤
        K + (((d : ℝ) + 1) * C₁ + ((N : ℝ) + 1) * μ) * Real.log (X k) + C := by
  have hx (k) : 1 ≤ X k := one_le_two.trans (hX k)
  obtain ⟨L,hL,hbound⟩ := H.segre_bound s N μ hx hd hc
  obtain ⟨ρ,hρ,hsmall⟩ := exists_between (one_div_pos.mpr hL)
  obtain ⟨m,T,f,hm,hc₀,hr,hsep⟩ := M.O.prepare hρ
  obtain ⟨R,E,⟨cover⟩⟩ := M.resolve T f hr
  obtain ⟨C,hC⟩ := R.compare V hb hρ hm hc₀ hsep i
  obtain ⟨B,hB⟩ := cover.lower hn
  have hs₁ : 1 ≤ s := by omega
  obtain ⟨J,hJ⟩ := E.exceptional hs₁
  let S := {q | ∃ z : R.U, R.base z = q ∧
    (Eligible i (fun j => disc (q.site j)) → R.canonical z ≤
      charge i b (fun j => Real.log (disc (q.site j))) + ρ * H.segre q + C)}
  have hS : S ∈ M.generic := hC
  obtain ⟨D,hD⟩ := F.choose M.separates hsp (fun k => zero_lt_one.trans_le (hx k))
    (fun k x hm => (hA k x hm).2.2) hS E.cutoff
  obtain ⟨A₀,hA₀⟩ := hbound D
  let Cᵤ := ρ * A₀ + C
  let Cₗ := ((s : ℝ)-1) * J + ((d : ℝ)+1) * H.paramError + ((N : ℝ)+1) * D + B
  refine ⟨max Cᵤ Cₗ,?_⟩
  filter_upwards [hD,hA₀,H.parameterBound] with k hk hscale hparam
  obtain ⟨q,hq,p,hqk,hp,hcut,hprime,hdual,hpoints,hentry⟩ := hk
  obtain ⟨z,hz,hu⟩ := hq
  have hsite (j) := hA k _ (hpoints j)
  have hed : Eligible i (fun j => disc (q.site j)) :=
    ⟨fun j => hd _,fun t ht j => hcommon t ht k _ (hpoints j) _ (hpoints t)⟩
  refine ⟨R.canonical z,?_,?_⟩
  · have ha := charge_le_budget i hb.nonneg hed.1 (fun j => (hsite j).1)
    have hpj := hscale q hqk (fun j => (hsite j).1) hdual
    have he := mul_le_mul_of_nonneg_right ((lt_div_iff₀ hL).mp hsmall).le (Real.log_nonneg (hx k))
    refine le_trans ?_ (add_le_add le_rfl (le_max_left Cᵤ Cₗ))
    unfold Cᵤ
    linarith only [hu hed,ha,mul_le_mul_of_nonneg_left hpj hρ.le,he]
  · have he := hJ z p hp hcut (hz.symm ▸ hentry)
    have hlow := hB z (α * Real.log (X k)) (fun j => by rw [hz]; exact (hsite j).2.1)
    rw [hz,hqk,Nat.cast_mul,Nat.cast_sub hs₁,Nat.cast_one] at hlow
    have hs' : 0 ≤ (s : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hs₁)
    have he' := mul_le_mul_of_nonneg_left (hprime.trans he) hs'
    have ht := mul_le_mul_of_nonneg_left hparam (by positivity : 0 ≤ (d : ℝ)+1)
    have hw := mul_le_mul_of_nonneg_left hdual (by positivity : 0 ≤ (N : ℝ)+1)
    refine le_trans ?_ (add_le_add le_rfl (le_max_right Cᵤ Cₗ))
    unfold Cₗ Model.canonical
    simp only [div_eq_mul_inv] at hlow ⊢
    linarith only [hlow,he',ht,hw]

theorem bound (M : Product pairs ind F H disc s r n d)
    (V : Truncated (FixedPair.dataOf pairs)) (hb : IndexBound ind b)
    (hn : 0 < n) (hs : 2 ≤ s) (hd : ∀ x, 0 < disc x) (hc : HeightCutoff disc h)
    (hX : ∀ k, 2 ≤ X k) (hA : ∀ k, ∀ x ∈ A k,
      (disc x : ℝ) ≤ X k ∧ α * Real.log (X k) ≤ h x ∧ x ∈ F.fibre k)
    (hsp : F.Spanning X A lam μ) (i : Option (Fin s))
    (hcommon : ∀ t, i = some t → ∀ k, ∀ x ∈ A k, ∀ y ∈ A k, disc x = disc y) :
    ProductBound X s r n d N C₁ α lam μ (budget i b) := by
  obtain ⟨C,hC⟩ := M.heights V hb hn hs hd hc hX hA hsp i hcommon
  refine ⟨C+C,?_⟩
  filter_upwards [hC] with k hk
  obtain ⟨K,hu,hl⟩ := hk
  linarith only [hu,hl]

end Product

end

end BeyondBox.NewDiscriminant
