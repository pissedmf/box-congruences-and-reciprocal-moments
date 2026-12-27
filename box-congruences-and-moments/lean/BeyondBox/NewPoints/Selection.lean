module

public import BeyondBox.NewPoints.Counting
public import BeyondBox.MovingSupports.Geometric

/-!
# Selecting escaping supports and counting new points uniformly
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.MovingSupports BeyondBox.NewDiscriminant
open scoped Classical

namespace BeyondBox.NewPoints

section

variable {P Y : Type} {S : SupportSystem P Y} {h : P → ℝ}
  {disc : P → ℕ} {ok : Finset P → Prop} {β : ℝ} {α : ℕ → ℝ}

/-- Uniform bound for points on a support below a dimension-dependent
height threshold. The geometry may depend on the degree bound, while the
implied constants are uniform as the support moves. -/
def LowBound (S : SupportSystem P Y) (h : P → ℝ) (α : ℕ → ℝ) (β : ℝ) : Prop :=
  ∀ r B : ℕ, 0 < r → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ X : ℝ, 2 ≤ X → ∀ y, S.dim y = r → S.degree y ≤ B →
    ∀ A : Finset P, (∀ x ∈ A, x ∈ S.points y ∧ h x < α r * Real.log X) →
      (A.card : ℝ) ≤ C * X^(β+ε)

/-- All the information surviving deletion and selection. -/
structure Sample (S : SupportSystem P Y) (disc : P → ℕ) (h : P → ℝ)
    (ok : Finset P → Prop) (X : ℕ → ℝ) (A : ℕ → Finset P) (y : ℕ → Y)
    (r : ℕ) (α γ : ℝ) : Prop where
  pos : 0 < r
  exponent : 0 < γ
  tends : Tendsto X atTop atTop
  large : ∀ i, 2 ≤ X i
  support : ∃ B, ∀ i, S.dim (y i) = r ∧ S.degree (y i) ≤ B
  valid : ∀ i, ok (A i)
  bound : ∀ i, Below disc (X i) (A i)
  retained : ∀ i, ∀ x ∈ A i, x ∈ S.points (y i) ∧ α * Real.log (X i) ≤ h x
  many : ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in atTop, c * X i ^ γ ≤ ((A i).card : ℝ)
  escape : S.Escapes A y
  geometric : S.GeometricEscape A y

/-- Restricting a geometrically nonempty open on a product to actual
rational samples. At an already good geometric tuple, a bad coordinate
slice is covered by boundedly many supports of smaller dimension. This
avoids a density assumption on the full rational trace of any one fibre. -/
theorem Sample.trace_nonempty {X A y r t γ}
    (e : Sample S disc h ok X A y r t γ) (K : ℕ) {ι V : Type}
    [Fintype ι] [DecidableEq ι] (u : P → V) :
    ∀ᶠ i in atTop, ∀ F : (ι → V) → Prop, (∃ x, F x) →
      (∀ x j, F x → S.Cover (y i) K {z | ¬ F (Function.update x j (u z))}) →
      ∃ a : ι → P, (∀ j, a j ∈ A i) ∧ F (u ∘ a) := by
  filter_upwards [e.geometric K 1 one_pos] with i hi F hF hcover
  have step (I : Finset ι) : ∃ x, F x ∧ ∀ j ∈ I, ∃ z ∈ A i, x j = u z := by
    induction I using Finset.induction_on with
    | empty => exact hF.imp fun _ h => ⟨h,by simp⟩
    | @insert j I hj ih =>
      obtain ⟨x,hx,hI⟩ := ih
      have hstep : ∃ z ∈ A i, F (Function.update x j (u z)) := by
        by_contra! hbad
        have impossible (V : Set P) (hv : S.Cover (y i) K V)
            (ha : ∀ z ∈ A i, z ∈ V) : False := by
          have h := hi V hv
          rw [filter_true_of_mem ha,one_mul] at h
          exact h.false
        exact impossible _ (hcover x j hx) hbad
      obtain ⟨z,hz,hz'⟩ := hstep
      refine ⟨Function.update x j (u z),hz',?_⟩
      intro l hl
      rcases mem_insert.mp hl with rfl | hl
      · exact ⟨z,hz,Function.update_self ..⟩
      rw [Function.update_of_ne (show l ≠ j from fun h => hj (h ▸ hl))]
      exact hI l hl
  obtain ⟨x,hx,hx'⟩ := step univ
  choose a ha he using fun j => hx' j (mem_univ _)
  exact ⟨a,ha,(show x = u ∘ a from funext he) ▸ hx⟩

/-- A smaller power is eventually negligible with any fixed implied constant. -/
theorem eventually_rpow_le {e γ c : ℝ} (C : ℝ) (hc : 0 < c) (he : e < γ) :
    ∀ᶠ X : ℝ in atTop, C * X ^ e ≤ c * X ^ γ := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr he)).eventually_ge_atTop (C/c)] with X hx hX
  calc
    _ ≤ (c * X ^ (γ-e)) * X ^ e :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀' hc).mp hX) (Real.rpow_nonneg hx.le _)
    _ = _ := by rw [mul_assoc, ← Real.rpow_add hx, sub_add_cancel]

/-- Selection first fixes the dimension r. We can then remove all sites
below the height threshold for r, leaving polynomially many escaping sites.
No independent convergence assumption on normalized heights is needed. -/
theorem sample_of_failure (hd : S.Decomposition)
    (hok : ∀ {A T : Finset P}, ok A → T ⊆ A → ok T)
    (hb : 0 ≤ β) (hlow : LowBound S h α β) (hf : ¬ PointBound disc ok β) :
    ∃ X A y r γ, β < γ ∧ Sample S disc h ok X A y r (α r) γ := by
  obtain ⟨γ,X,E,hβγ,hx,hE⟩ := failure_sequence hb hf
  have hγ := hb.trans_lt hβγ
  have hg : Tendsto (fun i => ((E i).card : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun i => (hE i).2.2.2) ((tendsto_rpow_atTop hγ).comp hx)
  obtain ⟨u,hu,y,A,r,B,c,hr,hc,hs,he⟩ := SupportSystem.selectGeometric (S := S) hg
  let Z := X ∘ u
  have hz : Tendsto Z atTop atTop := hx.comp hu.tendsto_atTop
  let small (i : ℕ) (x : P) := h x < α r * Real.log (Z i)
  let T i := (A i).filter (fun x => ¬ small i x)
  have ht (i) : T i ⊆ A i := filter_subset _ _
  have hsub (i) (x) (hx : x ∈ A i) : x ∈ E (u i) ∧ x ∈ S.points (y i) := by
    rw [(hs i).2.2.1] at hx
    exact S.mem_trace.mp hx
  have hm (i) : c * Z i ^ γ ≤ ((A i).card : ℝ) :=
    (mul_le_mul_of_nonneg_left (hE (u i)).2.2.2 hc.le).trans (hs i).2.2.2
  obtain ⟨C, _, hC⟩ := hlow r B hr ((γ-β)/2) (by linarith)
  have hh : ∀ᶠ i in atTop, ((A i).card : ℝ) ≤ 2 * (T i).card := by
    have hl := eventually_rpow_le C (show 0 < c/2 by positivity)
      (show β + (γ-β)/2 < γ by linarith)
    filter_upwards [hz.eventually hl] with i hi
    have hc' := hC (Z i) (hE (u i)).1 (y i) (hs i).1 (hs i).2.1
      ((A i).filter (small i)) (fun x hx =>
        ⟨(hsub i x (mem_filter.mp hx).1).2, (mem_filter.mp hx).2⟩)
    have heq : (((A i).filter (small i)).card : ℝ) + (T i).card = (A i).card := by
      exact_mod_cast card_filter_add_card_filter_not (s := A i) (small i)
    linarith [hm i]
  have hgeo : S.GeometricEscape T y := he.retain (by
    filter_upwards [hh] with i hi
    exact ⟨ht i, by exact_mod_cast hi⟩)
  have hesc := hgeo.escapes hd (fun i => (hs i).2.1)
  refine ⟨Z,T,y,r,γ,hβγ,hr,hγ,hz,fun i => (hE (u i)).1,
    ⟨B,fun i => ⟨(hs i).1,(hs i).2.1⟩⟩,?_,?_,?_,?_,hesc,hgeo⟩
  · exact fun i => hok (hE (u i)).2.1 (fun x hx => (hsub i x (ht i hx)).1)
  · exact fun i x hx => (hE (u i)).2.2.1 x (hsub i x (ht i hx)).1
  · exact fun i x hx => ⟨(hsub i x (ht i hx)).2, le_of_not_gt (mem_filter.mp hx).2⟩
  refine ⟨c/2, by positivity, ?_⟩
  filter_upwards [hh] with i hi
  linarith [hm i]

end

section

variable {P Y : Type} {S : SupportSystem P Y} {h : P → ℝ}
  {disc : P → ℕ} {ok : Finset P → Prop} {β b₀ c : ℝ} {α : ℕ → ℝ} {n : ℕ}

/-- Explicit handoff between the support selection and comparison arguments.
The subsequence and support parameters are fixed before the product length.
The constant in `ProductBound` may still depend on that length. -/
def ProductControl (S : SupportSystem P Y) (disc : P → ℕ) (h : P → ℝ)
    (ok : Finset P → Prop) (n : ℕ) (b₀ c : ℝ) : Prop :=
  ∀ {X A y r a γ}, 0 ≤ a → Sample S disc h ok X A y r a γ →
    ∃ u : ℕ → ℕ, StrictMono u ∧ ∃ (d N : ℕ) (C₁ : ℝ),
      ∀ lam μ : ℝ, 0 < lam → lam < μ → μ < γ → ∀ s : ℕ, 2 ≤ s →
        ProductBound (X ∘ u) s r n d N C₁ a lam μ (s*b₀+c)

variable {X : ℕ → ℝ} {A : ℕ → Finset P} {y : ℕ → Y} {r : ℕ} {t γ : ℝ}

/-- Growth needed for the auxiliary prime selection, valid also at very
small positive endpoints. -/
theorem Sample.growth (e : Sample S disc h ok X A y r t γ) {μ : ℝ} (hμ : μ < γ) :
    Tendsto (fun i => ((A i).card : ℝ) / X i ^ μ) atTop atTop := by
  obtain ⟨c,hc,hm⟩ := e.many
  apply tendsto_atTop.mpr
  intro C
  filter_upwards [e.tends.eventually (eventually_rpow_le C hc hμ), hm] with i hi hi'
  exact (le_div_iff₀ (Real.rpow_pos_of_pos (by linarith [e.large i] : 0 < X i) μ)).mpr
    (hi.trans hi')

/-- The cutoff supplies a uniform logarithmic height bound independently
of any product length. -/
theorem Sample.log_height (e : Sample S disc h ok X A y r t γ)
    (hdisc : ∀ x, 0 < disc x) (hcut : HeightCutoff disc h) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop, ∀ x ∈ A i, h x ≤ C * Real.log (X i) := by
  obtain ⟨C,hC,hc⟩ := hcut
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [(Real.tendsto_log_atTop.comp e.tends).eventually_ge_atTop 1] with i hi x hx
  have hd := Real.log_le_log (by exact_mod_cast hdisc x : 0 < (disc x : ℝ)) (e.bound i x hx)
  exact (hc x).trans (by
    rw [mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by change 1 ≤ Real.log (X i) at hi; linarith) hC.le)

theorem ProductControl.slope (hp : ProductControl S disc h ok n b₀ c) (ht : 0 ≤ t)
    (e : Sample S disc h ok X A y r t γ) :
    γ + ((r : ℝ) / n) * t ≤ b₀ := by
  obtain ⟨u,hu,d,N,C₁,hprod⟩ := hp ht e
  exact positive_height_bound (c := c) (e.tends.comp hu.tendsto_atTop) e.exponent
    (fun lam μ hl hlμ hμ => ⟨d,N,C₁,hprod lam μ hl hlμ hμ⟩)

/-- A height threshold balances two bounds, one for a single support and
one for products. -/
theorem count_of_low (hd : S.Decomposition)
    (hok : ∀ {A T : Finset P}, ok A → T ⊆ A → ok T)
    (hp : ProductControl S disc h ok n b₀ c)
    (hb : 0 ≤ β) (ha : ∀ r, 0 < r → 0 ≤ α r) (hl : LowBound S h α β)
    (hbal : ∀ r : ℕ, 0 < r → b₀ ≤ β + ((r : ℝ) / n) * α r) :
    PointBound disc ok β := by
  by_contra hf
  obtain ⟨X,A,y,r,γ,he,e⟩ := sample_of_failure hd hok hb hl hf
  have hsl := hp.slope (ha r e.pos) e
  linarith [hbal r e.pos]

theorem low_zero (S : SupportSystem P Y) (β : ℝ) (hh : ∀ x, 0 ≤ h x) :
    LowBound S h (fun _ => 0) β := by
  intro r B hr ε hε
  refine ⟨1, one_pos, ?_⟩
  intro X hx y hy hB A ha
  have hA : A = ∅ := eq_empty_iff_forall_notMem.mpr fun x hmem =>
    (hh x).not_gt (by simpa using (ha x hmem).2)
  rw [hA, card_empty, Nat.cast_zero, one_mul]
  exact Real.rpow_nonneg (by linarith) _

/-- The main exponent without a projective counting input. -/
theorem main_bound (hd : S.Decomposition) (hh : ∀ x, 0 ≤ h x)
    (hb : 0 ≤ b₀) (hp : ProductControl S disc h AllPoints n b₀ 0) :
    PointBound disc AllPoints b₀ :=
  count_of_low (α := fun _ => 0) hd (fun _ _ => trivial) hp hb (fun _ _ => le_rfl)
    (low_zero S b₀ hh) (fun _ _ => by simp)

end

end BeyondBox.NewPoints
