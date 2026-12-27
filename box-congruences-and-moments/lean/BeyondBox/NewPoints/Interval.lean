module

public import BeyondBox.NewPoints.Abel

/-!
# Height intervals and the two slope inequalities
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.MovingSupports
open scoped Classical

namespace BeyondBox.NewPoints

open scoped Topology

variable {P Y : Type} {S : SupportSystem P Y} {h : P → ℝ} {disc : P → ℕ}
  {X : ℕ → ℝ} {A : ℕ → Finset P} {y : ℕ → Y} {r n g : ℕ} {α γ b₀ : ℝ}

/-- An interval with height α log X + o(log X) uniformly in its points.
Only the lower half of the asserted order of growth of the population
is needed. A fixed fraction of the population therefore suffices. -/
structure Interval (disc : P → ℕ) (h : P → ℝ) (X : ℕ → ℝ) (A : ℕ → Finset P)
    (α γ : ℝ) : Prop where
  tends : Tendsto X atTop atTop
  large : ∀ i, 2 ≤ X i
  pos : 0 < γ
  below : ∀ i, Below disc (X i) (A i)
  size : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ᶠ i in atTop, c * X i ^ (γ-ε) ≤ ((A i).card : ℝ)
  band : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ A i,
    (α-ε) * Real.log (X i) ≤ h x ∧ h x < (α+ε) * Real.log (X i)

/-- Translation of the normalized asymptotics in the paper. -/
theorem of_normalized (ht : Tendsto X atTop atTop) (hl : ∀ i, 2 ≤ X i)
    (hg : 0 < γ) (hd : ∀ i, Below disc (X i) (A i))
    (hne : ∀ᶠ i in atTop, (A i).Nonempty)
    (hsize : Tendsto (fun i => Real.log ((A i).card) / Real.log (X i)) atTop (𝓝 γ))
    (hh : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop, ∀ x ∈ A i,
      |h x / Real.log (X i) - α| < ε) : Interval disc h X A α γ := by
  have hlog (i) := Real.log_pos (show 1 < X i from by linarith [hl i])
  refine ⟨ht,hl,hg,hd,?_,?_⟩
  · intro ε hε
    refine ⟨1,one_pos,?_⟩
    filter_upwards [hne,hsize.eventually (Ioi_mem_nhds (show γ-ε < γ by linarith))]
      with i hi hs
    rw [one_mul, Real.rpow_def_of_pos (by linarith [hl i] : 0 < X i), mul_comm]
    refine le_trans ?_ (Real.exp_log (show 0 < ((A i).card : ℝ) from
      Nat.cast_pos.mpr (card_pos.mpr hi))).le
    exact Real.exp_le_exp.mpr ((le_div_iff₀ (hlog i)).mp (le_of_lt hs))
  intro ε hε
  filter_upwards [hh ε hε] with i hi x hx
  obtain ⟨ha,hb⟩ := abs_lt.mp (hi x hx)
  exact ⟨(le_div_iff₀ (hlog i)).mp (by linarith),(div_lt_iff₀ (hlog i)).mp (by linarith)⟩

namespace Interval

variable (w : Interval disc h X A α γ)

include w

theorem grows : Tendsto (fun i => ((A i).card : ℝ)) atTop atTop := by
  have hg := w.pos
  obtain ⟨c,hc,hm⟩ := w.size (γ/2) (by positivity)
  apply tendsto_atTop.mpr
  intro C
  filter_upwards [hm,w.tends.eventually (eventually_rpow_le C hc
    (show 0 < γ-γ/2 by linarith))] with i hi he
  simpa using he.trans hi

/-- Select once, keeping the same two exponents for every error tolerance. -/
theorem select (S : SupportSystem P Y) :
    ∃ (u : ℕ → ℕ) (T : ℕ → Finset P) (y : ℕ → Y) (r B : ℕ), StrictMono u ∧
      0 < r ∧ (∀ i, S.dim (y i) = r ∧ S.degree (y i) ≤ B) ∧
      (∀ i, ∀ x ∈ T i, x ∈ A (u i) ∧ x ∈ S.points (y i)) ∧
      S.GeometricEscape T y ∧ Interval disc h (X ∘ u) T α γ := by
  obtain ⟨u,hu,y,T,r,B,c,hr,hc,hs,he⟩ := SupportSystem.selectGeometric (S := S) w.grows
  have sub (i) (x) (hx : x ∈ T i) : x ∈ A (u i) ∧ x ∈ S.points (y i) := by
    rw [(hs i).2.2.1] at hx
    exact S.mem_trace.mp hx
  refine ⟨u,T,y,r,B,hu,hr,fun i => ⟨(hs i).1,(hs i).2.1⟩,sub,he,
    w.tends.comp hu.tendsto_atTop,fun i => w.large (u i),w.pos,
    fun i x hx => w.below _ _ (sub i x hx).1,?_,?_⟩
  · intro ε hε
    obtain ⟨k,hk,hk'⟩ := w.size ε hε
    refine ⟨c*k,by positivity,?_⟩
    filter_upwards [hu.tendsto_atTop.eventually hk'] with i hi
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hi hc.le).trans (hs i).2.2.2
  intro ε hε
  filter_upwards [hu.tendsto_atTop.eventually (w.band ε hε)] with i hi x hx
  exact hi x (sub i x hx).1

variable {B : ℕ} (hr : 0 < r) (hy : ∀ i, S.dim (y i) = r ∧ S.degree (y i) ≤ B)
  (hs : ∀ i, ∀ x ∈ A i, x ∈ S.points (y i))

include hr hy hs

/-- The retained height per site survives the limit, including α = 0. -/
theorem slope (hd : S.Decomposition) (hh : ∀ x, 0 ≤ h x) (he : S.GeometricEscape A y)
    (hprod : ProductControl S disc h AllPoints n b₀ 0) :
    γ + ((r:ℝ)/n)*α ≤ b₀ := by
  by_contra! hbad
  let k := (r:ℝ)/n
  have hk : 0 ≤ k := by unfold k; positivity
  have hi : 0 < (γ+k*α-b₀)/(1+k) := div_pos (sub_pos.mpr hbad) (by positivity)
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min w.pos hi)
  let a := max 0 (α-δ)
  let T := fun i => (A i).filter (fun x => a * Real.log (X i) ≤ h x)
  have ht : ∀ᶠ i in atTop, T i = A i := by
    filter_upwards [w.band δ hδ] with i hI
    apply filter_true_of_mem
    intro x hx
    change max 0 (α-δ) * Real.log (X i) ≤ h x
    rcases le_total 0 (α-δ) with hl|hl
    · rw [max_eq_right hl]
      exact (hI x hx).1
    rw [max_eq_left hl,zero_mul]
    exact hh x
  have hgeo : S.GeometricEscape T y := he.retain (by
    filter_upwards [ht] with i hi
    rw [hi]; exact ⟨Subset.rfl,by omega⟩)
  have hsample : Sample S disc h AllPoints X T y r a (γ-δ) := by
    refine ⟨hr,sub_pos.mpr (lt_min_iff.mp hδ').1,w.tends,w.large,⟨B,hy⟩,
      fun _ => trivial,fun i x hx => w.below _ _ (mem_filter.mp hx).1,
      fun i x hx => ⟨hs _ _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩,
      ?_,hgeo.escapes hd (fun i => (hy i).2),hgeo⟩
    obtain ⟨c,hc,h⟩ := w.size δ hδ
    refine ⟨c,hc,?_⟩
    filter_upwards [h,ht] with i hm hi
    rwa [hi]
  have hu : γ-δ + k*a ≤ b₀ := hprod.slope (le_max_left _ _) hsample
  have hl : k*(α-δ) ≤ k*a := mul_le_mul_of_nonneg_left (le_max_right _ _) hk
  have hgap := (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp hδ').2
  linarith only [hu,hl,hgap]

/-- Any height threshold strictly above the interval gives a population
bound with its own exponent. -/
theorem single {T : ℕ → ℝ} {β : ℝ} (ht : α < T r) (hl : LowBound S h T β) :
    γ ≤ β := by
  by_contra! hbad
  let ε := (γ-β)/3
  have hε : 0 < ε := by unfold ε; linarith
  obtain ⟨c,hc,hpop⟩ := w.size ε hε
  obtain ⟨C,_,hbound⟩ := hl r B hr ε hε
  have hk := eventually_rpow_le C (show 0 < c/2 by positivity)
    (show β+ε < γ-ε by unfold ε; linarith)
  obtain ⟨i,hi,hupper,hband⟩ := (hpop.and
    ((w.tends.eventually hk).and (w.band (T r - α) (sub_pos.mpr ht)))).exists
  have hu := hbound _ (w.large i) _ (hy i).1 (hy i).2 (A i) (by
    intro x hx
    have e := (hband x hx).2
    rw [show α+(T r-α)=T r by ring] at e
    exact ⟨hs i x hx,e⟩)
  have hp := mul_pos hc (Real.rpow_pos_of_pos
    (show 0 < X i from by linarith [w.large i]) (γ-ε))
  linarith

theorem pencil (ha : 0 ≤ α) (p : Pencil P h (n+1) 1) : γ ≤ (n+1:ℝ)*α := by
  by_contra! hbad
  obtain ⟨β,hβ,hγ⟩ := exists_between hbad
  have hp : 0 < (n+1:ℝ) := by positivity
  let t := β/(n+1:ℝ)
  have ht : α < t := (lt_div_iff₀' hp).mpr hβ
  apply hγ.not_ge
  refine w.single hr hy hs (T := fun _ => t) ht (p.low S (ha.trans ht.le) ?_)
  rw [div_one,Nat.cast_add,Nat.cast_one]
  exact (div_mul_cancel₀ _ hp.ne').le

theorem abel {V U Z W : Type} {p : Projective V Z W}
    {k : ℝ} (ha : 0 ≤ α) (hk : 0 < k)
    (a : Abel S h p U k) (hb : p.Estimate) : γ ≤ ((r:ℝ)+1)*α/k := by
  by_contra! hbad
  obtain ⟨β,hβ,hγ⟩ := exists_between hbad
  have hp : 0 < β := (show 0 ≤ ((r:ℝ)+1)*α/k by positivity).trans_lt hβ
  apply hγ.not_ge
  refine w.single hr hy hs ?_ (a.low hb hk hp.le)
  exact (lt_div_iff₀' (by positivity)).mpr ((div_lt_iff₀ hk).mp hβ)

end Interval

theorem dimension_bound (hn : 0 < n) (hg : 2 ≤ g) (hr : 0 < r) (hb : 0 ≤ b₀) :
    b₀*n*(r+1 : ℝ) / (n*(r+1) + r*(2*g-2) : ℝ) ≤ b₀*n/(n+g-1 : ℝ) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hg' : (2:ℝ) ≤ g := by exact_mod_cast hg
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hk : 0 < (2*g-2 : ℝ) := by linarith
  have hden : 0 < (n+g-1 : ℝ) := by linarith
  rw [div_le_div_iff₀ (by positivity) hden]
  have hgap := mul_nonneg (mul_nonneg hb hn'.le)
    (mul_nonneg (sub_nonneg.mpr hr') (show 0 ≤ (g:ℝ)-1 from by linarith))
  linarith only [hgap]

end BeyondBox.NewPoints
