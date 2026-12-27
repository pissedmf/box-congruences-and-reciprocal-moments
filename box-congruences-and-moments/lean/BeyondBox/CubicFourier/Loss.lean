module

public import BeyondBox.CubicFourier.Step

/-!
# Costs of averaging with sparse repeated shifts
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier


open scoped ComplexConjugate

variable {X Y : Type*} [AddCommGroup X]

def stepLoss (M B D C : ℝ) (e : ℕ) : ℝ :=
  M * B ^ 2 * (C + 64 * e * M * D ^ 2) + 1

lemma stepLoss_nonneg {M B D C : ℝ} {e : ℕ} (hM : 0 ≤ M) (hC : 0 ≤ C) :
    0 ≤ stepLoss M B D C e := by
  unfold stepLoss
  positivity

theorem corr_bound {f : X → ℂ} {D : ℝ} (h : ∀ x, ‖f x‖ ≤ D) (a b x : X) :
    ‖corr f a b x‖ ≤ D ^ 2 := by
  rw [corr, norm_mul, Complex.norm_conj, sq]
  exact mul_le_mul (h _) (h _) (norm_nonneg _) ((norm_nonneg _).trans (h x))

omit [AddCommGroup X] in
theorem sum_bound {f : X → ℂ} {D : ℝ} (h : ∀ x, ‖f x‖ ≤ D) (S : Finset X) :
    ‖∑ x ∈ S, f x‖ ≤ (#S : ℝ) * D := by
  refine (norm_sum_le _ _).trans ?_
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul S (fun x => ‖f x‖) D (fun x _ => h x)

private lemma cost {R n M B D A C δ : ℝ} {e : ℕ}
    (hn : 0 ≤ n) (hM : 0 ≤ M) (hA : 0 ≤ A) (hC : 0 ≤ C) (hd : 0 ≤ δ)
    (ht : 1 ≤ 64 * n * δ ^ 2)
    (hs : (n * R) ^ 2 ≤ M * A * B ^ 2 *
        (n * (n * (C * A * δ ^ 2) + e * (M * A * D ^ 2)))) :
    R ≤ stepLoss M B D C e * A * δ := by
  have hn' : 0 < n := lt_of_le_of_ne hn fun h => by
    rw [← h] at ht
    norm_num at ht
  have he := mul_le_mul_of_nonneg_left ht (show 0 ≤ (e : ℝ) * (M * A * D ^ 2) by positivity)
  have hx : M * B ^ 2 * (C + 64 * e * M * D ^ 2) ≤ stepLoss M B D C e ^ 2 := by
    unfold stepLoss
    nlinarith [sq_nonneg (M * B ^ 2 * (C + 64 * e * M * D ^ 2) + 1/2)]
  apply le_of_mul_le_mul_left _ hn'
  apply le_of_sq_le_sq _ (mul_nonneg hn (mul_nonneg
    (mul_nonneg (stepLoss_nonneg hM hC) hA) hd))
  calc
    _ ≤ _ := hs
    _ ≤ M * A * B ^ 2 * (n * (n * (C * A * δ ^ 2) +
        e * (M * A * D ^ 2) * (64 * n * δ ^ 2))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (by simpa using he)) hn) (by positivity)
    _ = M * B ^ 2 * (C + 64 * e * M * D ^ 2) * (n * A * δ) ^ 2 := by ring
    _ ≤ stepLoss M B D C e ^ 2 * (n * A * δ) ^ 2 := by gcongr
    _ = _ := by ring

theorem power_step (S T : Finset X) (g f : X → ℂ) (π : X → Y)
    (E : X → Finset Y) {e : ℕ} {M B D A C δ : ℝ}
    (hM : 0 ≤ M) (hA : 0 ≤ A) (hC : 0 ≤ C) (hd : 0 ≤ δ)
    (hs : (#S : ℝ) ≤ M * A) (ht : 1 ≤ 64 * (#T : ℝ) * δ ^ 2)
    (hinj : Set.InjOn π ↑T) (he : ∀ a, #(E a) ≤ e)
    (hg : ∀ x, ‖g x‖ ≤ B) (hf : ∀ x, ‖f x‖ ≤ D)
    (period : ∀ t ∈ T, ∀ x, g (x + t) = g x) (space : ∀ t ∈ T, Room S f t)
    (good : ∀ a ∈ T, ∀ b ∈ T, π b ∉ E a → ‖∑ x ∈ S, corr f a b x‖ ≤ C * A * δ ^ 2) :
    ‖∑ x ∈ S, g x * f x‖ ≤ stepLoss M B D C e * A * δ := by
  refine cost (by positivity) hM hA hC hd ht
    ((step S T g f hg period space).trans ?_)
  refine mul_le_mul (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) ?_
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun a ha => sparse_sum T π hinj (E a) e (he a) _ (by positivity)
    (by positivity) (fun b _ => ?_) (good a ha)
  exact (sum_bound (corr_bound hf a b) S).trans
    (mul_le_mul_of_nonneg_right hs (sq_nonneg _))

end BeyondBox.CubicFourier

namespace BeyondBox.CubicFourier

open scoped ComplexConjugate

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Physical window, two sets of shifts and reduction at the terminal prime. -/
structure Windows (X Y : Type*) [AddCommGroup X] [AddCommGroup Y]
    (S : Finset X) (w : X → ℂ) (M A δ : ℝ) where
  T : Finset X
  U : Finset X
  π : X →+ Y
  hM : 0 ≤ M
  hA : 0 ≤ A
  hd : 0 ≤ δ
  hS : (#S : ℝ) ≤ M * A
  hT : 1 ≤ 64 * (#T : ℝ) * δ ^ 2
  hU : 1 ≤ 64 * (#U : ℝ) * (δ ^ 2) ^ 2
  injT : Set.InjOn π ↑T
  injU : Set.InjOn π ↑U
  roomT : ∀ t ∈ T, Room S w t
  roomU : ∀ t ∈ T, ∀ u ∈ U, ∀ x, w x ≠ 0 → x - t - u ∈ S

def loss (M C : ℝ) : ℝ :=
  stepLoss M 3 9 (stepLoss M 9 9 C 3) 1

theorem loss_nonneg {M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) :
    0 ≤ loss M C :=
  stepLoss_nonneg hM (stepLoss_nonneg hM hC)

variable {S : Finset X} {w : X → ℂ} {M A δ C : ℝ}

def Four (W : Windows X Y S w M A δ) (f : X → ℂ) (C : ℝ) : Prop :=
  ∀ a ∈ W.T, ∀ b ∈ W.T, ∀ u ∈ W.U, ∀ v ∈ W.U,
    Separated (W.π (u + a)) (W.π (u + b)) (W.π (v + a)) (W.π (v + b)) →
    ‖∑ x ∈ S, corr (corr (fun z => w z * f z) a b) u v x‖ ≤ C * A * (δ ^ 2) ^ 2

/-- Only separated terminal corners need cancellation. The first diagonal costs one
shift per row, the second step loses at most three. -/
theorem twice (W : Windows X Y S w M A δ) (g h f : X → ℂ) (hC : 0 ≤ C)
    (bw : ∀ x, ‖w x‖ ≤ 1) (bg : ∀ x, ‖g x‖ ≤ 3) (bh : ∀ x, ‖h x‖ ≤ 3)
    (bf : ∀ x, ‖f x‖ ≤ 3) (pg : ∀ t ∈ W.T, ∀ x, g (x + t) = g x)
    (ph : ∀ t ∈ W.U, ∀ x, h (x + t) = h x) (term : Four W f C) :
    ‖∑ x ∈ S, g x * (h x * (w x * f x))‖ ≤ loss M C * A * δ := by
  let r := fun x => w x * f x
  have br (x) : ‖r x‖ ≤ 3 := by
    simp only [r, norm_mul]
    exact (mul_le_mul (bw x) (bf x) (norm_nonneg _) zero_le_one).trans (by norm_num)
  refine power_step S W.T g (fun x => h x * r x) W.π (fun a => {W.π a})
    W.hM W.hA (stepLoss_nonneg W.hM hC) W.hd W.hS W.hT W.injT
    (fun a => (card_singleton _).le) bg ?_ pg ?_ ?_
  · intro x
    rw [norm_mul]
    exact (mul_le_mul (bh x) (br x) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · intro t ht x hx
    exact W.roomT t ht x fun hz => hx (by simp [r, hz])
  · intro a ha b hb hba
    have hab : W.π a ≠ W.π b := fun e => hba (mem_singleton.mpr e.symm)
    have decomp (x) : corr (fun z => h z * r z) a b x = corr h a b x * corr r a b x := by
      simp only [corr, map_mul]
      ring
    simp_rw [decomp]
    refine power_step S W.U (corr h a b) (corr r a b) W.π
      (fun u => banned (W.π a) (W.π b) (W.π u))
      W.hM W.hA hC (sq_nonneg _) W.hS W.hU W.injU (fun _ => banned_card _ _ _)
      ?_ ?_ ?_ ?_ ?_
    · exact fun x => (corr_bound bh a b x).trans (by norm_num)
    · exact fun x => (corr_bound br a b x).trans (by norm_num)
    · intro t ht x
      simp only [corr, add_right_comm x t, ph t ht]
    · intro t ht x hx
      have hx' : w (x + a) ≠ 0 := fun hz => hx (by simp [corr, r, hz])
      exact ⟨by simpa using (W.roomT a ha _ hx').2, by simpa using W.roomU a ha t ht _ hx'⟩
    · exact fun u hu v hv h => term a ha b hb u hu v hv (separated W.π hab h)

end BeyondBox.CubicFourier

namespace BeyondBox.CubicFourier

variable {X Y₁ Y₂ Y₃ : Type*} [AddCommGroup X]
    [AddCommGroup Y₁] [AddCommGroup Y₂] [AddCommGroup Y₃]
    {S : Finset X} {w : X → ℂ} {M A δ C : ℝ}

def center (r : X → ℂ) (x : X) : ℂ := r x - 1

theorem center_bound {r : ℝ} (h0 : 0 ≤ r) (h3 : r ≤ 3) : ‖(r : ℂ) - 1‖ ≤ 3 := by
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- By telescoping, it suffices to center the terminal factor. Dummy period-one
factors let us always use four translates, even for the first two terms. -/
theorem zero_mode (W₁ : Windows X Y₁ S w M A δ) (W₂ : Windows X Y₂ S w M A δ)
    (W₃ : Windows X Y₃ S w M A δ) (r₁ r₂ r₃ : X → ℂ)
    (hC : 0 ≤ C) (bw : ∀ x, ‖w x‖ ≤ 1)
    (b₁ : ∀ x, ‖r₁ x‖ ≤ 3) (b₂ : ∀ x, ‖r₂ x‖ ≤ 3)
    (bc₁ : ∀ x, ‖center r₁ x‖ ≤ 3) (bc₂ : ∀ x, ‖center r₂ x‖ ≤ 3)
    (bc₃ : ∀ x, ‖center r₃ x‖ ≤ 3)
    (p₁₂ : ∀ t ∈ W₂.T, ∀ x, r₁ (x + t) = r₁ x)
    (p₁₃ : ∀ t ∈ W₃.T, ∀ x, r₁ (x + t) = r₁ x)
    (p₂₃ : ∀ t ∈ W₃.U, ∀ x, r₂ (x + t) = r₂ x)
    (t₁ : Four W₁ (center r₁) C) (t₂ : Four W₂ (center r₂) C)
    (t₃ : Four W₃ (center r₃) C) :
    ‖(∑ x ∈ S, r₁ x * (r₂ x * (w x * r₃ x))) - ∑ x ∈ S, w x‖ ≤
      3 * loss M C * A * δ := by
  let one := fun _ : X => (1 : ℂ)
  have b : ∀ x, ‖one x‖ ≤ 3 := by intro; norm_num [one]
  have h₁ := twice W₁ one one _ hC bw b b bc₁ (by intros; rfl) (by intros; rfl) t₁
  have h₂ := twice W₂ r₁ one _ hC bw b₁ b bc₂ p₁₂ (by intros; rfl) t₂
  have h₃ := twice W₃ r₁ r₂ _ hC bw b₁ b₂ bc₃ p₁₃ p₂₃ t₃
  rw [← sum_sub_distrib]
  have split (x : X) : r₁ x * (r₂ x * (w x * r₃ x)) - w x =
      one x * (one x * (w x * center r₁ x)) +
      r₁ x * (one x * (w x * center r₂ x)) + r₁ x * (r₂ x * (w x * center r₃ x)) := by
    simp only [one, center]
    ring
  simp_rw [split, sum_add_distrib]
  exact (norm_add_le _ _).trans ((add_le_add
    ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq (by ring))

end BeyondBox.CubicFourier

namespace BeyondBox.CubicFourier

variable {I Y J : Type*}

/-- Rational points on contracted curve components and the isolated part.
The components may be empty on rational points. -/
structure Components (S : Finset I) (g : I → Y) (J : Type*) (p d : ℕ) where
  curves : Finset J
  locus : J → Finset I
  value : J → Y
  size : #curves ≤ d
  points : ∀ C ∈ curves, #(locus C) ≤ d * p
  constant : ∀ C ∈ curves, ∀ x ∈ locus C, g x = value C
  isolated : ∀ y, #((S.filter fun i => g i = y) \ curves.biUnion locus) ≤ d

/-- At most d values acquire a positive-dimensional contribution. -/
theorem bounded_fibres {S : Finset I} {g : I → Y} {p d : ℕ}
    (h : Components S g J p d) :
    ∃ E : Finset Y, #E ≤ d ∧
      (∀ y, #(S.filter fun i => g i = y) ≤ d + d * (d * p)) ∧
      ∀ y ∉ E, #(S.filter fun i => g i = y) ≤ d := by
  classical
  let D := h.curves.biUnion h.locus
  refine ⟨h.curves.image h.value, card_image_le.trans h.size, ?_, ?_⟩
  · intro y
    let T := S.filter fun i => g i = y
    have hD : #D ≤ d * (d * p) := calc
      _ ≤ ∑ C ∈ h.curves, #(h.locus C) := card_biUnion_le
      _ ≤ #h.curves * (d * p) := by
        simpa using sum_le_card_nsmul h.curves (fun C => #(h.locus C)) (d * p) h.points
      _ ≤ _ := Nat.mul_le_mul_right _ h.size
    have hs : T ⊆ (T \ D) ∪ D := by
      intro i hi
      by_cases hd : i ∈ D
      · exact mem_union_right _ hd
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hi, hd⟩)
    exact (card_le_card hs).trans
      ((card_union_le _ _).trans (Nat.add_le_add (h.isolated y) hD))
  · intro y hy
    have hs : (S.filter fun i => g i = y) ⊆ (S.filter fun i => g i = y) \ D := by
      intro i hi
      refine mem_sdiff.mpr ⟨hi, fun hd => ?_⟩
      obtain ⟨C, hc, hci⟩ := mem_biUnion.mp hd
      exact hy (mem_image.mpr ⟨C, hc, (h.constant C hc i hci).symm.trans (mem_filter.mp hi).2⟩)
    exact (card_le_card hs).trans (h.isolated y)

end BeyondBox.CubicFourier
