module

public import BeyondBox.MovingSupports.Light
public import BeyondBox.MovingSupports.Score

/-!
# Homogeneous bivariate evaluation rows of controlled height
-/

@[expose] public section


noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.MovingSupports

variable {n : ℕ}

def xDeg : Index n → ℕ
  | .inl z => z.1
  | .inr z => n + z.1

def yDeg : Index n → ℕ
  | .inl z => z.2
  | .inr z => z.2

def zDeg (i : Index n) := 3*n - (xDeg i + yDeg i)

theorem total_degree (i : Index n) : zDeg i + (xDeg i + yDeg i) = 3*n := by
  unfold zDeg
  rcases i with ⟨x,y⟩ | ⟨x,y⟩ <;> simp only [xDeg,yDeg] <;> omega

theorem exponents_injective : Function.Injective
    (fun i : Index n ↦ (xDeg i,yDeg i)) := by
  rintro (⟨x,y⟩ | ⟨x,y⟩) (⟨a,b⟩ | ⟨a,b⟩) h <;>
    simp [xDeg,yDeg,Fin.ext_iff] at * <;> omega

def mon {K : Type} [CommRing K] (a b : K) (i : Index n) :=
  a ^ xDeg i * b ^ yDeg i

def homMon {K : Type} [CommRing K] (d a b : K) (i : Index n) :=
  d ^ zDeg i * mon a b i

theorem homMon_scale {K : Type} [CommRing K] (d a b : K) (i : Index n) :
    homMon d (d*a) (d*b) i = d^(3*n) * mon a b i := by
  unfold homMon mon
  rw [mul_pow,mul_pow,← total_degree i,pow_add,pow_add]
  ring

namespace Chart

variable {P : Type} {N : ℕ} {A : Finset P} {primes : Finset ℕ}
    {R : Reductions P N} {X C : ℝ} (B : Chart R A primes X C)

def row (j k : Fin N) (x : P) (i : Index n) :=
  homMon (B.den x) (B.num x j) (B.num x k) i

theorem row_size (hX : 1 < X) (hC : 0 ≤ C) (j k : Fin N)
    (x : P) (hx : x ∈ A) (i : Index n) :
    |(B.row j k x i : ℝ)| ≤ X ^ (3*(n:ℝ)*(2*C+1)) := by
  have h0 : 0 < X := zero_lt_one.trans hX
  simp only [row,homMon,mon,Int.cast_mul,Int.cast_pow,abs_mul,abs_pow]
  calc
    _ ≤ (X^C)^zDeg i * ((X^C)^xDeg i * (X^C)^yDeg i) := by
      gcongr
      · exact B.den_bound x hx
      · exact B.num_bound x hx j
      · exact B.num_bound x hx k
    _ = (X^C)^(3*n) := by rw [← pow_add,← pow_add,total_degree]
    _ = X ^ (C*((3*n:ℕ):ℝ)) := (rpow_mul_natCast h0.le _ _).symm
    _ ≤ _ := by
      apply rpow_le_rpow_of_exponent_le hX.le
      push_cast
      nlinarith [(Nat.cast_nonneg (α := ℝ) n)]

theorem row_mod (j k : Fin N) {p : ℕ} (hp : p ∈ primes) (x : P) (hx : x ∈ A)
    (hg : R.good p x) (i : Index n) :
    (B.row j k x i : ZMod p) =
      (B.den x : ZMod p)^(3*n) * mon (R.point p x j) (R.point p x k) i := by
  simp only [row,homMon,mon,Int.cast_mul,Int.cast_pow,B.reduce p hp _ hx hg]
  exact homMon_scale _ _ _ i

theorem row_rat (j k : Fin N) (x : P) (hx : x ∈ A) (i : Index n) :
    (B.row j k x i : ℚ) =
      (B.den x : ℚ)^(3*n) * mon (B.coord x j) (B.coord x k) i := by
  have hd : (B.den x : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (B.den_ne x hx)
  have he := homMon_scale (B.den x : ℚ) (B.coord x j) (B.coord x k) i
  rw [coord,coord,mul_div_cancel₀ _ hd,mul_div_cancel₀ _ hd] at he
  simpa only [row,homMon,mon,coord,Int.cast_mul,Int.cast_pow] using he

theorem row_congr (j k : Fin N) {p : ℕ} (hp : p ∈ primes) [Fact p.Prime]
    (x : P) (hx : x ∈ A) (y : P) (hy : y ∈ A)
    (h : collision (R.good p) (R.point p) x y) :
    ∃ (c : ℤ) (w : Index n → ℤ), B.row j k x + c • B.row j k y = (p:ℤ) • w := by
  let d (z : P) := (B.den z : ZMod p) ^ (3*n)
  have hy' : d y ≠ 0 := pow_ne_zero _ (B.unit p hp y hy h.2.1)
  obtain ⟨c,hc⟩ := ZMod.intCast_surjective (-(d x)/d y)
  have hd : (c:ZMod p) * d y = -d x := by rw [hc,div_mul_cancel₀ _ hy']
  have he (i : Index n) : (p:ℤ) ∣ B.row j k x i + c * B.row j k y i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_add,Int.cast_mul,
      B.row_mod j k hp x hx h.1,B.row_mod j k hp y hy h.2.1,h.2.2.1]
    rw [← mul_assoc,hd,neg_mul,add_neg_cancel]
  choose w hw using he
  exact ⟨c,w,funext hw⟩

end Chart
end BeyondBox.MovingSupports

end

/-!
## Independent coordinates and determinant escape
-/


noncomputable section

open Finset
open scoped Classical BigOperators

namespace BeyondBox.MovingSupports

variable {P : Type} {N n : ℕ} {A : Finset P} {primes : Finset ℕ}
    {R : Reductions P N} {X C : ℝ}

/-- The nontrivial bivariate monomials remain linearly independent on
the fibre. Only degree 3n is needed at auxiliary size n. -/
def IndependentPair (B : Chart R A primes X C) (F : Set P)
    (degree : (P → ℚ) → Prop) (n : ℕ) : Prop :=
  ∃ j k : Fin N, ∀ c : Index n → ℚ, c ≠ 0 →
    let f := fun x ↦ ∑ i, c i * mon (B.coord x j) (B.coord x k) i
    degree f ∧ ∃ x ∈ F, f x ≠ 0

private theorem linear_row (L : (Index n → ℤ) →ₗ[ℤ] ℤ) (v : Index n → ℤ) :
    (∑ i, L (Pi.single i 1) * v i) = L v := by
  have h : (∑ i, v i • (Pi.single i 1 : Index n → ℤ)) = v := by
    ext j
    simp [Pi.single_apply]
  calc
    _ = ∑ i, L (v i • (Pi.single i 1 : Index n → ℤ)) := by
      exact sum_congr rfl fun i _ ↦ by rw [map_smul,smul_eq_mul,mul_comm]
    _ = _ := by rw [← map_sum,h]

theorem IndependentPair.rows {F : Set P} {degree : (P → ℚ) → Prop}
    {B : Chart R A primes X C} (h : IndependentPair B F degree n)
    (ha : 0 < (A.card : ℝ))
    (he : ∀ f, degree f → (∃ x ∈ F, f x ≠ 0) →
       ((A.filter (fun x ↦ f x = 0)).card : ℝ) < tolerance n * A.card) :
    ∃ j k : Fin N, SparseRows (fun x : A ↦ B.row (n := n) j k x) (tolerance n) := by
  obtain ⟨j,k,hj⟩ := h
  refine ⟨j,k,?_⟩
  intro L hL
  let c (i : Index n) : ℚ := L (Pi.single i 1)
  have hc : c ≠ 0 := by
    intro h0
    apply hL
    apply LinearMap.ext
    intro v
    rw [← linear_row L v]
    have hz (i) : L (Pi.single i 1) = 0 := by
      have hh := congrFun h0 i
      simpa [c] using hh
    simp [hz]
  let f (x) := ∑ i, c i * mon (B.coord x j) (B.coord x k) i
  have hrows (x : P) (hx : x ∈ A) :
      ((L (B.row j k x) : ℤ) : ℚ) = (B.den x : ℚ)^(3*n)*f x := by
    rw [← linear_row]
    unfold f c
    rw [Int.cast_sum,mul_sum]
    exact sum_congr rfl fun i _ ↦ by rw [Int.cast_mul,B.row_rat j k x hx]; ring
  obtain ⟨hd,hn⟩ := hj c hc
  have hsub : A.filter (fun x ↦ L (B.row j k x) = 0) ⊆ A.filter (fun x ↦ f x = 0) := by
    intro x hx
    obtain ⟨hx,hz⟩ := mem_filter.mp hx
    have hh := hrows x hx
    rw [hz,Int.cast_zero] at hh
    exact mem_filter.mpr ⟨hx,(mul_eq_zero.mp hh.symm).resolve_left
      (pow_ne_zero _ (Int.cast_ne_zero.mpr (B.den_ne x hx)))⟩
  rw [avg_bit A (fun x ↦ L (B.row j k x) = 0)]
  exact (div_le_iff₀ ha).mpr ((Nat.cast_le.mpr (card_le_card hsub)).trans (he f hd hn).le)

end BeyondBox.MovingSupports

end

/-!
## A prime retaining half the sites in light classes
-/


noncomputable section

open Finset Real
open scoped Classical BigOperators

namespace BeyondBox.MovingSupports

variable {P : Type} {N n : ℕ} {A : Finset P} {primes : Finset ℕ}
    {R : Reductions P N} {X C K ε : ℝ} {F : Set P} {degree : (P → ℚ) → Prop}

theorem Chart.selectLight (B : Chart R A primes X C) (hp : ∀ p ∈ primes, p.Prime)
    (ha : 0 < (A.card:ℝ)) (hX : 2 ≤ X) (hC : 0 ≤ C)
    (hK : 0 < K) (hε : 0 < ε) (hn : 0 < n)
    (hchoice : 4*K*(1+(2*C+1)*(6*(n:ℝ)+1)) < ε*n^2)
    (hs : ∀ p ∈ primes, (n:ℝ)^2 ≤ 2*K*p)
    (hl : ∀ p ∈ primes, 2*K*p ≤ (A.card:ℝ))
    (hb : ∀ p ∈ primes, C ≤ ε*p)
    (hm : 4*(ε*log X) ≤ ∑ p ∈ primes, weight p)
    (hf : log (Fintype.card (Equiv.Perm (Index n))) ≤ log X)
    (hi : IndependentPair B F degree n)
    (he : ∀ f, degree f → (∃ x ∈ F, f x ≠ 0) →
       ((A.filter (fun x ↦ f x = 0)).card : ℝ) < tolerance n * A.card) :
    ∃ p ∈ primes, ∃ T ⊆ A, A.card ≤ 2*T.card ∧ (∀ x ∈ T, R.good p x) ∧
      ∀ x ∈ T, ((T.filter (fun y ↦ R.point p x = R.point p y)).card : ℝ) ≤
        2*(T.card:ℝ)/(K*p) := by
  have : Nonempty A := (card_pos.mp (by exact_mod_cast ha)).to_subtype
  have hX' : 1 < X := by linarith
  have h0 := zero_lt_one.trans hX'
  let rel (p) (x y : A) := collision (R.good p) (R.point p) x.val y.val
  obtain ⟨j,k,hrow⟩ := hi.rows ha he
  have hh : heavyMass primes rel K < ε*log X := by
    refine heavy_bound hp hK hX' (by positivity : 0 ≤ 2*C+1) hn hchoice hs hf rel
      (fun x y ↦ B.collision_cost hp hX hC x x.property y y.property)
      (fun x ↦ B.row j k x) hrow (fun x i ↦ B.row_size hX' hC j k x x.property i) ?_
    intro p h x y hr
    have : Fact p.Prime := ⟨hp p h⟩
    exact B.row_congr j k h x x.property y y.property hr
  have hg := average_bad hp hε hC hb (fun p (x : A) ↦ R.good p x) (log_nonneg hX'.le)
    (fun x ↦ B.bad_cost hp h0 x x.property)
  obtain ⟨p,hp',hkeep⟩ := weighted_choice hp hm (fun p (x : A) ↦ R.good p x)
    (fun p (x : A) ↦ large (rel p) (1/(2*K*p)) x) hg hh
  exact ⟨p,hp',light_selection ha (R.good p) (R.point p) hK (hp p hp').pos (hl p hp') hkeep⟩

theorem Chart.selectGood (B : Chart R A primes X C) (hp : ∀ p ∈ primes, p.Prime)
    (ha : 0 < (A.card:ℝ)) (hX : 2 ≤ X) (hC : 0 ≤ C)
    (hε : 0 < ε) (hb : ∀ p ∈ primes, C ≤ ε*p)
    (hm : 4*(ε*log X) ≤ ∑ p ∈ primes, weight p) :
    ∃ p ∈ primes, ∃ T ⊆ A, A.card ≤ 2*T.card ∧ ∀ x ∈ T, R.good p x := by
  have : Nonempty A := (card_pos.mp (by exact_mod_cast ha)).to_subtype
  have hX' : 1 < X := by linarith
  have hg := average_bad hp hε hC hb (fun p (x : A) ↦ R.good p x) (log_nonneg hX'.le)
    (fun x ↦ B.bad_cost hp (zero_lt_one.trans hX') x x.property)
  have hh : (∑ p ∈ primes, weight p * (𝔼 _x : A, bit False)) < ε*log X := by
    simpa [bit] using mul_pos hε (log_pos hX')
  obtain ⟨p,hp',hkeep⟩ := weighted_choice hp hm (fun p (x : A) ↦ R.good p x)
    (fun _ _ ↦ False) hg hh
  refine ⟨p,hp',A.filter (R.good p),filter_subset _ _,retain_half ha _ ?_,
    fun _ hx ↦ (mem_filter.mp hx).2⟩
  simpa using hkeep

end BeyondBox.MovingSupports

end
