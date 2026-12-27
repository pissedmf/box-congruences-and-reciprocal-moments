module

public import BeyondBox.ProjectedBoxes.Boxes

/-!
# Short blocks for the large-divisor range
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.ProjectedBoxes

/-- A divisor d contributes to each endpoint n from d through d+floor(d/(2r)). -/
def cover (q r n : ℕ) := (Ioc r q).filter fun d => d ≤ n ∧ n ≤ d + d / (2*r)

private def Dband (r n : ℕ) : Band := ⟨n - (n / (2*r) + 1), n / (2*r) + 1⟩
private def Uband (q n : ℕ) : Band := ⟨0, 2*q / n⟩

variable {q r n : ℕ} {I J : Band} {A δ : ℝ} {a : ZMod q}

private theorem large_support (a : ZMod q) (hI : I.top ≤ q) (hJ : J.top ≤ q)
    (r n : ℕ) :
    Supported a I J (cover q r n) (Dband r n) (Uband q n) (Uband q n) := by
  intro d hd z hz
  obtain ⟨hdr,hdn,hn⟩ := mem_filter.mp hd
  have hd' := (mem_Ioc.mp hdr).1
  have hn' : 0 < n := (Nat.zero_le r).trans_lt (hd'.trans_le hdn)
  have he : n ≤ 2*d := by
    have := Nat.div_le_self d (2*r)
    omega
  have hu {x : ℕ} {K : Band} (hK : K.top ≤ q) (hx : x ∈ (K.quot d).pts) :
      x ∈ (Uband q n).pts := by
    have h := (Band.mem.mp ((Band.mem_quot ((Nat.zero_le r).trans_lt hd')).mp hx)).2
    refine Band.mem.mpr ⟨(Nat.zero_le _).trans_lt (Band.mem.mp hx).1,?_⟩
    rw [Uband, Band.top, zero_add, Nat.le_div_iff_mul_le hn']
    calc
      x*n ≤ x*(2*d) := Nat.mul_le_mul_left _ he
      _ = 2*(d*x) := by ring
      _ ≤ 2*q := Nat.mul_le_mul_left _ (h.trans hK)
  refine ⟨?_,hu hI (mem_row.mp hz).1.1,hu hJ (mem_row.mp hz).1.2⟩
  have := Nat.div_le_div_right (c := 2*r) hdn
  rw [Band.mem]
  simp only [Dband, Band.top]
  omega

private theorem widths (hr : 2 ≤ r) (hrn : r ≤ n) (hn : n ≤ 2*q) (hq : 1 < q) :
    (Dband r n).len ≤ q ∧ (Uband q n).len ≤ q := by
  have hu := Nat.div_mul_le_self (2*q) n
  have hu' := Nat.mul_le_mul_left (2*q / n) (hr.trans hrn)
  have hd := Nat.div_mul_le_self n (2*r)
  have hd' := Nat.mul_le_mul_left (n/(2*r)) (show 4 ≤ 2*r by omega)
  simp only [Dband, Uband]
  omega

private theorem block_volume (hr : 2 ≤ r) (hrn : r ≤ n) (hq : 0 < q) (hqr : q ≤ r^2) :
    (Dband r n).len^2 * (Uband q n).len * (Uband q n).len ≤ 16*q := by
  let D := (Dband r n).len
  let U := (Uband q n).len
  have hD : D*r ≤ 2*n := by
    have hd := Nat.div_mul_le_self n (2*r)
    have he : n/(2*r) * r ≤ n := (Nat.mul_le_mul_left _
      (show r ≤ 2*r by omega)).trans hd
    change (n/(2*r)+1)*r ≤ 2*n
    rw [add_mul, one_mul]
    omega
  have hU : U*n ≤ 2*q := Nat.div_mul_le_self _ _
  have h₁ : D*U*r ≤ 4*q := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < n by omega)
    calc
      _ = D*r * (U*n) := by ring
      _ ≤ 2*n * (2*q) := Nat.mul_le_mul hD hU
      _ = 4*q*n := by ring
  apply Nat.le_of_mul_le_mul_right _ hq
  calc
    _ ≤ D^2 * U * U * r^2 := Nat.mul_le_mul_left _ hqr
    _ = (D * U * r)^2 := by ring
    _ ≤ (4*q)^2 := Nat.pow_le_pow_left h₁ 2
    _ = 16*q*q := by ring

theorem large_block (hb : Boxes δ A) (hA : 0 ≤ A) (hδ : 0 ≤ δ)
    (hq : 1 < q) (ha : IsUnit a) (hI : I.top ≤ q) (hJ : J.top ≤ q)
    (hr : 2 ≤ r) (hqr : q ≤ r^2) (hn : n ∈ Icc r (2*q)) :
    ∑ d ∈ cover q r n, mass a I J d ≤ A * (q : ℝ)^(3*δ) * 16 := by
  obtain ⟨hrn,hn'⟩ := mem_Icc.mp hn
  obtain ⟨hd,hu⟩ := widths hr hrn hn' hq
  have h : 0 < q := by omega
  apply (block_count hb hA hδ hq ha (large_support a hI hJ r n) hd hu hu).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply max_le (by norm_num)
  apply (div_le_iff₀ (Nat.cast_pos.mpr h)).mpr
  exact_mod_cast block_volume hr hrn h hqr

end BeyondBox.ProjectedBoxes
