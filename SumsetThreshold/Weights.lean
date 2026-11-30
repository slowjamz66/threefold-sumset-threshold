import Mathlib.Tactic

namespace SumsetThreshold

/-- Sum over the possible positions of the minimum; at unused span i there are i/D scales. -/
def weight (D q : ℕ) := ∑ i ∈ Finset.range q, i / D

private theorem weight_step (D q : ℕ) : weight D (q + 1) = weight D q + q / D :=
  Finset.sum_range_succ _ _

/-- Twice the triangular sum, in subtraction-free arithmetic. -/
theorem weight_formula (D : ℕ) (q : ℕ) :
    2 * weight D q + D * (q / D) * (q / D + 1) = 2 * (q / D) * q := by
  induction q with
  | zero => simp [weight]
  | succ q ih =>
    rw [weight_step]
    by_cases h : D ∣ q + 1
    · have hs := Nat.succ_div_of_dvd h
      have he := Nat.div_mul_cancel h
      rw [hs] at he ⊢
      zify at ih he ⊢
      nlinarith only [ih, he, congrArg (fun z : ℤ => z * (q / D : ℕ)) he]
    · rw [Nat.succ_div_of_not_dvd h]
      nlinarith only [ih]

/-- The area upper bound for a single primitive ray. -/
theorem weight_upper (D : ℕ) (q : ℕ) : 2 * D * weight D q ≤ q ^ 2 := by
  have h := weight_formula D q
  generalize q / D = m at h
  zify at h ⊢
  nlinarith [congrArg (fun z : ℤ => (D : ℤ) * z) h,
    sq_nonneg ((q : ℤ) - (D : ℤ) * m),
    mul_nonneg (sq_nonneg (D : ℤ)) (Int.natCast_nonneg m)]

private theorem weight_mono_step {D : ℕ} (hd : 0 < D) (q : ℕ) :
    (q + 1) ^ 2 * weight D q ≤ q ^ 2 * weight D (q + 1) := by
  rw [weight_step]
  have h := weight_formula D q
  have hh := Nat.lt_mul_div_succ q hd
  have hle : q + 1 ≤ D * (q / D + 1) := hh
  generalize q / D = m at h hle ⊢
  zify at h hle ⊢
  nlinarith only [congrArg (fun z : ℤ => (2 * (q : ℤ) + 1) * z) h,
    mul_nonneg (Int.natCast_nonneg m) (show (0 : ℤ) ≤ q + 1 by positivity),
    mul_nonneg (show (0 : ℤ) ≤ (m : ℤ) * (2 * (q : ℤ) + 1) by positivity) (sub_nonneg.mpr hle)]

/-- Cross-multiplied monotonicity of W_D(q)/q². -/
theorem weight_mono {D m q : ℕ} (hd : 0 < D) (hm : 0 < m) (hq : m ≤ q) :
    q ^ 2 * weight D m ≤ m ^ 2 * weight D q := by
  induction q, hq using Nat.le_induction with
  | base => rfl
  | succ q hq ih =>
    have h1 := Nat.mul_le_mul_left ((q + 1) ^ 2) ih
    have h2 := Nat.mul_le_mul_left (m ^ 2) (weight_mono_step hd q)
    have hpos : 0 < q := lt_of_lt_of_le hm hq
    apply Nat.le_of_mul_le_mul_left (c := q ^ 2) _ (by positivity)
    calc
      q ^ 2 * ((q + 1) ^ 2 * weight D m) = (q + 1) ^ 2 * (q ^ 2 * weight D m) := by ring
      _ ≤ (q + 1) ^ 2 * (m ^ 2 * weight D q) := h1
      _ = m ^ 2 * ((q + 1) ^ 2 * weight D q) := by ring
      _ ≤ m ^ 2 * (q ^ 2 * weight D (q + 1)) := h2
      _ = q ^ 2 * (m ^ 2 * weight D (q + 1)) := by ring

end SumsetThreshold
