import SumsetThreshold.Geometry
import SumsetThreshold.Weights

namespace SumsetThreshold

/-- Interior pairs for primitive rays of diameter D and sumset size s. -/
def shapes (D s : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range D) ×ˢ (Finset.range D)).filter fun (x, y) =>
    0 < x ∧ x < y ∧ (x.gcd y).gcd D = 1 ∧ size ⟨x, y, D⟩ = s

def rayCount (q s : ℕ) : ℕ :=
  ∑ D ∈ Finset.range q, (shapes D s).card * weight D q

private theorem size_le (v : V) : size v ≤ 20 := by
  calc
    size v ≤ (forms.map (dot · v)).length := List.toFinset_card_le _
    _ = 20 := by rw [List.length_map]; decide

theorem mem_shapes {x y D s : ℕ} : (x, y) ∈ shapes D s ↔
    0 < x ∧ x < y ∧ y < D ∧ (x.gcd y).gcd D = 1 ∧ size ⟨x, y, D⟩ = s := by
  simp only [shapes, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

private theorem shapes_empty_large {D s : ℕ} (hs : ¬Target s) (hd : 9 < D) :
    shapes D s = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x, y⟩ h
  obtain ⟨hx, hy, hd', hp, he⟩ := mem_shapes.mp h
  exact (Nat.not_le_of_gt hd) (diameter_bound x y D hx hy hd' hp (he ▸ hs))

private theorem shapes_empty_size {D s : ℕ} (hs : 20 < s) : shapes D s = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨x, y⟩ h
  obtain ⟨_, _, _, _, he⟩ := mem_shapes.mp h
  have hh := size_le ⟨x, y, D⟩
  omega

theorem rayCount_zero {q s : ℕ} (hs : 20 < s) : rayCount q s = 0 := by
  simp [rayCount, shapes_empty_size hs]

-- 2520 is divisible by every positive diameter up to nine. The common denominator
-- 5040 therefore clears the ray bounds, and 4780/5040 = 239/252.
private def coefficient (s : ℕ) :=
  ∑ D ∈ Finset.range 10, (shapes D s).card * (2520 / D)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem coeff_table : ∀ s ∈ List.range 21, ¬ Target s → coefficient s ≤ 4780 := by
  decide +kernel

private theorem divisors : ∀ d ∈ List.range 10, 0 < d → d ∣ 2520 := by decide

private theorem upper {q s : ℕ} (hq : 10 ≤ q) (hs : ¬Target s) :
    5040 * rayCount q s ≤ 4780 * q ^ 2 := by
  by_cases hb : 20 < s
  · simp [rayCount_zero hb]
  have cut : rayCount q s = ∑ D ∈ Finset.range 10, (shapes D s).card * weight D q := by
    symm
    apply Finset.sum_subset (Finset.range_mono hq)
    intro d _ h
    have hd : 9 < d := by simpa using h
    simp [shapes_empty_large hs hd]
  rw [cut, Finset.mul_sum]
  calc
    _ ≤ ∑ d ∈ Finset.range 10, (shapes d s).card * (2520 / d) * q ^ 2 := by
      apply Finset.sum_le_sum
      intro d hd
      by_cases h : d = 0
      · subst d; simp [shapes]
      have dv := divisors d (by simpa using hd) (by omega)
      have mul := Nat.div_mul_cancel dv
      have hh := Nat.mul_le_mul_left ((shapes d s).card * (2520 / d)) (weight_upper d q)
      calc
        _ = ((shapes d s).card * (2520 / d)) * (2 * d * weight d q) := by
          calc
            _ = (shapes d s).card * (2 * 2520) * weight d q := by ring
            _ = _ := by
              conv_lhs => rw [← mul]
              ring
        _ ≤ _ := hh
    _ = coefficient s * q ^ 2 := by rw [coefficient, Finset.sum_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (coeff_table s (by simp; omega) hs)

private theorem propagate {q s : ℕ} (hq : 17 ≤ q) :
    q ^ 2 * rayCount 17 s ≤ 289 * rayCount q s := by
  unfold rayCount
  rw [Finset.mul_sum, Finset.mul_sum]
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hq)
      (fun _ _ _ => Nat.zero_le _))
  apply Finset.sum_le_sum
  intro d _
  by_cases hd : d = 0
  · subst d; simp [shapes]
  have h := weight_mono (D:=d) (by omega) (by decide : 0 < 17) hq
  calc
    _ = (shapes d s).card * (q ^ 2 * weight d 17) := by ring
    _ ≤ (shapes d s).card * (17 ^ 2 * weight d q) := Nat.mul_le_mul_left _ h
    _ = _ := by ring

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem seed17 : 278 ≤ rayCount 17 20 ∧ 278 ≤ rayCount 17 19 ∧ 278 ≤ rayCount 17 16 :=
  by decide +kernel

private theorem seed16 : 166 ≤ rayCount 16 20 ∧ 166 ≤ rayCount 16 19 ∧ 166 ≤ rayCount 16 16 :=
  by decide +kernel

private theorem other16 : ∀ s ∈ List.range 21, ¬Target s → rayCount 16 s ≤ 124 :=
  by decide +kernel

theorem ray_failure : rayCount 15 20 = 92 ∧ rayCount 15 18 = 106 := by decide +kernel

theorem ray_dominance {q w s : ℕ} (hq : 16 ≤ q) (hw : Target w) (hs : ¬Target s) :
    rayCount q s < rayCount q w := by
  by_cases h : q = 16
  · subst q
    have lo : 166 ≤ rayCount 16 w := by rcases hw with rfl|rfl|rfl <;> have := seed16 <;> omega
    by_cases hb : 20 < s
    · rw [rayCount_zero hb]; omega
    have hi := other16 s (by simp; omega) hs
    omega
  have lo : 278 ≤ rayCount 17 w := by rcases hw with rfl|rfl|rfl <;> have := seed17 <;> omega
  have hl := le_trans (Nat.mul_le_mul_left (q ^ 2) lo) (propagate (by omega))
  have hu := upper (q:=q) (by omega) hs
  have hpos : 0 < q ^ 2 := by positivity
  omega

end SumsetThreshold
