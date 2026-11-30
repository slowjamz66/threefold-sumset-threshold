import SumsetThreshold.RayCounts
import SumsetThreshold.FourSets
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace SumsetThreshold

/-- Coordinates: primitive diameter, two interior points, remaining capacity, scale minus one. -/
private abbrev Code := Σ _ : ℕ, Σ _ : ℕ × ℕ, Σ _ : ℕ, ℕ

private def codes (q s : ℕ) : Finset Code :=
  (Finset.range q).sigma fun D => (shapes D s).sigma fun _ =>
    (Finset.range q).sigma fun i => Finset.range (i / D)

private def decode (q : ℕ) : Code → Finset ℕ
  | ⟨D, (x, y), i, j⟩ => placed (q - i) (j + 1) x y D

private theorem codes_card (q s : ℕ) : (codes q s).card = rayCount q s := by
  simp [codes, rayCount, weight, Finset.card_sigma]

private theorem mem_codes {q s D x y i j : ℕ} :
    (⟨D, (x, y), i, j⟩ : Code) ∈ codes q s ↔
    D < q ∧ (x, y) ∈ shapes D s ∧ i < q ∧ j < i / D := by
  simp only [codes, Finset.mem_sigma, Finset.mem_range]

private theorem scaled_order {x y D : ℕ} (a k : ℕ) (hk : 0 < k)
    (hx : 0 < x) (hy : x < y) (hd : y < D) :
    a < a + k * x ∧ a + k * x < a + k * y ∧ a + k * y < a + k * D := by
  exact ⟨Nat.lt_add_of_pos_right (Nat.mul_pos hk hx),
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hy hk) _,
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hd hk) _⟩

private theorem decode_mem {q s : ℕ} (c : Code) (hc : c ∈ codes q s) :
    decode q c ∈ fourSets q s := by
  obtain ⟨D, ⟨x, y⟩, i, j⟩ := c
  obtain ⟨_, hp, hi, hj⟩ := mem_codes.mp hc
  obtain ⟨hx, hy, hd, _, hs⟩ := mem_shapes.mp hp
  have cap : (j + 1) * D ≤ i := (Nat.le_div_iff_mul_le (by omega : 0 < D)).mp hj
  obtain ⟨h1, h2, h3⟩ := scaled_order (q - i) (j + 1) (by omega) hx hy hd
  change placed (q - i) (j + 1) x y D ∈ fourSets q s
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, (placed_size _ _ _ _ _ (by omega)).trans hs⟩
  · intro z hz
    simp only [placed, four, Finset.mem_insert, Finset.mem_singleton] at hz
    apply Finset.mem_Icc.mpr
    omega
  · apply Finset.card_eq_four.mpr
    exact ⟨_, _, _, _, by omega, by omega, by omega, by omega, by omega, by omega, rfl⟩

set_option maxHeartbeats 1000000 in
private theorem decode_inj {q s : ℕ} {c c' : Code} (hc : c ∈ codes q s)
    (hc' : c' ∈ codes q s) (he : decode q c = decode q c') : c = c' := by
  obtain ⟨D, ⟨x, y⟩, i, j⟩ := c
  obtain ⟨E, ⟨u, v⟩, r, k⟩ := c'
  obtain ⟨_, hp, hi, _⟩ := mem_codes.mp hc
  obtain ⟨_, hp', hr, _⟩ := mem_codes.mp hc'
  obtain ⟨hx, hy, hd, prim, _⟩ := mem_shapes.mp hp
  obtain ⟨hu, hv, hE, prim', _⟩ := mem_shapes.mp hp'
  obtain ⟨h1, h2, h3⟩ := scaled_order (q - i) (j + 1) (by omega) hx hy hd
  obtain ⟨h4, h5, h6⟩ := scaled_order (q - r) (k + 1) (by omega) hu hv hE
  obtain ⟨ea, eb, ec, ed⟩ := four_inj h1 h2 h3 h4 h5 h6 he
  have eri : i = r := by omega
  subst r
  have eb := Nat.add_left_cancel eb
  have ec := Nat.add_left_cancel ec
  have ed := Nat.add_left_cancel ed
  have recover := congrArg₂ Nat.gcd (congrArg₂ Nat.gcd eb ec) ed
  simp only [Nat.gcd_mul_left, prim, prim', Nat.mul_one] at recover
  have ej : j = k := by omega
  subst k
  have e1 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < j + 1) eb
  have e2 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < j + 1) ec
  have e3 := Nat.eq_of_mul_eq_mul_left (by omega : 0 < j + 1) ed
  subst u; subst v; subst E
  rfl

private theorem decode_surj {q s : ℕ} (A : Finset ℕ) (hm : A ∈ fourSets q s) :
    ∃ c ∈ codes q s, decode q c = A := by
  obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hm
  obtain ⟨subA, cardA⟩ := Finset.mem_powersetCard.mp hm
  obtain ⟨a, b, c, d, hab, hbc, hcd, hA⟩ := ordered_four cardA
  have ha : 1 ≤ a := (Finset.mem_Icc.mp (subA (by simp [hA, four] : a ∈ A))).1
  have hdq : d ≤ q := (Finset.mem_Icc.mp (subA (by simp [hA, four] : d ∈ A))).2
  let u := b - a
  let v := c - a
  let w := d - a
  let g := (u.gcd v).gcd w
  have gu : g ∣ u := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have gv : g ∣ v := dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have gw : g ∣ w := Nat.gcd_dvd_right _ _
  have hg : 0 < g := by
    by_contra! h
    have hg0 : g = 0 := by omega
    rw [hg0, Nat.zero_dvd] at gu
    dsimp [u] at gu; omega
  let x := u / g
  let y := v / g
  let D := w / g
  have ex : g * x = u := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel gu
  have ey : g * y = v := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel gv
  have ed : g * D = w := by rw [Nat.mul_comm]; exact Nat.div_mul_cancel gw
  have hu : 0 < u := by dsimp [u]; omega
  have huv : u < v := by dsimp [u, v]; omega
  have hvw : v < w := by dsimp [v, w]; omega
  have hx : 0 < x := by
    by_contra! h
    have hx0 := Nat.eq_zero_of_le_zero h
    rw [hx0, Nat.mul_zero] at ex
    omega
  have hy : x < y := Nat.lt_of_mul_lt_mul_left (a := g) (by rw [ex, ey]; exact huv)
  have hd : y < D := Nat.lt_of_mul_lt_mul_left (a := g) (by rw [ey, ed]; exact hvw)
  have prim : (x.gcd y).gcd D = 1 := by
    have eqn : ((g * x).gcd (g * y)).gcd (g * D) = g := by rw [ex, ey, ed]
    rw [Nat.gcd_mul_left, Nat.gcd_mul_left] at eqn
    apply Nat.eq_of_mul_eq_mul_left hg
    simpa only [Nat.mul_one] using eqn
  have ec : placed a g x y D = A := by
    rw [hA]; unfold placed; rw [ex, ey, ed]
    simp [u, v, w, hab.le, (lt_trans hab hbc).le, (lt_trans (lt_trans hab hbc) hcd).le]
  have sizeA := placed_size a g x y D hg
  rw [ec, hs] at sizeA
  have hD : D ≤ w := by nlinarith only [ed, hg, Nat.mul_le_mul_right D hg]
  have wq : w < q := by dsimp [w]; omega
  have mulcap : g * D ≤ q - a := by rw [ed]; dsimp [w]; omega
  have cap := (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr mulcap
  refine ⟨⟨D, (x, y), q - a, g - 1⟩, mem_codes.mpr ⟨by omega,
    mem_shapes.mpr ⟨hx, hy, hd, prim, sizeA.symm⟩, by omega, by omega⟩, ?_⟩
  change placed (q - (q - a)) (g - 1 + 1) x y D = A
  rwa [show q - (q - a) = a by omega, show g - 1 + 1 = g by omega]

/-- The count from primitive rays is exactly the ordinary count of subsets. -/
theorem frequency_eq_rayCount (q s : ℕ) : frequency q s = rayCount q s := by
  rw [← codes_card]
  symm
  exact Finset.card_bij (fun c _ => decode q c) (fun c hc => decode_mem c hc)
    (fun _ h _ h' he => decode_inj h h' he) (fun A hm => by
      obtain ⟨c, hc, he⟩ := decode_surj A hm
      exact ⟨c, hc, he⟩)

end SumsetThreshold
