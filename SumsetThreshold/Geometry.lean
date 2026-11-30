import Mathlib.Tactic
import Mathlib.Data.Int.GCD

namespace SumsetThreshold

structure V where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq, Repr

def dot (a b : V) := a.x * b.x + a.y * b.y + a.z * b.z
def sub (a b : V) : V := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩
def cross (a b : V) : V :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩
def zeroV : V := ⟨0, 0, 0⟩

/-- Coefficients of the sums of three entries of (0,x,y,d), with repetitions. -/
def forms : List V := (List.range 4).flatMap fun i =>
  (List.range (4 - i)).flatMap fun j =>
    (List.range (4 - i - j)).map fun k => ⟨i, j, k⟩

def size (t : V) := (forms.map (dot · t)).toFinset.card
def Target (s : ℕ) := s = 20 ∨ s = 19 ∨ s = 16
instance (s : ℕ) : Decidable (Target s) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

private def normals := ((forms.flatMap fun f => forms.map (sub f ·)).dedup)
private def Mixed (p : V) : Prop :=
  min (p.x + p.y + p.z) (min (p.y + p.z) p.z) < 0 ∧
  0 < max (p.x + p.y + p.z) (max (p.y + p.z) p.z)
private instance (p : V) : Decidable (Mixed p) := inferInstanceAs (Decidable (_ ∧ _))

-- All projected determinants are checked exactly on differences of the twenty forms.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem determinant_table : ∀ p ∈ normals, ∀ n ∈ normals,
    (cross p n).z.natAbs ≤ 9 := by decide +kernel

-- On a single plane, the cross product gives a key for each restricted linear form.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem plane_table : ∀ p ∈ normals, Mixed p →
    Target ((forms.map (cross p)).toFinset.card) := by decide +kernel

private theorem sub_mem {a b : V} (ha : a ∈ forms) (hb : b ∈ forms) :
    sub a b ∈ normals := by
  simp only [normals, List.mem_dedup, List.mem_flatMap, List.mem_map]
  exact ⟨a, ha, b, hb, rfl⟩

/-- Two finite images have the same cardinality if they identify exactly the same pairs. -/
theorem image_kernel {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (l : List α) (f : α → β) (g : α → γ)
    (h : ∀ a ∈ l, ∀ b ∈ l, f a = f b ↔ g a = g b) :
    (l.map f).toFinset.card = (l.map g).toFinset.card := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ht := ih (fun i hi j hj => h i (by simp [hi]) j (by simp [hj]))
    have hm : f a ∈ (l.map f).toFinset ↔ g a ∈ (l.map g).toFinset := by
      simp only [List.mem_toFinset, List.mem_map]
      exact exists_congr fun b => and_congr_right fun hb => h b (by simp [hb]) a (by simp)
    simp only [List.map_cons, List.toFinset_cons, Finset.card_insert_eq_ite, ht, hm]

private theorem cross_zero (p n t : V) (hp : dot p t = 0) (hn : dot n t = 0)
    (hz : 0 < t.z)
    (bez : ∃ a b c : ℤ, a * t.x + b * t.y + c * t.z = 1)
    (bound : (cross p n).z.natAbs < t.z.natAbs) : cross p n = zeroV := by
  have ex : (cross p n).x * t.z = (cross p n).z * t.x := by
    unfold cross dot at *
    dsimp at *
    linear_combination p.y * hn - n.y * hp
  have ey : (cross p n).y * t.z = (cross p n).z * t.y := by
    unfold cross dot at *
    dsimp at *
    linear_combination n.x * hp - p.x * hn
  obtain ⟨a, b, c, hab⟩ := bez
  have dv : t.z ∣ (cross p n).z := by
    refine ⟨a * (cross p n).x + b * (cross p n).y + c * (cross p n).z, ?_⟩
    linear_combination - (cross p n).z * hab - a * ex - b * ey
  have ez := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs dv bound
  rw [ez, zero_mul] at ex ey
  have hx := (mul_eq_zero.mp ex).resolve_right (ne_of_gt hz)
  have hy := (mul_eq_zero.mp ey).resolve_right (ne_of_gt hz)
  exact (by cases h : cross p n; simp_all [zeroV] : cross p n = zeroV)

private theorem dot_zero_of_parallel (p n t : V) (hp : dot p t = 0)
    (hp0 : p ≠ zeroV) (h : cross p n = zeroV) : dot n t = 0 := by
  have h1 := congrArg V.x h
  have h2 := congrArg V.y h
  have h3 := congrArg V.z h
  simp only [zeroV, cross] at h1 h2 h3
  unfold dot at *
  by_contra hn
  have px : p.x = 0 := by
    apply (mul_eq_zero.mp (_ : p.x * (n.x * t.x + n.y * t.y + n.z * t.z) = 0)).resolve_right hn
    linear_combination n.x * hp + t.y * h3 - t.z * h2
  have py : p.y = 0 := by
    apply (mul_eq_zero.mp (_ : p.y * (n.x * t.x + n.y * t.y + n.z * t.z) = 0)).resolve_right hn
    linear_combination n.y * hp + t.z * h1 - t.x * h3
  have pz : p.z = 0 := by
    apply (mul_eq_zero.mp (_ : p.z * (n.x * t.x + n.y * t.y + n.z * t.z) = 0)).resolve_right hn
    linear_combination n.z * hp + t.x * h2 - t.y * h1
  cases p
  simp_all [zeroV]

private theorem mixed_of_hit (p t : V) (hp : dot p t = 0) (hp0 : p ≠ zeroV)
    (hx : 0 < t.x) (hy : t.x < t.y) (hz : t.y < t.z) : Mixed p := by
  let a := p.x + p.y + p.z
  let b := p.y + p.z
  let c := p.z
  have eqn : a * t.x + b * (t.y - t.x) + c * (t.z - t.y) = 0 := by
    dsimp [a, b, c]; unfold dot at hp; linear_combination hp
  have nonzero : ¬ (a = 0 ∧ b = 0 ∧ c = 0) := by
    rintro ⟨ha, hb, hc⟩
    dsimp [a, b, c] at *
    exact hp0 (by cases p; simp_all [zeroV])
  have step (u v w : ℤ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
      (eqn : u * t.x + v * (t.y - t.x) + w * (t.z - t.y) = 0) : u = 0 ∧ v = 0 ∧ w = 0 := by
    have h1 := mul_nonneg hu hx.le
    have h2 := mul_nonneg hv (sub_nonneg.mpr hy.le)
    have h3 := mul_nonneg hw (sub_nonneg.mpr hz.le)
    have p1 : u * t.x = 0 := by omega
    have p2 : v * (t.y - t.x) = 0 := by omega
    have p3 : w * (t.z - t.y) = 0 := by omega
    exact ⟨(mul_eq_zero.mp p1).resolve_right (by omega),
      (mul_eq_zero.mp p2).resolve_right (by omega), (mul_eq_zero.mp p3).resolve_right (by omega)⟩
  change min a (min b c) < 0 ∧ 0 < max a (max b c)
  constructor
  · by_contra! h
    exact nonzero (step a b c (by omega) (by omega) (by omega) eqn)
  · by_contra! h
    have hh := step (-a) (-b) (-c) (by omega) (by omega) (by omega) (by linear_combination - eqn)
    exact nonzero (by obtain ⟨_, _, _⟩ := hh; omega)

private theorem cross_sub (p f g : V) :
    cross p (sub f g) = zeroV ↔ cross p f = cross p g := by
  cases p; cases f; cases g
  simp [cross, sub, zeroV, mul_sub]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-- Outside the three target sizes the primitive diameter is at most nine. -/
theorem diameter_bound (x y d : ℕ) (hx : 0 < x) (hy : x < y) (hd : y < d)
    (prim : (x.gcd y).gcd d = 1) (bad : ¬ Target (size ⟨x, y, d⟩)) : d ≤ 9 := by
  by_contra! large
  let t : V := ⟨x, y, d⟩
  have bez : ∃ a b c : ℤ, a * t.x + b * t.y + c * t.z = 1 := by
    have h := Nat.gcd_eq_gcd_ab (x.gcd y) d
    rw [prim, Nat.cast_one, Nat.gcd_eq_gcd_ab x y] at h
    refine ⟨x.gcdA y * (x.gcd y).gcdA d, x.gcdB y * (x.gcd y).gcdA d, (x.gcd y).gcdB d, ?_⟩
    dsimp [t]; linear_combination - h
  by_cases hit : ∃ f ∈ forms, ∃ g ∈ forms, f ≠ g ∧ dot f t = dot g t
  · obtain ⟨f, hf, g, hg, hfg, heq⟩ := hit
    let p := sub f g
    have pm := sub_mem hf hg
    have hp : dot p t = 0 := by dsimp [p, dot, sub] at *; linear_combination heq
    have hp0 : p ≠ zeroV := by
      cases f; cases g; simp_all [p, sub, zeroV, sub_eq_zero]
    have mk (a b : V) : dot (sub a b) t = dot a t - dot b t := by simp [dot, sub]; ring
    have hk := image_kernel forms (dot · t) (cross p) (by
      intro a ha b hb
      constructor
      · intro hh
        change dot a t = dot b t at hh
        apply (cross_sub p a b).mp
        apply cross_zero p (sub a b) t hp (by rw [mk, hh, sub_self]) (by dsimp [t]; omega) bez
        exact lt_of_le_of_lt (determinant_table _ pm _ (sub_mem ha hb)) (by simpa [t] using large)
      · intro hh
        have hh' := dot_zero_of_parallel p (sub a b) t hp hp0 ((cross_sub p a b).mpr hh)
        rwa [mk, sub_eq_zero] at hh')
    apply bad
    change Target ((forms.map (dot · t)).toFinset.card)
    rw [hk]
    exact plane_table p pm (mixed_of_hit p t hp hp0 (by dsimp [t]; omega)
      (by dsimp [t]; omega) (by dsimp [t]; omega))
  · push_neg at hit
    have hk := image_kernel forms (dot · t) id (by
      intro a ha b hb
      constructor
      · intro he
        by_contra ne
        exact hit a ha b hb ne he
      · rintro rfl; rfl)
    apply bad
    left
    change (forms.map (dot · t)).toFinset.card = 20
    rw [hk]
    decide +kernel

end SumsetThreshold
