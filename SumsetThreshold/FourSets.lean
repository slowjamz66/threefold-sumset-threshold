import SumsetThreshold.Geometry
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finset.Powerset

namespace SumsetThreshold

/-- All three summands are chosen independently from A. -/
def tripleSum (A : Finset ℕ) : Finset ℕ :=
  A.biUnion fun a => A.biUnion fun b => A.image fun c => a + b + c

def fourSets (q s : ℕ) :=
  ((Finset.Icc 1 q).powersetCard 4).filter fun A => (tripleSum A).card = s

/-- Frequency in the theorem: the cardinality of a filter of the actual four-element subsets. -/
def frequency (q s : ℕ) := (fourSets q s).card

def four (a b c d : ℕ) : Finset ℕ := {a, b, c, d}

def placed (a k x y d : ℕ) := four a (a + k * x) (a + k * y) (a + k * d)

private def letters : List V := [⟨0, 0, 0⟩, ⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩]
private def add3 (a b c : V) : V := ⟨a.x + b.x + c.x, a.y + b.y + c.y, a.z + b.z + c.z⟩
private def words := letters.flatMap fun a => letters.flatMap fun b =>
  letters.map fun c => add3 a b c
private theorem word_forms : words.toFinset = forms.toFinset := by decide

private theorem mem_affine (a k x y d z : ℕ) : z ∈ placed a k x y d ↔
    ∃ v ∈ letters, (z : ℤ) = a + (k : ℤ) * dot v ⟨x, y, d⟩ := by
  simp [placed, four, letters, dot]
  omega

private theorem map_finset_congr {l r : List V} (h : l.toFinset = r.toFinset) (f : V → ℤ) :
    (l.map f).toFinset = (r.map f).toFinset := by
  ext z
  simp only [List.mem_toFinset, List.mem_map]
  exact exists_congr fun v => and_congr_left fun _ => by
    simpa using (Finset.ext_iff.mp h v)

theorem placed_size (a k x y d : ℕ) (hk : 0 < k) :
    (tripleSum (placed a k x y d)).card = size ⟨x, y, d⟩ := by
  let t : V := ⟨x, y, d⟩
  let f (p : V) := 3 * (a : ℤ) + (k : ℤ) * dot p t
  have add_dot (i j l : V) : dot (add3 i j l) t = dot i t + dot j t + dot l t := by
    simp [dot, add3]; ring
  have hn (v : V) (hv : v ∈ letters) : 0 ≤ (a : ℤ) + (k : ℤ) * dot v t := by
    simp [letters] at hv
    rcases hv with rfl|rfl|rfl|rfl <;> simp [t, dot] <;> positivity
  have eqsets : (tripleSum (placed a k x y d)).image (fun n : ℕ => (n : ℤ)) =
      (words.map f).toFinset := by
    ext z
    simp only [tripleSum, Finset.mem_image, Finset.mem_biUnion, List.mem_toFinset,
      List.mem_map, words, List.mem_flatMap]
    constructor
    · rintro ⟨_, ⟨u, hu, v, hv, w, hw, rfl⟩, rfl⟩
      obtain ⟨i, hi, ei⟩ := (mem_affine ..).mp hu
      obtain ⟨j, hj, ej⟩ := (mem_affine ..).mp hv
      obtain ⟨l, hl, el⟩ := (mem_affine ..).mp hw
      refine ⟨_, ⟨i, hi, j, hj, l, hl, rfl⟩, ?_⟩
      dsimp [f]; rw [add_dot]
      change (u : ℤ) = _ at ei
      linear_combination - ei - ej - el
    · rintro ⟨_, ⟨i, hi, j, hj, l, hl, rfl⟩, rfl⟩
      have liftLetter (v : V) (hv : v ∈ letters) :
          ∃ n ∈ placed a k x y d, (n : ℤ) = a + (k : ℤ) * dot v t := by
        refine ⟨((a : ℤ) + (k : ℤ) * dot v t).toNat, (mem_affine ..).mpr ⟨v, hv, ?_⟩, ?_⟩ <;>
          exact Int.toNat_of_nonneg (hn v hv)
      obtain ⟨u, hu, eu⟩ := liftLetter i hi
      obtain ⟨v, hv, ev⟩ := liftLetter j hj
      obtain ⟨w, hw, ew⟩ := liftLetter l hl
      refine ⟨_, ⟨u, hu, v, hv, w, hw, rfl⟩, ?_⟩
      dsimp [f]; rw [add_dot]
      linear_combination eu + ev + ew
  calc
    _ = ((tripleSum (placed a k x y d)).image (fun n : ℕ => (n : ℤ))).card :=
      (Finset.card_image_of_injective _ Int.ofNat_injective).symm
    _ = (words.map f).toFinset.card := congrArg Finset.card eqsets
    _ = (forms.map f).toFinset.card := congrArg Finset.card (map_finset_congr word_forms f)
    _ = _ := image_kernel forms f (dot · t) (by
      intro i _ j _; dsimp [f]
      simp [Nat.ne_of_gt hk])

/-- The increasing quadruple representing a four-element set is unique. -/
theorem four_inj {a b c d e f g h : ℕ}
    (h1 : a < b) (h2 : b < c) (h3 : c < d) (h4 : e < f) (h5 : f < g) (h6 : g < h)
    (he : four a b c d = four e f g h) : a = e ∧ b = f ∧ c = g ∧ d = h := by
  have same (z : ℕ) : (z = a ∨ z = b ∨ z = c ∨ z = d) ↔ (z = e ∨ z = f ∨ z = g ∨ z = h) := by
    simpa [four] using (Finset.ext_iff.mp he z)
  have := same a; have := same b; have := same c; have := same d
  have := same e; have := same f; have := same g; have := same h
  omega

theorem ordered_four {A : Finset ℕ} (h : A.card = 4) :
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ A = four a b c d := by
  let l := A.sort
  have len : l.length = 4 := (A.length_sort _).trans h
  obtain ⟨a, b, c, d, hl⟩ := List.length_eq_four.mp len
  have hp : l.Pairwise (· < ·) := A.sortedLT_sort.pairwise
  rw [hl] at hp
  have ht : l.toFinset = A := A.sort_toFinset _
  rw [hl] at ht
  simp at hp
  exact ⟨a, b, c, d, by tauto, by tauto, by tauto, by simpa [four] using ht.symm⟩

end SumsetThreshold
