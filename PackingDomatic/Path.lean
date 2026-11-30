import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Sum

/-! The vertices of the finite path are numbered from zero. A radius stored
as `r : Fin k` has actual value `r.val + 1`. -/
namespace PackingDomatic

def Packed {n k : Nat} (f : Fin n → Fin k) : Prop :=
  ∀ i j, i.val < j.val → f i = f j → i.val + ((f i).val + 1) < j.val

def Covers {n k : Nat} (f d : Fin n → Fin k) : Prop :=
  ∀ (x : Fin n) (g : Fin k), ∃ i : Fin n, d i = g ∧
    i.val ≤ x.val + ((f i).val + 1) ∧ x.val ≤ i.val + ((f i).val + 1)

def Admits (n k : Nat) : Prop :=
  ∃ f d : Fin n → Fin k, Packed f ∧ Covers f d

def Excludes (k : Nat) : Prop :=
  ∀ n, k ≤ n → ¬ Admits n k

end PackingDomatic
