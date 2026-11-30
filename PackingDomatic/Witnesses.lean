import PackingDomatic.Path
import Mathlib.Tactic.IntervalCases
import Lean.Elab.Term

namespace PackingDomatic

open Lean

private meta def certificateText : String := include_str "witnesses.json"

/-- Elaborate a column of the JSON certificate into a literal list. The
elaborator supplies only data; the kernel checks both path conditions. -/
private meta def readColumn (k n : Nat) (key : String) : Except String (List Nat) := do
  let rows ← (← Json.parse certificateText).getArr?
  let some row := rows[k-1]? | throw "missing witness"
  let actualK : Nat ← row.getObjValAs? Nat "k"
  if k != actualK then throw "incorrect witness index"
  let xs ← row.getObjValAs? (List Nat) key
  if xs.length != n || !(xs.all fun a => 1 ≤ a && a ≤ k) then
    throw "incorrect column length or label outside 1,...,k"
  return xs

elab "pathColumn% " k:num n:num key:str : term => do
  match readColumn k.getNat n.getNat key.getString with
  | .ok xs => return toExpr xs
  | .error msg => throwError "{msg}"

private def labels {k n : Nat} [NeZero k] (xs : List Nat) (i : Fin n) : Fin k :=
  Fin.ofNat k ((xs[i.val]?.getD 0) - 1)

private def HasExample (k : Nat) := ∃ n, k ≤ n ∧ Admits n k

local macro "check_path " k:num n:num : tactic =>
  `(tactic| (
    refine ⟨$n, by decide, labels (pathColumn% $k $n "radius"),
      labels (pathColumn% $k $n "group"), ?_, ?_⟩
    · unfold Packed; decide +kernel
    · unfold Covers; decide +kernel))

set_option maxRecDepth 8192
set_option maxHeartbeats 0

private theorem row1 : HasExample 1 := by check_path 1 1
private theorem row2 : HasExample 2 := by check_path 2 2
private theorem row3 : HasExample 3 := by check_path 3 4
private theorem row4 : HasExample 4 := by check_path 4 7
private theorem row5 : HasExample 5 := by check_path 5 9
private theorem row6 : HasExample 6 := by check_path 6 11
private theorem row7 : HasExample 7 := by check_path 7 13
private theorem row8 : HasExample 8 := by check_path 8 14
private theorem row9 : HasExample 9 := by check_path 9 32
private theorem row10 : HasExample 10 := by check_path 10 34
private theorem row11 : HasExample 11 := by check_path 11 35

theorem smaller_admits (k : Nat) (hk : 0 < k) (hlt : k < 12) :
    ∃ n, k ≤ n ∧ Admits n k := by
  change HasExample k
  interval_cases k <;> first
    | exact row1 | exact row2 | exact row3 | exact row4 | exact row5
    | exact row6 | exact row7 | exact row8 | exact row9 | exact row10 | exact row11

end PackingDomatic
