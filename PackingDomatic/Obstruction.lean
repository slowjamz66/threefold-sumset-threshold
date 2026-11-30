import PackingDomatic.Path

namespace PackingDomatic

/-! At a test vertex x, encode a covering centre left of x by its position,
and one at or right of x by its radius. The latter encoding is injective:
two centres of the same radius r in [x, x+r] violate packing. -/

private def radiusAt {n : Nat} (f : Fin n → Fin 12) (i : Nat) : Nat :=
  if h : i < n then (f ⟨i,h⟩).val + 1 else 0

private def pathPrefix {n : Nat} (f : Fin n → Fin 12) (m : Nat) : List Nat :=
  (List.range m).map (radiusAt f)

private theorem prefix_length {n : Nat} (f : Fin n → Fin 12) (m : Nat) :
    (pathPrefix f m).length = m := by simp [pathPrefix]

private theorem radius_lookup {n m : Nat} (f : Fin n → Fin 12) (i : Fin n) (hi : i.val < m) :
    (pathPrefix f m)[i.val]?.getD 0 = (f i).val + 1 := by
  simp [pathPrefix, hi, radiusAt, i.isLt]

private def leftSlots (p : List Nat) (x : Nat) : Finset Nat :=
  (Finset.range x).filter fun i => x ≤ i + p[i]?.getD 0

private def rightSlots (p : List Nat) (x : Nat) : Finset Nat :=
  (Finset.range 12).filter fun j =>
    p.length ≤ x + (j+1) ∨
      ((p.drop x).take (j+2)).contains (j+1) = true

private theorem enough_slots {n m : Nat} (f d : Fin n → Fin 12)
    (pack : Packed f) (cov : Covers f d) (x : Fin n) (hxm : x.val < m) :
    12 ≤ (leftSlots (pathPrefix f m) x.val).card + (rightSlots (pathPrefix f m) x.val).card := by
  classical
  choose c hg hix hxi using cov x
  let token (g : Fin 12) : Nat ⊕ Nat :=
    if (c g).val < x.val then .inl (c g).val else .inr (f (c g)).val
  let slots := (leftSlots (pathPrefix f m) x.val).disjSum (rightSlots (pathPrefix f m) x.val)
  have mem (g : Fin 12) : token g ∈ slots := by
    dsimp [token, slots]
    split_ifs with h
    · simp only [Finset.inl_mem_disjSum, leftSlots, Finset.mem_filter, Finset.mem_range]
      exact ⟨h, by rw [radius_lookup f _ (by omega)]; exact hxi g⟩
    · simp only [Finset.inr_mem_disjSum, rightSlots, Finset.mem_filter, Finset.mem_range]
      refine ⟨(f (c g)).isLt, ?_⟩
      rw [prefix_length]
      by_cases hm : m ≤ x.val + ((f (c g)).val + 1)
      · exact Or.inl hm
      · have hc : (c g).val < m := by have := hix g; omega
        apply Or.inr
        apply List.contains_iff_mem.mpr
        apply List.mem_iff_getElem?.mpr
        refine ⟨(c g).val - x.val, ?_⟩
        have hd : (c g).val - x.val < (f (c g)).val + 2 := by have := hix g; omega
        rw [List.getElem?_take_of_lt hd, List.getElem?_drop,
          show x.val + ((c g).val - x.val) = (c g).val by omega]
        simp [pathPrefix, hc, radiusAt, (c g).isLt]
  have inj : Function.Injective token := by
    intro a b e
    have same : c a = c b := by
      dsimp [token] at e
      split_ifs at e with ha hb hb
      · exact Fin.ext (Sum.inl.inj e)
      · have hr : f (c a) = f (c b) := Fin.ext (Sum.inr.inj e)
        have hi := hix a
        have hj := hix b
        rcases lt_trichotomy (c a).val (c b).val with h | h | h
        · have := pack _ _ h hr
          rw [← hr] at hj
          omega
        · exact Fin.ext h
        · have := pack _ _ h hr.symm
          rw [hr] at hi
          omega
    simpa only [hg] using congrArg d same
  have count := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 12)))
    (t := slots) token (fun g _ => mem g) inj.injOn
  simpa [slots, Finset.card_disjSum] using count

/-! Retain exactly the extensions passing two necessary tests: packing
against the new position, and the slot bounds at the first 12 vertices.
Position 12 (the thirteenth position) may be absent when n = 12. -/

private def allowed (m : Nat) : List Nat :=
  if m < 12 then (List.range 12).map (· + 1) else List.range 13

private def separated (p : List Nat) (r : Nat) : Bool :=
  (List.range p.length).all fun i =>
    decide (p[i]?.getD 0 ≠ r ∨ i + r < p.length)

private def viable (q : List Nat) : Bool :=
  (List.range (min q.length 12)).all fun x =>
    decide (12 ≤ (leftSlots q x).card + (rightSlots q x).card)

private def children (p : List Nat) : List (List Nat) :=
  ((allowed p.length).filter fun r => separated p r && viable (p ++ [r])).map
    fun r => p ++ [r]

private def frontier : Nat → List (List Nat)
  | 0 => [[]]
  | m+1 => (frontier m).flatMap children

private theorem actual_mem {n : Nat} (hn : 12 ≤ n) (f d : Fin n → Fin 12)
    (pack : Packed f) (cov : Covers f d) (m : Nat) (hm : m ≤ 13) :
    pathPrefix f m ∈ frontier m := by
  induction m with
  | zero => simp [pathPrefix, frontier]
  | succ m ih =>
    have hlen := prefix_length f m
    have happ : pathPrefix f (m+1) = pathPrefix f m ++ [radiusAt f m] := by
      simp [pathPrefix, List.range_succ]
    rw [frontier, happ]
    apply List.mem_flatMap_of_mem (ih (by omega))
    apply List.mem_map.mpr
    refine ⟨radiusAt f m, List.mem_filter.mpr ⟨?_, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩, rfl⟩
    · rw [hlen, allowed]
      split_ifs with h
      · have hmn : m < n := by omega
        exact List.mem_map.mpr ⟨(f ⟨m,hmn⟩).val, List.mem_range.mpr (f _).isLt,
          by simp [radiusAt, hmn]⟩
      · apply List.mem_range.mpr
        unfold radiusAt
        split
        · rename_i hmn
          have := (f ⟨m,hmn⟩).isLt; omega
        · decide
    · apply List.all_eq_true.mpr
      intro i hi
      have hi' : i < m := by simpa [hlen] using hi
      have hin : i < n := by omega
      apply decide_eq_true
      rw [hlen, radius_lookup f ⟨i,hin⟩ hi']
      by_cases hmn : m < n
      · simp only [radiusAt, dif_pos hmn]
        by_cases he : f ⟨i,hin⟩ = f ⟨m,hmn⟩
        · exact Or.inr (he ▸ pack _ _ hi' he)
        · exact Or.inl (fun eq => he (Fin.ext (by omega)))
      · simp [radiusAt, hmn]
    · rw [← happ]
      apply List.all_eq_true.mpr
      intro x hx
      have hb : x < min (m+1) 12 := by simpa [prefix_length] using hx
      have hxm := (lt_min_iff.mp hb).1
      have hxn : x < n := by have := (lt_min_iff.mp hb).2; omega
      exact decide_eq_true (enough_slots f d pack cov ⟨x,hxn⟩ hxm)

private def expand (ps : List (List Nat)) := ps.flatMap children

private theorem expand_join {a b c d : List (List Nat)}
    (ha : expand a = c) (hb : expand b = d) : expand (a ++ b) = c ++ d := by
  simpa only [expand, List.flatMap_append] using congrArg₂ List.append ha hb

private theorem advance (m : Nat) {ps qs : List (List Nat)} (h : frontier m = ps)
    (next : expand ps = qs) : frontier (m+1) = qs := by
  change expand (frontier m) = qs
  rwa [h]

open Lean Meta in
/-- Reify tiny batches of prefixes as numerals and lists. Each leaf proof
is reflexivity, checked by reducing the actual expansion in the kernel.
The compiled computation only proposes the two sides of the equality. -/
private meta partial def checkBatch (ps : List (List Nat)) : MetaM Expr := do
  let rhs := toExpr (expand ps)
  let goal ← mkEq (mkApp (mkConst ``expand) (toExpr ps)) rhs
  if ps.length ≤ 2 then
    mkAuxTheorem goal (← mkEqRefl rhs)
  else
    let half := ps.length / 2
    let a ← checkBatch (ps.take half)
    let b ← checkBatch (ps.drop half)
    mkAuxTheorem goal (← mkAppM ``expand_join #[a,b])

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem exhausted : frontier 13 = [] := by
  run_tac
    let mut proof ← Lean.Meta.mkEqRefl (Lean.toExpr ([[]] : List (List Nat)))
    for m in [:13] do
      let next ← checkBatch (frontier m)
      proof ← Lean.Meta.mkAppM ``advance #[Lean.toExpr m, proof, next]
    (← Lean.Elab.Tactic.getMainGoal).assign proof

/-- No path on at least twelve vertices admits twelve broadcast groups
with radii in 1,...,12. There is no upper bound on n. -/
theorem excludes_twelve : Excludes 12 := by
  intro n hn ⟨f, d, pack, cov⟩
  have h := actual_mem hn f d pack cov 13 (by decide)
  simp [exhausted] at h

end PackingDomatic
