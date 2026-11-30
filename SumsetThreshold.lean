import SumsetThreshold.Counting

namespace SumsetThreshold

/-- Every target frequency strictly exceeds every outsider frequency. -/
def Dominates (q : ℕ) : Prop :=
  ∀ w s : ℕ, Target w → ¬Target s → frequency q s < frequency q w

theorem dominates_of_ge_sixteen {q : ℕ} (hq : 16 ≤ q) : Dominates q := by
  intro w s hw hs
  simpa only [frequency_eq_rayCount] using ray_dominance hq hw hs

theorem boundary_fifteen : frequency 15 20 = 92 ∧ frequency 15 18 = 106 := by
  simpa only [frequency_eq_rayCount] using ray_failure

theorem fails_at_fifteen : ¬Dominates 15 := by
  intro h
  have he := h 20 18 (by decide) (by decide)
  obtain ⟨h20, h18⟩ := boundary_fifteen
  omega

/-- The thresholds after which dominance holds forever are precisely the integers ≥ 16. -/
theorem sharp_threshold (Q : ℕ) : (∀ q ≥ Q, Dominates q) ↔ 16 ≤ Q := by
  constructor
  · intro h
    by_contra! hQ
    exact fails_at_fifteen (h 15 (by omega))
  · intro h q hq
    exact dominates_of_ge_sixteen (le_trans h hq)

end SumsetThreshold
