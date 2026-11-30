import PackingDomatic.Obstruction
import PackingDomatic.Witnesses

namespace PackingDomatic

/-- Problem 1 of Brešar, Ferme and Hu: twelve is the least positive k for
which *every* path on at least k vertices fails to admit k radii and groups. -/
theorem threshold_is_twelve : IsLeast {k : Nat | 0 < k ∧ Excludes k} 12 := by
  refine ⟨⟨by decide, excludes_twelve⟩, ?_⟩
  intro k hk
  by_contra! hlt
  obtain ⟨n, hn, ha⟩ := smaller_admits k hk.1 hlt
  exact hk.2 n hn ha

end PackingDomatic
