import Hundred
import Upper

/-!
# Strict bounds for the sharp constant

This file combines two independent certificates.  It needs no numerical
hypotheses and imports neither the fast series nor a proposed extremizer.
-/

namespace BarnardSteinerberger

/-- The lower endpoint as a single 100-place rational number. -/
noncomputable def lowerEndpoint : ℝ :=
  4103781957225154566209597054434251857438050263112890056497048678810129421334636306551746060449284830
    / 10 ^ 100

/-- Applies to any proposed answer via the normalized level-set formulation. -/
theorem bounds_of_lub {C : ℝ} (h : IsLUB {c | Attainable c} C) :
    lowerEndpoint < C ∧ C < 1643 / 4000 := by
  rw [h.unique value_lub]
  exact ⟨Witness.Packed.high_precision, Sectors.upper_bound⟩

/-- The original real-line minimum and the normalized formulation give the
same sharp constant, strictly inside the certified interval. -/
theorem certified_bounds :
    IsLeast {C | Inequality C} value ∧
    IsLUB {c | Attainable c} value ∧
    lowerEndpoint < value ∧ value < 1643 / 4000 := by
  have h := sharp_constant
  rw [series_eq] at h
  exact ⟨h, value_lub, bounds_of_lub value_lub⟩

/-- Some integrable density of total mass one strictly improves the
lower endpoint simultaneously at every lag in the closed interval. -/
theorem attainable_above : ∃ c : ℝ, lowerEndpoint < c ∧ Attainable c := by
  by_contra! h
  have hu : value ≤ lowerEndpoint := value_lub.2 fun c hc =>
    le_of_not_gt fun hlt => h c hlt hc
  exact (bounds_of_lub value_lub).1.not_ge hu

end BarnardSteinerberger
