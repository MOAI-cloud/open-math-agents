import Mathlib

/-!
# A finite Fourier hierarchy for the Barnard–Steinerberger autocorrelation constant

Source https://github.com/teorth/optimizationproblems/blob/main/constants/1c.md
Research contribution by @MOAI-cloud using Codex (GPT-6).

Use the unit-mass level-set form. Translation exchanges positive and negative
lags, and products are integrated in the nonnegative extended reals.
The variables of a Fourier test live on a finite set of frequencies.

The problem is due to R. C. Barnard and S. Steinerberger (arXiv:1903.08731).
For the relationship with weighted difference bases see N. Kravitz
(arXiv:2004.06611). See also the separate submission by @asieke in
lefttosolve2/open-math-agents#371875 for another series via cyclic arrays.

* `matrix_main` and `exclusion` give two finite positive semidefinite tests.
* `algebraic_main` gives an absolutely convergent series with no transcendental
  constants in its finite programs.
* `sharp_constant` treats the original inequality for all integrable functions
  which are nonnegative almost everywhere.
* `fast_main` reduces the size of the truncation by sampling and repairing
  the lost correlations after deleting a collection of blocks.
* `integer_main` gives an alternative using just finite integer optimizations
  and a division, with an explicit error.

The numerical certificates in the accompanying note are separate.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace BarnardSteinerberger

/-- Attainable heights of the autocorrelation on the closed interval. -/
def Attainable (c : ℝ) : Prop :=
  0 ≤ c ∧ ∃ f : ℝ → ℝ≥0∞, Measurable f ∧ (∫⁻ x, f x) = 1 ∧
    ∀ t : ℝ, |t| ≤ 1 → ENNReal.ofReal c ≤ ∫⁻ x, f x * f (x + t)

/-- Complex character of the circle of circumference L. -/
def wave (L : ℝ) (j : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (↑(2 * Real.pi * (j : ℝ) * x / L) * Complex.I)

/-- A finite trigonometric polynomial. -/
def trig (L : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ S, a j * wave L j x

/-- Real and nonnegative. -/
def PositiveReal (z : ℂ) : Prop := 0 ≤ z.re ∧ z.im = 0

/-- The two truncated moment constraints in their test-polynomial form.
Only the entries of z and a on the finite set S are used when 0 ∈ S. -/
def Feasible (L : ℝ) (S : Finset ℤ) (c : ℝ) (z : ℤ → ℂ) : Prop :=
  0 ≤ c ∧ c ≤ 1 / 2 ∧ z 0 = 1 ∧
    ∀ a : ℤ → ℂ, (∀ x, PositiveReal (trig L S a x)) →
      PositiveReal (∑ j ∈ S, a j * z j) ∧
      c * (∫ t in Icc (-1 : ℝ) 1, (trig L S a t).re) ≤
        (∑ j ∈ S, a j * (conj (z j) * z j)).re

/-- One finite optimization problem. -/
def program (L : ℝ) (S : Finset ℤ) : ℝ :=
  sSup {c | ∃ z, Feasible L S c z}

variable {L : ℝ} {S : Finset ℤ} {c : ℝ}

@[simp] lemma wave_zero (x : ℝ) : wave L 0 x = 1 := by simp [wave]

@[simp] lemma wave_norm (L : ℝ) (j : ℤ) (x : ℝ) : ‖wave L j x‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

lemma wave_cont (L : ℝ) (j : ℤ) : Continuous (wave L j) := by
  unfold wave
  fun_prop

lemma trig_cont (L : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) : Continuous (trig L S a) := by
  unfold trig
  exact continuous_finsetSum _ (fun j _ => continuous_const.mul (wave_cont L j))

lemma wave_add (L : ℝ) (j : ℤ) (x y : ℝ) :
    wave L j (x + y) = wave L j x * wave L j y := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma wave_sub (L : ℝ) (j : ℤ) (x y : ℝ) :
    wave L j (x - y) = conj (wave L j y) * wave L j x := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma wave_diff (L : ℝ) (j k : ℤ) (x : ℝ) :
    wave L (j-k) x = conj (wave L k x) * wave L j x := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma wave_periodic (hL : 0 < L) (j : ℤ) : Function.Periodic (wave L j) L := by
  intro x
  rw [wave_add]
  suffices wave L j L = 1 by rw [this, mul_one]
  unfold wave
  rw [mul_div_cancel_right₀ _ hL.ne']
  push_cast
  convert Complex.exp_int_mul_two_pi_mul_I j using 2
  ring

lemma trig_periodic (hL : 0 < L) (S : Finset ℤ) (a : ℤ → ℂ) :
    Function.Periodic (trig L S a) L := by
  intro x
  exact Finset.sum_congr rfl fun j _ => congrArg (a j * ·) (wave_periodic hL j x)

lemma wave_integrable (L : ℝ) (j : ℤ) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (wave L j) μ :=
  Integrable.of_bound (wave_cont L j).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => (wave_norm L j x).le)

lemma eval_integral (L : ℝ) (S : Finset ℤ) (a : ℤ → ℂ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (∫ x, trig L S a x ∂μ) = ∑ j ∈ S, a j * ∫ x, wave L j x ∂μ := by
  unfold trig
  rw [integral_finsetSum _ (fun j _ => (wave_integrable L j μ).const_mul (a j))]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

lemma trig_integrable (L : ℝ) (S : Finset ℤ) (a : ℤ → ℂ)
    (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (trig L S a) μ := by
  exact integrable_finsetSum _ fun j _ => (wave_integrable L j μ).const_mul (a j)

lemma PositiveReal.coe_re {z : ℂ} (h : PositiveReal z) : (z.re : ℂ) = z := by
  apply Complex.ext <;> simp [h.2]

end BarnardSteinerberger

end

/-! ## The distribution of a difference and the upper bound -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace BarnardSteinerberger
variable {c : ℝ} {μ : Measure ℝ}

/-- The distribution of the difference of two independent draws. -/
def differences (μ : Measure ℝ) : Measure ℝ :=
  (μ.prod μ).map fun p => p.2 - p.1

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (differences μ) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

lemma differences_density {f : ℝ → ℝ≥0∞}
    (hf : Measurable f) (hn : ∫⁻ x, f x = 1)
    {A : Set ℝ} (hA : MeasurableSet A) :
    differences (volume.withDensity f) A = ∫⁻ t in A, ∫⁻ x, f x * f (x + t) := by
  let ν := (volume : Measure ℝ).withDensity f
  have : IsProbabilityMeasure ν := by
    rw [isProbabilityMeasure_iff, show ν = _ from rfl, withDensity_apply _ MeasurableSet.univ]
    simpa using hn
  let g : ℝ → ℝ≥0∞ := A.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hA
  have h : (∫⁻ t, g t ∂differences ν) = differences ν A := by
    simpa [g] using (lintegral_indicator_const (μ := differences ν) hA 1)
  change differences ν A = _
  rw [← h, differences, lintegral_map hg (by fun_prop)]
  rw [lintegral_prod _ (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ hf]
  · change (∫⁻ x, f x * ∫⁻ y, g (y - x) ∂ν) = _
    have shift (x : ℝ) :
        f x * (∫⁻ y, g (y-x) ∂ν) = ∫⁻ t, g t * (f x * f (x+t)) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ hf (by fun_prop)]
      rw [← lintegral_add_left_eq_self (fun y => (f * fun u => g (u-x)) y) x]
      rw [← lintegral_const_mul _ (by fun_prop)]
      apply lintegral_congr
      intro t
      simp only [Pi.mul_apply, add_sub_cancel_left]
      ac_rfl
    simp_rw [shift]
    rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
    rw [← lintegral_indicator hA]
    apply lintegral_congr
    intro t
    rw [lintegral_const_mul _ (by fun_prop)]
    by_cases ht : t ∈ A <;> simp [g, ht]
  · exact Measurable.lintegral_prod_right (by unfold Function.uncurry; fun_prop)

lemma attainable_measure (hc : Attainable c) :
    ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧
      ENNReal.ofReal c • volume.restrict (Icc (-1 : ℝ) 1) ≤ differences μ := by
  obtain ⟨_,f,hf,hn,hc⟩ := hc
  refine ⟨volume.withDensity f, ?_, ?_⟩
  · rw [isProbabilityMeasure_iff, withDensity_apply _ MeasurableSet.univ]
    simpa using hn
  refine Measure.le_iff.mpr fun A hA => ?_
  rw [differences_density hf hn hA, Measure.smul_apply, Measure.restrict_apply hA]
  change ENNReal.ofReal c * volume (A ∩ Icc (-1 : ℝ) 1) ≤ _
  rw [← setLIntegral_const]
  refine le_trans (setLIntegral_mono' (hA.inter measurableSet_Icc) ?_)
    (lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl)
  exact fun t ht => hc t (abs_le.mpr ht.2)

lemma height_le_half [IsProbabilityMeasure μ] (hc : 0 ≤ c)
    (h : ENNReal.ofReal c • volume.restrict (Icc (-1 : ℝ) 1) ≤ differences μ) :
    c ≤ 1 / 2 := by
  have h' := Measure.le_iff'.mp h univ
  rw [Measure.smul_apply, Measure.restrict_apply_univ, Real.volume_Icc, measure_univ] at h'
  change ENNReal.ofReal c * ENNReal.ofReal (1 - (-1)) ≤ 1 at h'
  have := ENNReal.toReal_mono ENNReal.one_ne_top h'
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 - -1), ENNReal.toReal_one] at this
  linarith

lemma difference_wave [IsProbabilityMeasure μ] (L : ℝ) (j : ℤ) :
    (∫ t, wave L j t ∂differences μ) =
      conj (∫ x, wave L j x ∂μ) * (∫ x, wave L j x ∂μ) := by
  rw [differences, integral_map (by fun_prop) (wave_cont L j).aestronglyMeasurable]
  simp_rw [wave_sub]
  rw [integral_prod_mul (fun x => conj (wave L j x)) (wave L j), integral_conj]

/-- Every admissible density gives feasible moments at every order. -/
theorem attainable_feasible (hc : Attainable c) (L : ℝ) (S : Finset ℤ) :
    ∃ z, Feasible L S c z := by
  obtain ⟨μ,hμ,h⟩ := attainable_measure hc
  refine ⟨fun j => ∫ x, wave L j x ∂μ, hc.1, height_le_half hc.1 h, ?_, ?_⟩
  · simp
  intro a ha
  constructor
  · rw [← eval_integral]
    have eq : (∫ x, trig L S a x ∂μ) = ↑(∫ x, (trig L S a x).re ∂μ) := by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => (ha x).coe_re.symm)
    rw [eq]
    exact ⟨integral_nonneg (fun x => (ha x).1), rfl⟩
  · simp_rw [← difference_wave]
    rw [← eval_integral]
    have hint := trig_integrable L S a (differences μ)
    have hpos : 0 ≤ᵐ[differences μ] fun x => (trig L S a x).re :=
      Filter.Eventually.of_forall fun x => (ha x).1
    have H := integral_mono_measure h hpos hint.re
    rw [integral_smul_measure, ENNReal.toReal_ofReal hc.1, smul_eq_mul] at H
    exact H.trans_eq (integral_re hint)

theorem attainable_le_program (hc : Attainable c) (L : ℝ) (S : Finset ℤ) :
    c ≤ program L S := by
  unfold program
  refine le_csSup ?_ (show c ∈ {d | ∃ z, Feasible L S d z} from attainable_feasible hc L S)
  refine ⟨1/2, ?_⟩
  rintro t ⟨z,hz⟩
  exact hz.2.1

end BarnardSteinerberger

end

/-! ## Elementary Fourier identities -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace BarnardSteinerberger
variable {L : ℝ} {S : Finset ℤ}

lemma interval_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l r : ℝ} (hlr : l ≤ r) (f : ℝ → E) :
    (∫ x in l..r, f x) = ∫ x in Icc l r, f x := by
  rw [intervalIntegral.integral_of_le hlr, integral_Icc_eq_integral_Ioc]

lemma wave_integral (hL : 0 < L) (j : ℤ) (u : ℝ) :
    (∫ x in Icc u (u+L), wave L j x) = if j = 0 then (L : ℂ) else 0 := by
  rw [← interval_Icc (by linarith)]
  split_ifs with hj
  · subst j
    simp [intervalIntegral.integral_const, Complex.real_smul]
  let d : ℝ := L/(2*(j : ℝ))
  have hd : wave L j d = -1 := by
    have j0 : (j : ℝ) ≠ 0 := by exact_mod_cast hj
    have h : 2 * Real.pi * (j : ℝ) * d / L = Real.pi := by
      unfold d
      field_simp
    rw [wave, h, Complex.exp_pi_mul_I]
  have h := (wave_periodic hL j).intervalIntegral_add_eq (u+d) u
  rw [show u+d+L = u+L+d by ring, ← intervalIntegral.integral_comp_add_right] at h
  simp_rw [wave_add L j _ d, hd, mul_neg_one, intervalIntegral.integral_neg] at h
  exact neg_eq_self.mp h

lemma trig_mean (hL : 0 < L) (hS : 0 ∈ S) (a : ℤ → ℂ) (u : ℝ) :
    (∫ x in Icc u (u+L), trig L S a x) = a 0 * L := by
  rw [eval_integral]
  simp_rw [wave_integral hL]
  simp [hS]

lemma shift_trig (L : ℝ) (S : Finset ℤ) (a : ℤ → ℂ) (t x : ℝ) :
    trig L S (fun j => a j * wave L j t) x = trig L S a (x+t) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [wave_add]; ring

/-- Coefficients of the circular autocorrelation. -/
def power (L : ℝ) (a : ℤ → ℂ) (j : ℤ) : ℂ := conj (a j) * a j * L

lemma trig_cross (hL : 0 < L) (S : Finset ℤ) (a b : ℤ → ℂ) (u : ℝ) :
    (∫ x in Icc u (u+L), conj (trig L S a x) * trig L S b x) =
    ∑ j ∈ S, conj (a j) * b j * L := by
  let f (k j : ℤ) (x : ℝ) := conj (a k) * b j * wave L (j-k) x
  have hf (k j : ℤ) : IntegrableOn (f k j) (Icc u (u+L)) :=
    (continuous_const.mul (wave_cont L (j-k))).integrableOn_Icc
  have hx (x : ℝ) : conj (trig L S a x) * trig L S b x = ∑ k ∈ S, ∑ j ∈ S, f k j x := by
    unfold trig
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold f
    rw [wave_diff]
    ring
  simp_rw [hx]
  rw [integral_finsetSum S (fun k _ => integrable_finsetSum S (fun j _ => hf k j))]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integral_finsetSum S (fun j _ => hf k j)]
  simp only [f, integral_const_mul, wave_integral hL, sub_eq_zero]
  simp [hk]

lemma trig_power (hL : 0 < L) (S : Finset ℤ) (a : ℤ → ℂ) (u t : ℝ) :
    (∫ x in Icc u (u+L), conj (trig L S a x) * trig L S a (x+t)) =
    trig L S (power L a) t := by
  simp_rw [← shift_trig L S a t]
  rw [trig_cross hL]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold power
  ring

lemma trig_real_power (hL : 0 < L) {a : ℤ → ℂ} (ha : ∀ x, PositiveReal (trig L S a x))
    (u t : ℝ) :
    (↑(∫ x in Icc u (u+L), (trig L S a x).re * (trig L S a (x+t)).re) : ℂ) =
    trig L S (power L a) t := by
  rw [← integral_complex_ofReal, ← trig_power hL S a u t]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  dsimp only
  rw [Complex.ofReal_mul, (ha (x+t)).coe_re]
  have h : conj (trig L S a x) = ↑(trig L S a x).re := by
    exact congrArg conj (ha x).coe_re.symm |>.trans (Complex.conj_ofReal _)
  rw [h]

lemma power_positive (hL : 0 < L) {a : ℤ → ℂ} (ha : ∀ x, PositiveReal (trig L S a x))
    (t : ℝ) : PositiveReal (trig L S (power L a) t) := by
  rw [← trig_real_power hL ha 0 t]
  exact ⟨integral_nonneg (fun x => mul_nonneg (ha x).1 (ha (x+t)).1), rfl⟩

end BarnardSteinerberger

end

/-! ## Normalization and lifting from a circle -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace BarnardSteinerberger
variable {k : ℕ} {r c : ℝ} {F : ℝ → ℝ}

lemma scale_lintegral (hr : 0 < r) {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g (r*x)) = ENNReal.ofReal r⁻¹ * ∫⁻ x, g x := by
  rw [← lintegral_map hg (show Measurable (fun x : ℝ => r*x) by fun_prop),
    Real.map_volume_mul_left hr.ne', lintegral_smul_measure, abs_of_pos (inv_pos.mpr hr)]
  rfl

/-- Compress a finite-mass witness and normalize it. -/
lemma attain_scaled {g : ℝ → ℝ≥0∞} {m : ℝ} (hg : Measurable g)
    (hm : 0 < m) (hmass : (∫⁻ x, g x) = ENNReal.ofReal m)
    (hr : 0 < r) (hc : 0 ≤ c)
    (high : ∀ t : ℝ, |t| ≤ r → ENNReal.ofReal c ≤ ∫⁻ x, g x * g (x+t)) :
    Attainable (r * c / m^2) := by
  let A := ENNReal.ofReal (r/m)
  refine ⟨by positivity, fun x => A * g (r*x), by fun_prop, ?_, ?_⟩
  · dsimp only
    rw [lintegral_const_mul _ (by fun_prop),
      scale_lintegral hr hg, hmass]
    unfold A
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      show r/m*(r⁻¹*m) = 1 by field_simp, ENNReal.ofReal_one]
  intro t ht
  dsimp only
  have ht' : |r*t| ≤ r := by
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le ht
  have he (x : ℝ) : A * g (r*x) * (A * g (r*(x+t))) =
      (A*A) * (g (r*x) * g (r*x+r*t)) := by rw [mul_add]; ac_rfl
  simp_rw [he]
  have hmeas : Measurable (fun x : ℝ => g x * g (x+r*t)) := by fun_prop
  rw [lintegral_const_mul _ (by fun_prop), scale_lintegral hr hmeas]
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right (high _ ht') _) _)
  unfold A
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (congrArg ENNReal.ofReal (by field_simp))

lemma attainable_of_le {d : ℝ} (hd : Attainable d) (hc : 0 ≤ c) (hcd : c ≤ d) :
    Attainable c := by
  obtain ⟨_,f,hf,hm,h⟩ := hd
  exact ⟨hc,f,hf,hm,fun t ht => (ENNReal.ofReal_le_ofReal hcd).trans (h t ht)⟩

lemma cheap_cut (hk : 0 < k) (hF : Continuous F)
    (hmass : ∀ u : ℝ, (∫ x in Icc u (u+k), F x) = 1) :
    ∃ a : ℝ, (∫ x in Icc a (a+1), F x) ≤ 1 / (k : ℝ) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  let H : ℕ → ℝ := fun n => ∫ x in (0 : ℝ)..(n : ℝ), F x
  have hs : ∑ i ∈ Finset.range k, (H (i+1) - H i) = 1 := by
    rw [Finset.sum_range_sub]
    unfold H
    simpa [interval_Icc k0.le] using hmass 0
  by_contra! h
  have hb : ∑ _i ∈ Finset.range k, 1 / (k : ℝ) < ∑ i ∈ Finset.range k, (H (i+1) - H i) := by
    apply Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hk.ne')
    intro i _
    have hi := h i
    unfold H
    push_cast
    rw [← interval_Icc (by linarith)] at hi
    have Hsum := intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (μ := volume) 0 (i:ℝ)) (hF.intervalIntegrable _ (i+1 : ℝ))
    linarith
  rw [hs] at hb
  simp [k0.ne'] at hb

/-- Lift one period and one unit of overlap to the line. The correlation
integral can start anywhere in a full period, including for negative lags. -/
lemma cut_and_lift (hk : 0 < k) (hF : Continuous F) (hn : ∀ x, 0 ≤ F x)
    (hmass : ∀ u : ℝ, (∫ x in Icc u (u+k), F x) = 1)
    (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 ≤ c)
    (high : ∀ t : ℝ, |t| ≤ r → ∀ u : ℝ, c ≤ ∫ x in Icc u (u+k), F x * F (x+t)) :
    Attainable (r * c / (1 + 1 / (k : ℝ))^2) := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨a,ha⟩ := cheap_cut hk hF hmass
  let W := Icc a (a+1+k)
  let m := ∫ x in W, F x
  have hm : m = (∫ x in Icc a (a+1), F x) + 1 := by
    unfold m W
    nth_rw 3 [← hmass (a+1)]
    rw [← interval_Icc (by linarith), ← interval_Icc (by linarith),
      ← interval_Icc (by linarith), intervalIntegral.integral_add_adjacent_intervals
        (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]
  have hn' : 0 ≤ ∫ x in Icc a (a+1), F x := integral_nonneg hn
  have hm0 : 0 < m := by linarith
  have hm1 : m ≤ 1 + 1 / (k : ℝ) := by linarith
  let g := W.indicator (fun x => ENNReal.ofReal (F x))
  have hg : Measurable g := hF.measurable.ennreal_ofReal.indicator measurableSet_Icc
  have gm : (∫⁻ x, g x) = ENNReal.ofReal m := by
    rw [lintegral_indicator measurableSet_Icc]
    exact (ofReal_integral_eq_lintegral_ofReal hF.integrableOn_Icc
      (Filter.Eventually.of_forall hn)).symm
  refine attainable_of_le (attain_scaled hg hm0 gm hr hc ?_) (by positivity)
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr))
  intro t ht
  obtain ⟨tl,th⟩ := abs_le.mp ht
  let u := if 0 ≤ t then a else a+1
  have sub (x : ℝ) (hx : x ∈ Icc u (u+k)) : x ∈ W ∧ x+t ∈ W := by
    simp only [u, W, mem_Icc] at *
    split_ifs at hx <;> constructor <;> constructor <;> linarith [hx.1,hx.2]
  refine (ENNReal.ofReal_le_ofReal (high t ht u)).trans ?_
  have hi : Continuous (fun x => F x * F (x+t)) := by fun_prop
  rw [ofReal_integral_eq_lintegral_ofReal hi.integrableOn_Icc
    (Filter.Eventually.of_forall fun x => mul_nonneg (hn x) (hn (x+t)))]
  refine le_trans (setLIntegral_mono' measurableSet_Icc ?_) (setLIntegral_le_lintegral _ _)
  intro x hx
  obtain ⟨hx1,hx2⟩ := sub x hx
  simp only [g, indicator_of_mem hx1, indicator_of_mem hx2, ENNReal.ofReal_mul (hn x), le_refl]

end BarnardSteinerberger

end

/-! ## From feasible moments to an attainable density -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace BarnardSteinerberger
variable {k : ℕ} {L δ c t : ℝ} {S : Finset ℤ}
  {a z : ℤ → ℂ} {K : ℝ → ℝ}

/-- Unnormalized mass of a smoothing kernel near zero. -/
def core (K : ℝ → ℝ) (δ : ℝ) := ∫ x in Icc (-δ) δ, K x

lemma translated_core (hK : Continuous K) (hn : ∀ x, 0 ≤ K x) (hδ : 0 ≤ δ)
    (ht : |t| ≤ 1 - 2*δ) {x : ℝ} (hx : x ∈ Icc (-δ) δ) :
    core K δ ≤ ∫ s in Icc (-1 : ℝ) 1, K (x+(s+t)) := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  have shift (s : ℝ) : x+(s+t) = s+(x+t) := by ring
  simp_rw [shift]
  rw [← interval_Icc (by norm_num), intervalIntegral.integral_comp_add_right]
  unfold core
  rw [← interval_Icc (by linarith)]
  exact intervalIntegral.integral_mono_interval (by linarith [hx.2]) (by linarith)
    (by linarith [hx.1]) (Filter.Eventually.of_forall hn) (hK.intervalIntegrable _ _)

/-- Mass in the interval of safe shifts after smoothing twice. -/
lemma double_core (hK : Continuous K) (hn : ∀ x, 0 ≤ K x) (hδ : 0 ≤ δ)
    (hL : 2*δ ≤ L) (ht : |t| ≤ 1 - 2*δ) :
    (core K δ)^2 ≤
      ∫ s in Icc (-1 : ℝ) 1, ∫ x in Icc (-δ) (-δ+L), K x * K (x+(s+t)) := by
  let f (s x : ℝ) := K x * K (x+(s+t))
  let I := Icc (-1 : ℝ) 1
  let J := Icc (-δ) (-δ+L)
  have hi : Integrable (Function.uncurry f) ((volume.restrict I).prod (volume.restrict J)) := by
    rw [Measure.prod_restrict]
    apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    apply Continuous.continuousOn
    unfold Function.uncurry f
    fun_prop
  rw [integral_integral_swap hi]
  have sub : Icc (-δ) δ ⊆ J := Icc_subset_Icc le_rfl (by linarith)
  have hi' : IntegrableOn (fun x => ∫ s in I, f s x) J := hi.integral_prod_right
  have hn' : 0 ≤ᵐ[volume.restrict J] fun x => ∫ s in I, f s x :=
    Filter.Eventually.of_forall fun x => integral_nonneg (fun s => mul_nonneg (hn _) (hn _))
  refine le_trans ?_ (setIntegral_mono_set hi' hn' (Filter.Eventually.of_forall sub))
  rw [sq]
  have eq : core K δ * core K δ = ∫ x in Icc (-δ) δ, K x * core K δ := by
    rw [integral_mul_const]; rfl
  rw [eq]
  apply setIntegral_mono_on (hK.integrableOn_Icc.mul_const _) (hi'.mono_set sub) measurableSet_Icc
  intro x hx
  dsimp only [f, I]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (translated_core hK hn hδ ht hx) (hn x)

lemma smoothed_positive (hz : Feasible L S c z)
    (ha : ∀ x, PositiveReal (trig L S a x)) (x : ℝ) :
    PositiveReal (trig L S (fun j => a j * z j) x) := by
  have h := (hz.2.2.2 (fun j => a j * wave L j x) (by
    intro y
    rw [shift_trig]
    exact ha _)).1
  convert h using 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma smoothed_mean (hL : 0 < L) (hS : 0 ∈ S) (hz : Feasible L S c z)
    (ha : ∀ x, PositiveReal (trig L S a x)) (u v : ℝ) :
    (∫ x in Icc u (u+L), (trig L S (fun j => a j * z j) x).re) =
    ∫ x in Icc v (v+L), (trig L S a x).re := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← integral_complex_ofReal]
  simp_rw [(smoothed_positive hz ha _).coe_re, (ha _).coe_re]
  rw [trig_mean hL hS, trig_mean hL hS, hz.2.2.1, mul_one]

lemma smoothed_corr (hL : 0 < L) (hz : Feasible L S c z)
    (ha : ∀ x, PositiveReal (trig L S a x)) (hδ : 0 ≤ δ) (hd : 2*δ ≤ L)
    (ht : |t| ≤ 1 - 2*δ) (u : ℝ) :
    let F (x : ℝ) := (trig L S (fun j => a j * z j) x).re
    c * core (fun x => (trig L S a x).re) δ ^ 2 ≤ ∫ x in Icc u (u+L), F x * F (x+t) := by
  let K (x : ℝ) := (trig L S a x).re
  let b (j : ℤ) := power L a j * wave L j t
  have h :=
    (hz.2.2.2 b (by
      intro y
      unfold b
      rw [shift_trig]
      exact power_positive hL ha _)).2
  have e1 (s : ℝ) : (trig L S b s).re =
      ∫ x in Icc (-δ) (-δ+L), K x * K (x+(s+t)) := by
    unfold b
    rw [shift_trig, ← trig_real_power hL ha (-δ)]
    rfl
  have e2 : (∑ j ∈ S, b j * (conj (z j) * z j)) =
      trig L S (power L fun j => a j * z j) t := by
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold b power
    rw [map_mul]
    ring
  simp_rw [e1] at h
  rw [e2, ← trig_real_power hL (smoothed_positive hz ha) u, Complex.ofReal_re] at h
  exact le_trans (mul_le_mul_of_nonneg_left
    (double_core (Complex.continuous_re.comp (trig_cont L S a)) (fun x => (ha x).1) hδ hd ht) hz.1) h

/-- A finite feasible point yields an attainable density, with an explicit loss.
The kernel is arbitrary so applications can optimize its concentration. -/
theorem finite_to_density (hk : 0 < k) (hS : 0 ∈ S) (hz : Feasible k S c z)
    (ha : ∀ x, PositiveReal (trig k S a x)) (hδ : 0 ≤ δ) (hd : 2*δ < 1)
    (hm : (∫ x in Icc (-(k : ℝ)/2) (k/2), (trig k S a x).re) = 1) :
    Attainable ((1-2*δ) * (c * core (fun x => (trig k S a x).re) δ ^ 2) /
      (1 + 1 / (k : ℝ))^2) := by
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have k0 : (0 : ℝ) < k := by linarith
  apply cut_and_lift hk (Complex.continuous_re.comp (trig_cont k S (fun j => a j * z j)))
    (fun x => (smoothed_positive hz ha x).1) _ (by linarith) (by linarith)
    (mul_nonneg hz.1 (sq_nonneg _))
  · exact fun _ ht u => smoothed_corr k0 hz ha hδ (hd.le.trans k1) ht u
  intro u
  simp only [Function.comp_apply]
  rw [smoothed_mean k0 hS hz ha u (-(k : ℝ)/2), show -(k : ℝ)/2+k=k/2 by ring, hm]

end BarnardSteinerberger

end

/-! ## Finite frequency support of the kernel -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace BarnardSteinerberger
variable {L : ℝ} {m n : ℕ} {f g : ℝ → ℂ}

/-- The frequencies from -n through n. -/
def band (n : ℕ) := Finset.Icc (-(n : ℤ)) n

lemma mem_band {j : ℤ} : j ∈ band n ↔ -(n : ℤ) ≤ j ∧ j ≤ n := Finset.mem_Icc
@[simp] lemma zero_band (n : ℕ) : 0 ∈ band n := by rw [mem_band]; omega

def InBand (L : ℝ) (n : ℕ) (f : ℝ → ℂ) : Prop :=
  ∃ a : ℤ → ℂ, ∀ x, trig L (band n) a x = f x

lemma wave_sum (L : ℝ) (i j : ℤ) (x : ℝ) :
    wave L (i+j) x = wave L i x * wave L j x := by
  unfold wave
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma inBand_wave (L : ℝ) {j : ℤ} (hj : j ∈ band n) : InBand L n (wave L j) := by
  refine ⟨fun i => if i = j then 1 else 0, ?_⟩
  intro x
  simp [trig, ite_mul, hj]

lemma inBand_const (L : ℝ) (n : ℕ) (a : ℂ) : InBand L n (fun _ => a) := by
  refine ⟨fun i => if i = 0 then a else 0, ?_⟩
  intro x
  simp [trig, ite_mul]

lemma InBand.add (hf : InBand L n f) (hg : InBand L n g) :
    InBand L n (fun x => f x + g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨fun j => a j + b j, ?_⟩
  intro x
  dsimp only
  rw [← ha, ← hb]
  simp [trig, add_mul, Finset.sum_add_distrib]

lemma InBand.scale (hf : InBand L n f) (c : ℂ) : InBand L n (fun x => c * f x) := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨fun j => c * a j, ?_⟩
  intro x
  dsimp only
  rw [← ha]
  simp [trig, mul_assoc, Finset.mul_sum]

lemma InBand.mul (hf : InBand L m f) (hg : InBand L n g) :
    InBand L (m+n) (fun x => f x * g x) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  refine ⟨fun k => ∑ i ∈ band m, ∑ j ∈ band n, if k = i+j then a i * b j else 0, ?_⟩
  intro x
  dsimp only
  rw [← ha, ← hb]
  unfold trig
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hij : i+j ∈ band (m+n) := by
    rw [mem_band] at hi hj ⊢
    omega
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', if_pos hij, wave_sum]
  ring

lemma InBand.pow (hf : InBand L n f) (p : ℕ) :
    InBand L (n*p) (fun x => (f x)^p) := by
  induction p with
  | zero => simpa using inBand_const L 0 1
  | succ p ih =>
    rw [Nat.mul_succ]
    simpa only [pow_succ] using ih.mul hf

/-- Each squared cosine has integer frequencies. -/
lemma inBand_cos_sq (L : ℝ) (n : ℕ) :
    InBand L n (fun x => ↑(Real.cos ((n : ℝ)*(Real.pi*x/L)) ^ 2)) := by
  have hp := inBand_wave L (j := (n : ℤ)) (n := n) (by rw [mem_band]; omega)
  have hn := inBand_wave L (j := -(n : ℤ)) (n := n) (by rw [mem_band]; omega)
  have h := (inBand_const L n (1/2)).add ((hp.add hn).scale (1/4))
  convert h using 1
  funext x
  rw [Real.cos_sq, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_div,
      Complex.ofReal_cos, Complex.cos]
  unfold wave
  push_cast
  ring_nf

/-- The normalized length-2^m Dirichlet sum squared, written as a product
to avoid division at removable singularities. -/
def dyadic (m : ℕ) (x : ℝ) := ∏ j ∈ Finset.range m, Real.cos ((2:ℝ)^j*x)^2

lemma dyadic_succ (m : ℕ) (x : ℝ) :
    dyadic (m+1) x = dyadic m x * Real.cos ((2:ℝ)^m*x)^2 := Finset.prod_range_succ _ _

lemma dyadic_band (L : ℝ) (m : ℕ) :
    InBand L (2^m-1) (fun x => ↑(dyadic m (Real.pi*x/L))) := by
  induction m with
  | zero => simpa [dyadic] using inBand_const L 0 1
  | succ m ih =>
    have eq : 2^(m+1)-1 = (2^m-1) + 2^m := by
      have := Nat.one_le_two_pow (n := m)
      rw [pow_succ]
      omega
    rw [eq]
    simpa only [dyadic_succ, Complex.ofReal_mul, Nat.cast_pow, Nat.cast_ofNat] using
      ih.mul (inBand_cos_sq L (2^m))

def raw (L : ℝ) (m p : ℕ) (x : ℝ) := (dyadic m (Real.pi*x/L))^p

lemma raw_band (L : ℝ) (m p : ℕ) :
    InBand L ((2^m-1)*p) (fun x => ↑(raw L m p x)) := by
  simpa only [raw, Complex.ofReal_pow] using (dyadic_band L m).pow p

lemma raw_cont (L : ℝ) (m p : ℕ) : Continuous (raw L m p) := by
  unfold raw dyadic
  fun_prop

lemma raw_nonneg (L : ℝ) (m p : ℕ) (x : ℝ) : 0 ≤ raw L m p x :=
  pow_nonneg (Finset.prod_nonneg (fun _ _ => sq_nonneg _)) _

end BarnardSteinerberger

end

/-! ## Pointwise concentration -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace BarnardSteinerberger
variable {L x : ℝ} {m p : ℕ}

lemma dyadic_identity (m : ℕ) (y : ℝ) :
    Real.sin ((2:ℝ)^m*y)^2 = ((2:ℝ)^m * Real.sin y)^2 * dyadic m y := by
  induction m with
  | zero => simp [dyadic]
  | succ m ih =>
    rw [pow_succ' (2:ℝ) m, mul_assoc, Real.sin_two_mul, mul_pow, mul_pow, ih, dyadic_succ]
    ring

lemma dyadic_inner (m : ℕ) {y : ℝ} (hy : |(2:ℝ)^m*y| ≤ Real.pi / 2) :
    1 / 4 ≤ dyadic m y := by
  by_cases h : Real.sin y = 0
  · have hm : 1 ≤ (2:ℝ)^m := one_le_pow₀ (by norm_num)
    have h' : |y| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^m)] at hy
      exact le_trans (le_mul_of_one_le_left (abs_nonneg y) hm) hy
    have H := Real.mul_abs_le_abs_sin h'
    rw [h, abs_zero] at H
    have hy0 : y = 0 := by
      by_contra hn
      exact not_lt.mpr H (mul_pos (by positivity) (abs_pos.mpr hn))
    simp [hy0, dyadic]
    norm_num
  have H := Real.mul_abs_le_abs_sin hy
  have hpi : (1:ℝ) / 2 ≤ 2 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  have h1 : |((2:ℝ)^m * Real.sin y)/2| ≤ |Real.sin ((2:ℝ)^m*y)| := by
    refine le_trans ?_ H
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), abs_mul, abs_mul,
      abs_of_pos (by positivity : 0 < (2:ℝ)^m)]
    calc
      _ = 1/2*((2:ℝ)^m * |Real.sin y|) := by ring
      _ ≤ _ := mul_le_mul hpi (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs
        (by positivity)) (by positivity) (by positivity)
  have H2 := sq_le_sq.mpr h1
  rw [dyadic_identity] at H2
  have hp : 0 < ((2:ℝ)^m * Real.sin y)^2 := sq_pos_of_ne_zero (mul_ne_zero (by positivity) h)
  apply (mul_le_mul_iff_right₀ hp).mp
  convert H2 using 1
  ring

lemma inner_bound (hL : 0 < L) (hx : |x| ≤ L / (2*(2:ℝ)^m)) :
    (1/4:ℝ)^p ≤ raw L m p x := by
  apply pow_le_pow_left₀ (by norm_num) (dyadic_inner m ?_)
  rw [abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^m),
      abs_of_pos Real.pi_pos, abs_of_pos hL]
  calc
    _ ≤ (2:ℝ)^m * (Real.pi * (L / (2*2^m)) / L) := by gcongr
    _ = _ := by field_simp

lemma outer_bound (hL : 0 < L) (h1 : |x| ≤ L/2) (h2 : 8*L ≤ 2*(2:ℝ)^m*|x|) :
    raw L m p x ≤ (1/64:ℝ)^p := by
  have hpi := Real.pi_pos
  let y := Real.pi*x/L
  have hy : |y| ≤ Real.pi / 2 := by
    unfold y
    rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hL]
    calc
      _ ≤ Real.pi * (L/2) / L := by gcongr
      _ = _ := by field_simp
  have h3 : 8 ≤ |(2:ℝ)^m * Real.sin y| := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^m)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hy) (by positivity))
    unfold y
    rw [abs_div, abs_mul, abs_of_pos hpi, abs_of_pos hL]
    calc
      _ ≤ 2*(2:ℝ)^m*|x| / L := (le_div_iff₀ hL).mpr h2
      _ = _ := by field_simp
  have h4 : 64 ≤ ((2:ℝ)^m * Real.sin y)^2 := by
    have H := pow_le_pow_left₀ (by norm_num) h3 2
    rw [sq_abs] at H
    norm_num at H
    exact H
  have h5 : Real.sin ((2:ℝ)^m*y)^2 ≤ 1 := Real.sin_sq_le_one _
  rw [dyadic_identity] at h5
  have hn : 0 ≤ dyadic m y := Finset.prod_nonneg (fun _ _ => sq_nonneg _)
  have h6 := (mul_le_mul_of_nonneg_right h4 hn).trans h5
  exact pow_le_pow_left₀ hn (by linarith only [h6]) p

end BarnardSteinerberger

end

/-! ## Normalization and integrated concentration -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace BarnardSteinerberger
variable {L δ : ℝ} {m p : ℕ}

def total (L : ℝ) (m p : ℕ) := ∫ x in Icc (-L/2) (L/2), raw L m p x

lemma lower_total (hL : 0 < L) (m p : ℕ) :
    L / (2:ℝ)^m * (1/4:ℝ)^p ≤ total L m p := by
  let d := L/(2*(2:ℝ)^m)
  have hd : 0 < d := by unfold d; positivity
  have hd' : d ≤ L/2 := by
    unfold d
    exact div_le_div_of_nonneg_left hL.le (by norm_num)
      (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by norm_num)))
  have sub : Icc (-d) d ⊆ Icc (-L/2) (L/2) := Icc_subset_Icc (by linarith) hd'
  have hi := raw_cont L m p
  have hn := raw_nonneg L m p
  refine le_trans ?_ (setIntegral_mono_set hi.integrableOn_Icc
    (Filter.Eventually.of_forall hn) (Filter.Eventually.of_forall sub))
  have eq : L/(2:ℝ)^m * (1/4:ℝ)^p = ∫ _x in Icc (-d) d, (1/4:ℝ)^p := by
    rw [setIntegral_const, Real.volume_real_Icc, max_eq_left (by linarith), smul_eq_mul]
    unfold d
    ring
  rw [eq]
  apply setIntegral_mono_on (integrable_const _) hi.integrableOn_Icc measurableSet_Icc
  exact fun _ hx => inner_bound hL (abs_le.mpr hx)

lemma tail_bound (hL : 0 < L) (hδ : 0 ≤ δ) (hd : δ ≤ L/2)
    (hD : 8*L ≤ 2*(2:ℝ)^m*δ) :
    total L m p ≤ core (raw L m p) δ + L*(1/64:ℝ)^p := by
  let F := raw L m p
  have hF := raw_cont L m p
  have bound (a b : ℝ) (hab : a ≤ b) (hi : ∀ x ∈ Icc a b, |x| ≤ L/2 ∧ δ ≤ |x|) :
      (∫ x in a..b, F x) ≤ (b-a)*(1/64:ℝ)^p := by
    have H := intervalIntegral.integral_mono_on hab (hF.intervalIntegrable (μ := volume) a b)
      (continuous_const.intervalIntegrable (u := fun _ => (1/64:ℝ)^p) a b)
      (fun x hx => outer_bound hL (hi x hx).1
        (le_trans hD (mul_le_mul_of_nonneg_left (hi x hx).2 (by positivity))))
    rw [intervalIntegral.integral_const, smul_eq_mul] at H
    exact H
  have A := bound (-L/2) (-δ) (by linarith) (by
    intro x hx
    rw [abs_of_nonpos (by linarith [hx.2] : x ≤ 0)]
    constructor <;> linarith [hx.1,hx.2])
  have B := bound δ (L/2) hd (by
    intro x hx
    rw [abs_of_nonneg (by linarith [hx.1] : 0 ≤ x)]
    exact ⟨hx.2,hx.1⟩)
  have h1 := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) (-L/2) (-δ)) (hF.intervalIntegrable _ δ)
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (hF.intervalIntegrable (μ := volume) (-L/2) δ) (hF.intervalIntegrable _ (L/2))
  unfold total core
  rw [← interval_Icc (by linarith), ← interval_Icc (by linarith)]
  unfold F at A B
  linarith [mul_nonneg hδ (by positivity : 0 ≤ (1/64:ℝ)^p)]

lemma tail_relative (hp : 3 ≤ p) (hL : 0 < L)
    (hhigh : (2:ℝ)^m ≤ 8*((2:ℝ)^p)^2) :
    L*(1/64:ℝ)^p ≤ (1/(2:ℝ)^p) * total L m p := by
  let k := (2:ℝ)^p
  have hk : 0 < k := by unfold k; positivity
  have h8 : 8 ≤ k := by
    exact (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp)
  have ha : (1/64:ℝ)^p = 1/k^6 := by
    unfold k
    rw [one_div, inv_pow, one_div, ← pow_mul, mul_comm p 6, pow_mul]
    norm_num
  have hb : (1/4:ℝ)^p = 1/k^2 := by
    unfold k
    rw [one_div, inv_pow, one_div, ← pow_mul, mul_comm p 2, pow_mul]
    norm_num
  change L * _ ≤ (1/k) * total L m p
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lower_total hL m p) (by positivity))
  rw [ha,hb]
  have hD : (2:ℝ)^m ≤ k^3 :=
    hhigh.trans (by rw [pow_succ' k 2];exact mul_le_mul_of_nonneg_right h8 (by positivity : 0 ≤ k^2))
  field_simp
  exact hD

/-- A nonnegative trigonometric kernel and its concentration bound. -/
theorem kernel_generic (hp : 3 ≤ p) (h1 : 1 ≤ L)
    (hlow : 8*L*(2:ℝ)^p ≤ (2:ℝ)^m) (hhigh : (2:ℝ)^m ≤ 8*((2:ℝ)^p)^2) :
    let S := band ((2^m-1)*p)
    ∃ a : ℤ → ℂ, (∀ x, PositiveReal (trig L S a x)) ∧
      (∫ x in Icc (-L/2) (L/2), (trig L S a x).re) = 1 ∧
      1-1/(2:ℝ)^p ≤ core (fun x => (trig L S a x).re) (1/(2*(2:ℝ)^p)) := by
  let k := (2:ℝ)^p
  let S := band ((2^m-1)*p)
  let d := 1/(2*k)
  have hk : 0 < k := by unfold k; positivity
  have hL : 0 < L := by linarith
  have hk' : 1 ≤ k := one_le_pow₀ (by norm_num)
  have hd : d ≤ L/2 := by
    unfold d
    field_simp
    nlinarith
  have Dd : 8*L ≤ 2*(2:ℝ)^m*d := by
    unfold d
    field_simp
    exact hlow
  let M := total L m p
  have hm : 0 < M := lt_of_lt_of_le (by positivity) (lower_total hL m p)
  obtain ⟨a,ha⟩ := (raw_band L m p).scale (↑(1/M))
  have E (x : ℝ) : trig L S a x = ↑((1/M)*raw L m p x) := by
    rw [Complex.ofReal_mul]
    exact ha x
  refine ⟨a, ?_, ?_, ?_⟩
  · intro x
    change PositiveReal (trig L S a x)
    rw [E]
    exact ⟨mul_nonneg (by positivity) (raw_nonneg _ _ _ _),rfl⟩
  · change (∫ x in Icc (-L/2) (L/2), (trig L S a x).re) = 1
    simp_rw [E, Complex.ofReal_re, integral_const_mul]
    change 1 / M * M = 1
    field_simp
  · change 1-1/k ≤ core (fun x => (trig L S a x).re) d
    simp_rw [E, Complex.ofReal_re, core, integral_const_mul]
    have hT : M ≤ core (raw L m p) d + L*(1/64:ℝ)^p :=
      tail_bound hL (by unfold d; positivity) hd Dd
    have hR : L*(1/64:ℝ)^p ≤ (1/k) * M := tail_relative hp hL hhigh
    rw [one_div M, inv_mul_eq_div, le_div_iff₀ hm]
    unfold core at hT
    linarith

theorem kernel_exists (p : ℕ) (hp : 3 ≤ p) :
    let k := (2:ℝ)^p
    let S := band ((2^(2*p+3)-1)*p)
    ∃ a : ℤ → ℂ, (∀ x, PositiveReal (trig k S a x)) ∧
      (∫ x in Icc (-k/2) (k/2), (trig k S a x).re) = 1 ∧
      1-1/k ≤ core (fun x => (trig k S a x).re) (1/(2*k)) := by
  have hD : (2:ℝ)^(2*p+3) = 8*((2:ℝ)^p)^2 := by
    rw [pow_add,mul_comm 2 p,pow_mul]
    ring
  exact kernel_generic hp (one_le_pow₀ (by norm_num)) (by rw [hD]; exact le_of_eq (by ring)) hD.le

end BarnardSteinerberger

end

/-! ## The exact value and the truncation error -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ComplexConjugate Topology

namespace BarnardSteinerberger
variable {c : ℝ} {p : ℕ}

/-- A geometric schedule with a proved worst-case error. -/
def estimate (p : ℕ) : ℝ :=
  program ((2:ℝ)^p) (band ((2^(2*p+3)-1)*p))

/-- The answer as an infimum of finite programs. The set of allowed
circumferences can be restricted to the positive dyadic schedule above. -/
def value : ℝ := sInf {y | ∃ (L : ℚ) (n : ℕ), 2 < L ∧ y = program L (band n)}

lemma zero_attainable : Attainable 0 := by
  let f := (Icc (0:ℝ) 1).indicator (fun _ => (1 : ℝ≥0∞))
  refine ⟨le_rfl, f, measurable_const.indicator measurableSet_Icc, ?_, ?_⟩
  · simp [f, lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
  intro t _
  simp

lemma ratio_bound {u : ℝ} (hu : 0 ≤ u) (hc : 0 ≤ c) (hc' : c ≤ 1/2) :
    c - 5/2*u ≤ (1-u)*(c * (1-u)^2) / (1+u)^2 := by
  apply le_trans (b := c * (1-5*u))
  · nlinarith
  rw [le_div_iff₀ (by positivity)]
  have h : (1-5*u)*(1+u)^2 ≤ (1-u)^3 := by
    linarith [sq_nonneg u, show 0 ≤ u^3 by positivity]
  convert mul_le_mul_of_nonneg_left h hc using 1 <;> ring

/-- Each feasible point yields an actual density meeting this relaxed height. -/
lemma point_lower (hp : 3 ≤ p) {z : ℤ → ℂ}
    (hz : Feasible ((2:ℝ)^p) (band ((2^(2*p+3)-1)*p)) c z) :
    ∃ d, Attainable d ∧ c - 5/2 * (1/2:ℝ)^p ≤ d := by
  let k := (2:ℝ)^p
  let S := band ((2^(2*p+3)-1)*p)
  have hk : 1 < k := one_lt_pow₀ (by norm_num) (by omega)
  have hk0 : 0 < k := by linarith
  have hd : 2*(1/(2*k)) = 1/k := by field_simp
  have hr : 1/k < 1 := (div_lt_one hk0).mpr hk
  obtain ⟨a,ha,hm,hc⟩ := kernel_exists p hp
  have lift := finite_to_density (k := 2^p) (S := S) (c := c) (z := z)
    (a := a) (δ := 1/(2*k)) (by positivity) (zero_band _)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hz)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using ha)
    (by positivity) (by rw [hd]; exact hr)
    (by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hm)
  rw [Nat.cast_pow, Nat.cast_ofNat, hd] at lift
  refine ⟨_,lift,?_⟩
  rw [div_pow, one_pow]
  apply le_trans (ratio_bound (by positivity : 0 ≤ 1/k) hz.1 hz.2.1)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ 1-1/k) hc 2) hz.1)
      (by linarith)) (by positivity)

lemma estimate_upper (hp : 3 ≤ p) {u : ℝ} (hu : u ∈ upperBounds {d | Attainable d}) :
    estimate p ≤ u + 5/2 * (1/2:ℝ)^p := by
  unfold estimate program
  refine csSup_le ⟨0, attainable_feasible zero_attainable _ _⟩ ?_
  rintro a ⟨z,hz⟩
  obtain ⟨d,hd,hle⟩ := point_lower hp hz
  exact sub_le_iff_le_add.mp (hle.trans (hu hd))

lemma value_le_program (L : ℚ) (n : ℕ) (hL : 2 < L) :
    value ≤ program L (band n) := by
  unfold value
  refine csInf_le ?_ ⟨L, n, hL, rfl⟩
  refine ⟨0, ?_⟩
  rintro t ⟨q,m,_,rfl⟩
  exact attainable_le_program zero_attainable _ _

lemma value_le_estimate (hp : 3 ≤ p) : value ≤ estimate p := by
  have h : (2 : ℚ) < 2 ^ p :=
    lt_of_lt_of_le (by norm_num : (2:ℚ) < 2^3) (pow_le_pow_right₀ (by norm_num) hp)
  unfold estimate
  simpa only [Rat.cast_pow, Rat.cast_ofNat] using
    (value_le_program ((2:ℚ)^p) ((2^(2*p+3)-1)*p) h)

lemma error_tends_zero : Tendsto (fun p : ℕ => 5/2 * (1/2:ℝ)^p) atTop (𝓝 0) := by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).const_mul (5/2)

lemma value_lub : IsLUB {c | Attainable c} value := by
  constructor
  · intro c hc
    unfold value
    apply le_csInf
    · exact ⟨_, 3, 0, by norm_num, rfl⟩
    rintro y ⟨q,m,_,rfl⟩
    exact attainable_le_program hc _ _
  intro u hu
  have h : Tendsto (fun p : ℕ => u + 5/2 * (1/2:ℝ)^p) atTop (𝓝 u) := by
    simpa using error_tends_zero.const_add u
  exact ge_of_tendsto h (eventually_atTop.mpr ⟨3, fun _ hp =>
    (value_le_estimate hp).trans (estimate_upper hp hu)⟩)

lemma estimate_tendsto : Tendsto estimate atTop (𝓝 value) := by
  have h : Tendsto (fun p : ℕ => value + 5/2 * (1/2:ℝ)^p) atTop (𝓝 value) := by
    simpa using error_tends_zero.const_add value
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (eventually_atTop.mpr ⟨3, fun _ hp => value_le_estimate hp⟩)
    (eventually_atTop.mpr ⟨3, fun _ hp => estimate_upper hp value_lub.1⟩)

/-- The infimum of the finite Fourier programs is the exact constant.
The dyadic subsequence comes with a certified error at every order p ≥ 3. -/
theorem main :
    IsLUB {c | Attainable c} value ∧
    Tendsto estimate atTop (𝓝 value) ∧
    ∀ p : ℕ, 3 ≤ p → value ≤ estimate p ∧ estimate p ≤ value + 5/2 * (1/2:ℝ)^p :=
  ⟨value_lub, estimate_tendsto, fun _ hp =>
    ⟨value_le_estimate hp, estimate_upper hp value_lub.1⟩⟩

end BarnardSteinerberger

end

/-! ## Extending an isometry between two finite spans -/

noncomputable section
open MeasureTheory Set Module
open scoped ENNReal ComplexConjugate InnerProductSpace ComplexOrder

namespace BarnardSteinerberger
variable {L : ℝ} {n : ℕ} {u : ℤ → ℂ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

def toe (n : ℕ) (u : ℤ → ℂ) : Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of fun i j => u ((j.val : ℤ) - i.val)

lemma toe_gram (h : (toe n u).PosSemidef) :
    ∃ (m : ℕ) (v : Fin (n+1) → EuclideanSpace ℂ (Fin m)),
      ∀ i j, ⟪v i, v j⟫_ℂ = u ((j.val:ℤ) - i.val) := by
  obtain ⟨m,b,he⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp h
  refine ⟨m,fun i => WithLp.toLp 2 (fun k => conj (b k i)),?_⟩
  intro i j
  change _ = (toe n u) i j
  rw [he, Matrix.sum_apply, EuclideanSpace.inner_eq_star_dotProduct]
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro k _
  change conj (b k j) * conj (conj (b k i)) = b k i * conj (b k j)
  rw [starRingEnd_self_apply, mul_comm]

def synthesis {ι : Type} [Fintype ι] (v : ι → V) : (ι → ℂ) →ₗ[ℂ] V where
  toFun a := ∑ i, a i • v i
  map_add' a b := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.smul_sum, mul_smul]

omit [FiniteDimensional ℂ V] in
lemma synthesis_one {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → V) (i : ι) :
    synthesis v (Pi.single i 1) = v i := by
  change (∑ j, (Pi.single i 1 : ι → ℂ) j • v j) = v i
  simp [Pi.single_apply, ite_smul]

/-- Equal Gram matrices give an ambient linear isometry, even if the
families are dependent. -/
lemma move_vectors {ι : Type} [Fintype ι] (v w : ι → V)
    (h : ∀ i j, ⟪v i,v j⟫_ℂ = ⟪w i,w j⟫_ℂ) :
    ∃ T : V →ₗᵢ[ℂ] V, ∀ i, T (v i) = w i := by
  classical
  let A := synthesis v
  let B := synthesis w
  have he (a b : ι → ℂ) : ⟪A a,A b⟫_ℂ = ⟪B a,B b⟫_ℂ := by
    change ⟪∑ i, a i • v i, ∑ j, b j • v j⟫_ℂ =
      ⟪∑ i, a i • w i, ∑ j, b j • w j⟫_ℂ
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, h]
  obtain ⟨R,hR⟩ := A.rangeRestrict.exists_rightInverse_of_surjective A.range_rangeRestrict
  have har (x : A.range) : A (R x) = (x : V) :=
    congrArg Subtype.val (LinearMap.congr_fun hR x)
  let Z := B.comp R
  have innerZ (x y : A.range) : ⟪Z x,Z y⟫_ℂ = ⟪x,y⟫_ℂ := by
    change ⟪B (R x), B (R y)⟫_ℂ = ⟪(x:V),(y:V)⟫_ℂ
    rw [← he, har, har]
  let T := Z.isometryOfInner innerZ
  refine ⟨T.extend, ?_⟩
  intro i
  let a := (Pi.single i 1 : ι → ℂ)
  have va : A a = v i := synthesis_one v i
  have wa : B a = w i := synthesis_one w i
  let x := A.rangeRestrict a
  have H : A (R x - a) = 0 := by
    rw [map_sub, har]
    exact sub_self _
  have K : B (R x - a) = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [← he,H,inner_zero_left]
  rw [← va, ← wa]
  change T.extend (x:V) = _
  rw [T.extend_apply]
  change B (R x) = B a
  simpa only [map_sub, sub_eq_zero] using K

lemma gram_shift (v : Fin (n+1) → V)
    (h : ∀ i j : Fin n, ⟪v i.castSucc,v j.castSucc⟫_ℂ = ⟪v i.succ,v j.succ⟫_ℂ) :
    ∃ T : V →ₗᵢ[ℂ] V, ∀ i : Fin n, T (v i.castSucc) = v i.succ :=
  move_vectors (fun i : Fin n => v i.castSucc) (fun i : Fin n => v i.succ) h

lemma wave_eigenvector (hL : 0 < L) (T : V →ₗᵢ[ℂ] V) [Nontrivial V] :
    ∃ (e : V) (t : ℝ), e ≠ 0 ∧ T e = wave L 1 t • e := by
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue T.toLinearMap
  obtain ⟨e,he⟩ := hc.exists_hasEigenvector
  have hn : e ≠ 0 := he.2
  have he' : T e = c • e := he.apply_eq_smul
  have hnorm := T.norm_map e
  rw [he', norm_smul] at hnorm
  have hc' : ‖c‖ = 1 := (mul_right_cancel₀ (norm_ne_zero_iff.mpr hn)
    (hnorm.trans (one_mul ‖e‖).symm))
  obtain ⟨θ,hθ⟩ := (Complex.norm_eq_one_iff _).mp hc'
  refine ⟨e, θ*L/(2*Real.pi), hn, ?_⟩
  have hpi := Real.pi_pos
  rw [he',wave,show 2*Real.pi*((1:ℤ):ℝ)*(θ*L/(2*Real.pi))/L=θ by
    push_cast; field_simp, hθ]

end BarnardSteinerberger

end

/-! ## A finite trigonometric moment theorem -/

noncomputable section
open MeasureTheory Set Module
open scoped ENNReal ComplexConjugate InnerProductSpace ComplexOrder

namespace BarnardSteinerberger
variable {L : ℝ} {n : ℕ} {u : ℤ → ℂ}
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]

lemma shift_vector (hL : 0 < L) (v : Fin (n+1) → V)
    (h : ∀ i j : Fin n, ⟪v i.castSucc,v j.castSucc⟫_ℂ = ⟪v i.succ,v j.succ⟫_ℂ)
    [Nontrivial V] :
    ∃ (e : V) (w : Fin (n+1) → V) (t a : ℝ), e ≠ 0 ∧ 0 ≤ a ∧
      (∀ i, w i ∈ (ℂ ∙ e)ᗮ) ∧
      ∀ i j, ⟪v i, v j⟫_ℂ =
        (a:ℂ) * wave L ((j.val:ℤ)-i.val) t + ⟪w i,w j⟫_ℂ := by
  obtain ⟨T,hT⟩ := gram_shift v h
  obtain ⟨e,t,he,hTe⟩ := wave_eigenvector hL T
  let W := (ℂ ∙ e)ᗮ
  obtain ⟨y,hy,z,hz,h0⟩ := Submodule.exists_add_mem_mem_orthogonal (K := ℂ ∙ e) (v 0)
  obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp hy
  have ty : T y = wave L 1 t • y := by
    rw [← hb, T.map_smul, hTe, smul_comm]
  let w (i : Fin (n+1)) := v i - wave L i.val t • y
  have step (i : Fin n) : T (w i.castSucc) = w i.succ := by
    unfold w
    rw [map_sub, hT, T.map_smul, ty, smul_smul]
    simp only [Fin.val_castSucc,Fin.val_succ,Nat.cast_add,Nat.cast_one,wave_sum]
  have hw (i : Fin (n+1)) : w i ∈ W := by
    induction i using Fin.induction with
    | zero => simpa [w,h0] using hz
    | succ i ih =>
      rw [← step]
      apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
      have H := T.inner_map_map e (w i.castSucc)
      rw [hTe, inner_smul_left, Submodule.mem_orthogonal_singleton_iff_inner_right.mp ih] at H
      exact (mul_eq_zero.mp H).resolve_left (by simp [wave])
  refine ⟨e,w,t,‖y‖^2,he,sq_nonneg _,hw,?_⟩
  have ho (i : Fin (n+1)) : ⟪y,w i⟫_ℂ = 0 := (Submodule.mem_orthogonal _ _).mp (hw i) y hy
  have hv (i : Fin (n+1)) : v i = wave L i.val t • y + w i := by
    unfold w
    abel
  intro i j
  rw [hv i,hv j,inner_add_left,inner_add_right,inner_add_right,
    inner_smul_left,inner_smul_right,inner_smul_left,inner_smul_right,ho,
    inner_eq_zero_symm.mp (ho i),inner_self_eq_norm_sq_to_K, wave_diff]
  push_cast
  ring!

lemma shifted_measure (hL : 0 < L) (d : ℕ) (hd : finrank ℂ V ≤ d) (v : Fin (n+1) → V)
    (h : ∀ i j : Fin n, ⟪v i.castSucc,v j.castSucc⟫_ℂ = ⟪v i.succ,v j.succ⟫_ℂ) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      ∀ i j, ⟪v i,v j⟫_ℂ = ∫ s, wave L ((j.val:ℤ)-i.val) s ∂μ := by
  induction d generalizing V with
  | zero =>
    have hV : Subsingleton V := finrank_zero_iff.mp (Nat.eq_zero_of_le_zero hd)
    exact ⟨0, inferInstance, fun i j => by simp [Subsingleton.elim (v i) 0]⟩
  | succ d ih =>
    rcases subsingleton_or_nontrivial V with hV | hV
    · exact ⟨0, inferInstance, fun i j => by simp [Subsingleton.elim (v i) 0]⟩
    obtain ⟨e,w,t,a,he,ha,hw,eq⟩ := shift_vector hL v h
    let W := (ℂ ∙ e)ᗮ
    have hr : finrank ℂ W ≤ d := by
      have hdim := (ℂ ∙ e).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton he] at hdim
      unfold W
      omega
    let q (i : Fin (n+1)) : W := ⟨w i,hw i⟩
    have H (i j : Fin n) : ⟪q i.castSucc,q j.castSucc⟫_ℂ = ⟪q i.succ,q j.succ⟫_ℂ := by
      have heq := h i j
      rw [eq,eq] at heq
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub]
        at heq
      exact add_left_cancel heq
    obtain ⟨ν,hν,hN⟩ := ih hr q H
    let σ := ENNReal.ofReal a • Measure.dirac t
    have hσ : IsFiniteMeasure σ := by
      rw [isFiniteMeasure_iff]
      simp [σ,Measure.smul_apply]
    refine ⟨σ+ν,inferInstance,?_⟩
    intro i j
    rw [eq,integral_add_measure (wave_integrable _ _ _) (wave_integrable _ _ _), ← hN]
    unfold σ
    rw [integral_smul_measure, ENNReal.toReal_ofReal ha, integral_dirac, Complex.real_smul]
    rfl

/-- Truncated trigonometric moment representation, including singular matrices. -/
theorem toe_measure (hL : 0 < L) (h : (toe n u).PosSemidef) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      ∀ j ∈ band n, u j = ∫ s, wave L j s ∂μ := by
  obtain ⟨m,v,hv⟩ := toe_gram h
  have H (i j : Fin n) : ⟪v i.castSucc,v j.castSucc⟫_ℂ = ⟪v i.succ,v j.succ⟫_ℂ := by
    rw [hv,hv]
    simp
  obtain ⟨μ,hμ,hM⟩ := shifted_measure hL _ le_rfl v H
  refine ⟨μ,hμ,?_⟩
  intro j hj
  rw [mem_band] at hj
  let s : Fin (n+1) := ⟨(-j).toNat, by omega⟩
  let t : Fin (n+1) := ⟨j.toNat, by omega⟩
  have hst : (t.val:ℤ)-s.val = j := by unfold t s; dsimp; omega
  have he := hM s t
  rwa [hv,hst] at he

end BarnardSteinerberger

end

/-! ## Positivity on polynomials and positive semidefinite matrices -/

noncomputable section
open MeasureTheory Set Module Matrix
open scoped ENNReal ComplexConjugate InnerProductSpace ComplexOrder

namespace BarnardSteinerberger
variable {L c : ℝ} {n : ℕ} {u z a : ℤ → ℂ}

/-- Coefficients of an absolute square of an analytic trigonometric polynomial. -/
def testSq (v : Fin (n+1) → ℂ) (k : ℤ) : ℂ :=
  ∑ i, ∑ j, if k = ((j : Fin (n+1)).val:ℤ)-(i : Fin (n+1)).val then conj (v i)*v j else 0

lemma testSq_eval (v : Fin (n+1) → ℂ) (u : ℤ → ℂ) :
    (∑ k ∈ band n, testSq v k * u k) =
    ∑ i, ∑ j, conj (v i) * v j * u ((j.val:ℤ)-i.val) := by
  simp only [testSq, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hij : (j.val:ℤ)-i.val ∈ band n := by
    rw [mem_band]
    omega
  simp only [ite_mul,zero_mul,Finset.sum_ite_eq',if_pos hij]

lemma testSq_positive (v : Fin (n+1) → ℂ) (L x : ℝ) :
    PositiveReal (trig L (band n) (testSq v) x) := by
  let U := ∑ i, v i * wave L i.val x
  have E : trig L (band n) (testSq v) x = conj U * U := by
    unfold trig U
    rw [testSq_eval v (fun j => wave L j x), map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [wave_diff]
    ring
  rw [E,Complex.conj_mul',← Complex.ofReal_pow]
  exact ⟨sq_nonneg _,rfl⟩

lemma testSq_toe (v : Fin (n+1) → ℂ) (u : ℤ → ℂ) :
    (∑ k ∈ band n, testSq v k * u k) = star v ⬝ᵥ (toe n u) *ᵥ v := by
  rw [testSq_eval]
  unfold Matrix.mulVec dotProduct
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change conj (v i) * v j * u ((j.val:ℤ)-i.val) =
    conj (v i) * (u ((j.val:ℤ)-i.val) * v j)
  ring

lemma tests_imply_psd
    (h : ∀ a : ℤ → ℂ, (∀ x, PositiveReal (trig L (band n) a x)) →
      PositiveReal (∑ j ∈ band n, a j * u j)) : (toe n u).PosSemidef := by
  have hq (v : Fin (n+1) → ℂ) : PositiveReal (star v ⬝ᵥ (toe n u) *ᵥ v) := by
    rw [← testSq_toe]
    exact h _ (testSq_positive _ _)
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [← Matrix.isSymmetric_toEuclideanLin_iff,LinearMap.isSymmetric_iff_inner_map_self_real]
    intro v
    rw [← inner_conj_symm, starRingEnd_self_apply]
    symm
    rw [Complex.conj_eq_iff_im, EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply,
      dotProduct_comm]
    exact (hq v.ofLp).2
  exact fun v => Complex.nonneg_iff.mpr ⟨(hq v).1,(hq v).2.symm⟩

lemma test_real_integral {μ : Measure ℝ} {S : Finset ℤ}
    (h : ∀ x, PositiveReal (trig L S a x)) :
    (∫ x, trig L S a x ∂μ) = ↑(∫ x, (trig L S a x).re ∂μ) := by
  rw [← integral_complex_ofReal]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (h x).coe_re.symm)

lemma psd_implies_tests (hL : 0 < L) (hu : (toe n u).PosSemidef)
    (ha : ∀ x, PositiveReal (trig L (band n) a x)) :
    PositiveReal (∑ j ∈ band n, a j * u j) := by
  obtain ⟨μ,hμ,h⟩ := toe_measure hL hu
  have H : (∑ j ∈ band n, a j * u j) = ∫ x, trig L (band n) a x ∂μ := by
    rw [eval_integral]
    exact Finset.sum_congr rfl fun j hj => congrArg (a j * ·) (h j hj)
  rw [H,test_real_integral ha]
  exact ⟨integral_nonneg (fun x => (ha x).1),rfl⟩

def residual (L c : ℝ) (z : ℤ → ℂ) (j : ℤ) :=
  conj (z j) * z j - (c:ℂ) * ∫ t in Icc (-1 : ℝ) 1, wave L j t

lemma residual_eval (ha : ∀ x, PositiveReal (trig L (band n) a x))
    (z : ℤ → ℂ) (c : ℝ) :
    (∑ j ∈ band n, a j * residual L c z j) =
    (∑ j ∈ band n, a j * (conj (z j) * z j)) -
    ↑(c * ∫ t in Icc (-1 : ℝ) 1, (trig L (band n) a t).re) := by
  rw [Complex.ofReal_mul, ← test_real_integral ha, eval_integral, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun j _ => by unfold residual; ring)

/-- Pointwise equivalence with two positive semidefinite Toeplitz matrices. -/
theorem feasible_iff_psd (hL : 0 < L) :
    Feasible L (band n) c z ↔
      0 ≤ c ∧ c ≤ 1 / 2 ∧ z 0 = 1 ∧
      (toe n z).PosSemidef ∧ (toe n (residual L c z)).PosSemidef := by
  constructor
  · rintro ⟨hc,hu,hz,h⟩
    have H := tests_imply_psd (u := z) (L := L) (n := n) fun a ha => (h a ha).1
    refine ⟨hc,hu,hz,H,tests_imply_psd (L := L) ?_⟩
    intro a ha
    rw [residual_eval ha]
    refine ⟨by simpa only [Complex.sub_re,Complex.ofReal_re,sub_nonneg] using (h a ha).2,?_⟩
    obtain ⟨μ,hμ,hM⟩ := toe_measure hL H
    have hp : IsProbabilityMeasure μ := by
      have h0 := hM 0 (zero_band n)
      simp [hz, Complex.real_smul, Measure.real_def] at h0
      rw [isProbabilityMeasure_iff]
      have h0 : (1:ℝ) = (μ univ).toReal := Complex.ofReal_injective (by simpa using h0)
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ univ), ← h0, ENNReal.ofReal_one]
    have he : (∑ j ∈ band n, a j * (conj (z j) * z j)) =
        ∫ x, trig L (band n) a x ∂differences μ := by
      rw [eval_integral]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [difference_wave,hM j hj]
    rw [he,test_real_integral ha,Complex.sub_im,Complex.ofReal_im,Complex.ofReal_im,sub_zero]
  · rintro ⟨hc,hu,hz,H,G⟩
    refine ⟨hc,hu,hz,?_⟩
    intro a ha
    have h := (psd_implies_tests hL G ha).1
    rw [residual_eval ha,Complex.sub_re,Complex.ofReal_re,sub_nonneg] at h
    exact ⟨psd_implies_tests hL H ha,h⟩

end BarnardSteinerberger

end

/-! ## Writing the constraints as two explicit matrices -/

noncomputable section
open MeasureTheory Set Module Matrix
open scoped ENNReal ComplexConjugate InnerProductSpace ComplexOrder MatrixOrder

namespace BarnardSteinerberger
variable {L c : ℝ} {n : ℕ} {u z a : ℤ → ℂ}

/-- The Fourier coefficients of the length-two interval, with sinc 0 = 1. -/
def box (L : ℝ) (j : ℤ) := 2 * Real.sinc (2 * Real.pi * (j:ℝ) / L)

lemma box_eval (L : ℝ) (j : ℤ) :
    (∫ x in Icc (-1:ℝ) 1, wave L j x) = ↑(box L j) := by
  let r := 2 * Real.pi * (j:ℝ) / L
  have E (x : ℝ) : wave L j x = Complex.exp (↑(r*x) * Complex.I) := by
    unfold r wave
    rw [div_mul_eq_mul_div]
  rw [← interval_Icc (by norm_num)]
  simp_rw [E]
  change _ = ((2 * Real.sinc r : ℝ) : ℂ)
  by_cases hr : r = 0
  · simp [hr, intervalIntegral.integral_const, Complex.real_smul]
    norm_num
  rw [intervalIntegral.integral_comp_mul_left (fun x => Complex.exp (x * Complex.I)) hr,
      mul_neg_one,mul_one,integral_exp_mul_I_eq_sinc,Complex.real_smul]
  push_cast
  field_simp

abbrev Spectrum (n : ℕ) := ↥(band n) → ℂ

def pad (v : Spectrum n) (j : ℤ) : ℂ := if h : j ∈ band n then v ⟨j,h⟩ else 0

def firstMat (v : Spectrum n) := toe n (pad v)
def secondMat (L c : ℝ) (v : Spectrum n) :=
  toe n (fun j => conj (pad v j) * pad v j - (c:ℂ) * ↑(box L j))

def test (L : ℝ) (n : ℕ) (c : ℝ) (v : Spectrum n) : Prop :=
  0 ≤ c ∧ c ≤ 1 / 2 ∧ v ⟨0, zero_band n⟩ = 1 ∧
  (firstMat v).PosSemidef ∧ (secondMat L c v).PosSemidef

/-- This finite optimization uses two (n+1)-by-(n+1) matrices. -/
def matrixProgram (L : ℝ) (n : ℕ) : ℝ :=
  sSup {c | ∃ v, test L n c v}

lemma second_eq (L c : ℝ) (v : Spectrum n) :
    secondMat L c v = toe n (residual L c (pad v)) := by
  ext i j : 1
  simp only [secondMat,toe, Matrix.of_apply, residual,box_eval]

lemma pad_test (hL : 0 < L) (v : Spectrum n) :
    test L n c v ↔ Feasible L (band n) c (pad v) := by
  rw [feasible_iff_psd hL]
  unfold test firstMat
  rw [second_eq]
  simp only [pad, dif_pos (zero_band n)]

lemma feasible_exists_iff_test (hL : 0 < L) :
    (∃ z, Feasible L (band n) c z) ↔ ∃ v, test L n c v := by
  constructor
  · rintro ⟨z,hz⟩
    let v : Spectrum n := fun i => z i.val
    have H (j : ℤ) (hj : j ∈ band n) : pad v j = z j := dif_pos hj
    refine ⟨v, (pad_test hL v).mpr ⟨hz.1,hz.2.1,?_,?_⟩⟩
    · rw [H _ (zero_band _),hz.2.2.1]
    intro a ha
    have E₁ : ∑ j ∈ band n, a j * pad v j = ∑ j ∈ band n, a j * z j :=
      Finset.sum_congr rfl fun j hj => by rw [H j hj]
    have E₂ : (∑ j ∈ band n, a j * (conj (pad v j) * pad v j)) =
        ∑ j ∈ band n, a j * (conj (z j) * z j) :=
      Finset.sum_congr rfl fun j hj => by rw [H j hj]
    rw [E₁,E₂]
    exact hz.2.2.2 a ha
  · rintro ⟨v,hv⟩
    exact ⟨_,(pad_test hL v).mp hv⟩

lemma matrix_eq_program (hL : 0 < L) (n : ℕ) :
    matrixProgram L n = program L (band n) := by
  unfold program matrixProgram
  exact congrArg sSup (Set.ext fun _ => (feasible_exists_iff_test hL).symm)

lemma first_bound (hL : 0 < L) {v : Spectrum n} (hz : v ⟨0, zero_band n⟩ = 1)
    (hv : (firstMat v).PosSemidef) : ‖v‖ ≤ 1 := by
  obtain ⟨μ,hμ,hM⟩ := toe_measure hL hv
  have H := hM 0 (zero_band n)
  rw [pad,dif_pos (zero_band n),hz] at H
  simp [Complex.real_smul] at H
  have hm : μ.real univ = 1 := Complex.ofReal_injective (by simpa using H.symm)
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro j
  have he : v j = ∫ x, wave L j x ∂μ := by simpa [pad,j.property] using hM _ j.property
  rw [he]
  refine le_trans (norm_integral_le_integral_norm _) ?_
  simp [hm]

lemma test_bound (hL : 0 < L) {v : Spectrum n} (hv : test L n c v) : ‖v‖ ≤ 1 :=
  first_bound hL hv.2.2.1 hv.2.2.2.1

end BarnardSteinerberger

end

/-! ## Existence of maxima and a strict upper bound test -/

noncomputable section
open MeasureTheory Set Module Matrix Filter
open scoped ENNReal ComplexConjugate InnerProductSpace ComplexOrder Topology

namespace BarnardSteinerberger
variable {L c : ℝ} {n : ℕ}

lemma psd_closed {X ι : Type} [TopologicalSpace X] [Fintype ι]
    (M : X → Matrix ι ι ℂ) (hc : ∀ i j, Continuous fun x => M x i j) :
    IsClosed {x | (M x).PosSemidef} := by
  simp only [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian, Set.ofPred_and]
  apply IsClosed.inter
  · exact isClosed_eq (continuous_matrix fun i j => (hc j i).star) (continuous_matrix hc)
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro v
  apply isClosed_le continuous_const
  unfold Matrix.mulVec dotProduct
  apply continuous_finsetSum
  intro i _
  exact continuous_const.mul (continuous_finsetSum _ fun j _ => (hc i j).mul continuous_const)

lemma pad_cont (n : ℕ) (j : ℤ) :
    Continuous (fun p : ℝ × Spectrum n => pad p.2 j) := by
  unfold pad
  by_cases h : j ∈ band n
  · simp only [dif_pos h]
    exact (continuous_apply _).comp continuous_snd
  simp only [dif_neg h]
  exact continuous_const

lemma test_closed (L : ℝ) (n : ℕ) :
    IsClosed {p : ℝ × Spectrum n | test L n p.1 p.2} := by
  simp only [test,Set.ofPred_and]
  apply (isClosed_le continuous_const continuous_fst).inter
  apply (isClosed_le continuous_fst continuous_const).inter
  apply (isClosed_eq ((continuous_apply _).comp continuous_snd) continuous_const).inter
  apply IsClosed.inter
  · exact psd_closed _ (fun i j => pad_cont n ((j.val : ℤ) - i.val))
  apply psd_closed
  intro i j
  have H := pad_cont n ((j.val : ℤ) - i.val)
  exact (H.star.mul H).sub ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)

lemma test_compact (hL : 0 < L) (n : ℕ) :
    IsCompact {p : ℝ × Spectrum n | test L n p.1 p.2} := by
  have hbox : IsCompact (Icc (0:ℝ) (1/2)) := isCompact_Icc
  apply (hbox.prod (isCompact_closedBall (0 : Spectrum n) 1)).of_isClosed_subset (test_closed L n)
  intro p hp
  exact ⟨⟨hp.1,hp.2.1⟩,by simpa [Metric.mem_closedBall] using test_bound hL hp⟩

theorem matrix_max (hL : 0 < L) (n : ℕ) :
    IsGreatest {c | ∃ v, test L n c v} (matrixProgram L n) := by
  obtain ⟨v,hv⟩ := (feasible_exists_iff_test (n := n) hL).mp
    (attainable_feasible zero_attainable L (band n))
  obtain ⟨p,hp,hmax⟩ := (test_compact hL n).exists_isMaxOn
    (show {p : ℝ × Spectrum n | test L n p.1 p.2}.Nonempty from ⟨(0,v),hv⟩)
    (continuous_fst.continuousOn)
  have hg : IsGreatest {c | ∃ v, test L n c v} p.1 := by
    refine ⟨⟨p.2,hp⟩,?_⟩
    rintro a ⟨w,hw⟩
    exact hmax (a := (a,w)) hw
  unfold matrixProgram
  rw [hg.csSup_eq]
  exact hg

lemma test_lower {u : ℝ} (hL : 0 < L) {v : Spectrum n} (hv : test L n u v)
    (hc : 0 ≤ c) (hle : c ≤ u) : test L n c v := by
  have H := (pad_test hL v).mp hv
  refine (pad_test hL v).mpr ⟨hc, hle.trans H.2.1, H.2.2.1, ?_⟩
  intro a ha
  have h := H.2.2.2 a ha
  exact ⟨h.1, (mul_le_mul_of_nonneg_right hle (integral_nonneg (fun x => (ha x).1))).trans h.2⟩

/-- Strict exclusion of a single finite test suffices. Attainment of the
optimal value on the real line is not needed. -/
theorem exclusion (hL : 0 < L) (hc : 0 ≤ c) (h : ¬ ∃ v, test L n c v) : value < c := by
  have hupper : value ≤ matrixProgram L n := by
    apply value_lub.2
    intro t ht
    rw [matrix_eq_program hL]
    exact attainable_le_program ht _ _
  by_contra! hle
  obtain ⟨v,hv⟩ := (matrix_max hL n).1
  exact h ⟨v,test_lower hL hv hc (hle.trans hupper)⟩

def exact : ℝ := sInf {y | ∃ (L : ℚ) (n : ℕ), 2 < L ∧ y = matrixProgram L n}

def approx (p : ℕ) := matrixProgram ((2:ℝ)^p) ((2^(2*p+3)-1)*p)

lemma exact_eq : exact = value := by
  unfold exact value
  congr 1
  ext y
  constructor <;> rintro ⟨q,m,hq,rfl⟩
  · exact ⟨q,m,hq,matrix_eq_program (by exact_mod_cast (by linarith : 0 < q)) _⟩
  · exact ⟨q,m,hq,(matrix_eq_program (by exact_mod_cast (by linarith : 0 < q)) _).symm⟩

lemma approx_eq : approx = estimate := by
  funext p
  exact matrix_eq_program (by positivity) _

/-- Exact determination by a sequence of finite matrix problems. -/
theorem matrix_main :
    IsLUB {c | Attainable c} exact ∧
    (∀ L : ℝ, 0 < L → ∀ n : ℕ, IsGreatest {c | ∃ v, test L n c v} (matrixProgram L n)) ∧
    Tendsto approx atTop (𝓝 exact) ∧
    ∀ p : ℕ, 3 ≤ p → exact ≤ approx p ∧ approx p ≤ exact + 5/2 * (1/2:ℝ)^p := by
  rw [exact_eq,approx_eq]
  exact ⟨main.1,fun _ hL => matrix_max hL,main.2⟩

end BarnardSteinerberger

end

/-! ## Algebraic coefficients from a half-angle recursion -/

noncomputable section
open MeasureTheory Set Module Matrix Filter
open scoped ENNReal ComplexConjugate InnerProductSpace ComplexOrder Topology

namespace BarnardSteinerberger
variable {p n : ℕ} {L c : ℝ}

/-- The entries in the new approximation require only arithmetic and
nonnegative square roots. -/
def radical : ℕ → ℝ
  | 0 => -2
  | p+1 => Real.sqrt (2 + radical p)

/-- Consecutive terms of the Chebyshev recurrence, starting with 0 and 1. -/
def recurrence (x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0,1)
  | j+1 => let w := recurrence x j; (w.2, x*w.2-w.1)

def algebraicBox (p : ℕ) (j : ℤ) :=
  if j = 0 then (2:ℝ) else (recurrence (radical p) (2*j.natAbs)).1 / j.natAbs

lemma radical_cos (p : ℕ) :
    radical p = 2 * Real.cos (Real.pi / (2:ℝ)^p) := by
  induction p with
  | zero => simp [radical, Real.cos_pi]
  | succ p ih =>
    let t := Real.pi / (2:ℝ)^(p+1)
    have hpi := Real.pi_pos
    have H : 0 ≤ Real.cos t := by
      apply Real.cos_nonneg_of_mem_Icc
      constructor
      · exact le_trans (by linarith : -(Real.pi / 2) ≤ 0) (by unfold t; positivity)
      exact div_le_div_of_nonneg_left hpi.le (by norm_num)
        (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega : 1 ≤ p+1))
    have ht : Real.pi / (2:ℝ)^p = 2*t := by unfold t; rw [pow_succ]; field_simp
    rw [radical, ih, ht, Real.cos_two_mul,
      show 2 + 2 * (2 * Real.cos t ^ 2 - 1) = (2 * Real.cos t)^2 by ring,
      Real.sqrt_sq (by positivity)]

lemma recurrence_sin (t : ℝ) (j : ℕ) :
    let w := recurrence (2 * Real.cos t) j
    w.1 * Real.sin t = Real.sin ((j:ℝ)*t) ∧
    w.2 * Real.sin t = Real.sin (((j:ℝ)+1)*t) := by
  induction j with
  | zero => simp [recurrence]
  | succ j ih =>
    dsimp only [recurrence] at *
    push_cast
    refine ⟨ih.2,?_⟩
    rw [sub_mul,mul_assoc,ih.1,ih.2]
    have h := Real.sin_add_sin (((j:ℝ)+1+1)*t) ((j:ℝ)*t)
    rw [show (((j:ℝ)+1+1)*t+j*t)/2 = (j+1:ℝ)*t by ring,
        show (((j:ℝ)+1+1)*t-j*t)/2 = t by ring] at h
    linarith

def factor (p : ℕ) := Real.sinc (Real.pi / (2:ℝ)^p)

lemma factor_bounds (hp : 3 ≤ p) :
    1-3/((2:ℝ)^p)^2 ≤ factor p ∧ 0 < factor p ∧ factor p ≤ 1 := by
  let k := (2:ℝ)^p
  have hk : 8 ≤ k := (by norm_num : (8:ℝ) ≤ 2^3).trans
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp)
  have hk0 : 0 < k := by linarith
  have hpi := Real.pi_pos
  have h : 0 < Real.pi / k := by positivity
  have h' : Real.pi / k < Real.pi := (div_lt_iff₀ hk0).mpr
    (lt_mul_of_one_lt_right hpi (by linarith))
  change 1-3/k^2 ≤ Real.sinc (Real.pi/k) ∧ 0 < Real.sinc (Real.pi/k) ∧ Real.sinc (Real.pi/k) ≤ 1
  refine ⟨?_,?_,Real.sinc_le_one _⟩
  · rw [Real.sinc_of_ne_zero h.ne',le_div_iff₀ h]
    apply le_trans _ (Real.sin_ge_sub_cube h.le)
    have H : Real.pi^2 ≤ 18 := by nlinarith [Real.pi_lt_four]
    field_simp
    nlinarith
  · rw [Real.sinc_of_ne_zero h.ne']
    exact div_pos (Real.sin_pos_of_pos_of_lt_pi h h') h

lemma factor_box (p : ℕ) (j : ℤ) (hj : j ≠ 0) :
    factor p * algebraicBox p j = box ((2:ℝ)^p) j := by
  let k := (2:ℝ)^p
  let t := Real.pi / k
  have ht : t ≠ 0 := by unfold t k; positivity
  have hn : (j.natAbs:ℝ) ≠ 0 := by exact_mod_cast (Int.natAbs_ne_zero.mpr hj)
  have e : box k j = 2 * Real.sinc (2*(j.natAbs:ℝ)*t) := by
    have hj' : (j:ℝ) = (j.natAbs:ℝ) ∨ (j:ℝ) = -(j.natAbs:ℝ) := by
      rcases Int.natAbs_eq_iff.mp (rfl : j.natAbs = j.natAbs) with h | h
      · exact Or.inl (by simpa only [Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) h)
      · exact Or.inr (by simpa only [Int.cast_natCast,Int.cast_neg] using congrArg (Int.cast (R := ℝ)) h)
    unfold box
    rcases hj' with eq | eq
    · rw [eq,show 2*Real.pi*(j.natAbs:ℝ)/k = 2*(j.natAbs:ℝ)*t by unfold t;ring]
    rw [eq,show 2*Real.pi*(-(j.natAbs:ℝ))/k = -(2*(j.natAbs:ℝ)*t) by unfold t;ring,
      Real.sinc_neg]
  have h := (recurrence_sin t (2*j.natAbs)).1
  push_cast at h
  change Real.sinc t * algebraicBox p j = box k j
  rw [e,algebraicBox, if_neg hj, radical_cos, Real.sinc_of_ne_zero ht,
    Real.sinc_of_ne_zero (show 2*(j.natAbs:ℝ)*t ≠ 0 by positivity), ← h]
  change Real.sin t / t * ((recurrence (2*Real.cos t) (2*j.natAbs)).1 / j.natAbs) = _
  field_simp

end BarnardSteinerberger

end

/-! ## Comparing the algebraic and Fourier problems -/

noncomputable section
open MeasureTheory Set Module Matrix Filter
open scoped ENNReal ComplexConjugate InnerProductSpace ComplexOrder Topology

namespace BarnardSteinerberger
variable {p n : ℕ} {c : ℝ}

def algebraicMat (p : ℕ) (c : ℝ) (v : Spectrum n) :=
  toe n (fun j => conj (pad v j) * pad v j - (c:ℂ) * ↑(algebraicBox p j))

def algebraicTest (p n : ℕ) (c : ℝ) (v : Spectrum n) : Prop :=
  0 ≤ c ∧ c ≤ 1 / 2 ∧ v ⟨0, zero_band n⟩ = 1 ∧
  (firstMat v).PosSemidef ∧ (algebraicMat p c v).PosSemidef

/-- Conversion at the cost of the same small multiplicative factor for all n. -/
lemma to_algebraic (hp : 3 ≤ p) {v : Spectrum n} (hv : test ((2:ℝ)^p) n c v) :
    algebraicTest p n (factor p * c) v := by
  obtain ⟨-,hf,hle⟩ := factor_bounds hp
  obtain ⟨hc,hu,hz,h₁,h₂⟩ := hv
  refine ⟨mul_nonneg hf.le hc, (mul_le_of_le_one_left hc hle).trans hu,hz,h₁,?_⟩
  have E : algebraicMat p (factor p * c) v =
      secondMat ((2:ℝ)^p) c v + (2*(1-factor p)*c) • 1 := by
    ext i j : 1
    by_cases h : i = j
    · subst j
      simp [algebraicMat,secondMat,toe,algebraicBox,box,Complex.real_smul]
      ring
    have hij : (j.val : ℤ) - i.val ≠ 0 := by omega
    simp [algebraicMat,secondMat,toe,h,← factor_box p _ hij]
    ring
  rw [E]
  exact h₂.add (Matrix.PosSemidef.one.smul (by have := sub_nonneg.mpr hle; positivity))

def damp (r : ℝ) (v : Spectrum n) : Spectrum n :=
  fun i => if i.val = 0 then 1 else (r:ℂ) * v i

lemma damp_pad (r : ℝ) (v : Spectrum n) (j : ℤ) (hj : j ≠ 0) :
    pad (damp r v) j = (r:ℂ) * pad v j := by
  by_cases he : j ∈ band n <;> simp [pad,damp,hj,he]

lemma from_algebraic (hp : 3 ≤ p) {v : Spectrum n} (hv : algebraicTest p n c v) :
    test ((2:ℝ)^p) n c (damp (Real.sqrt (factor p)) v) := by
  obtain ⟨-,hf,hle⟩ := factor_bounds hp
  obtain ⟨hc,hu,hz,h₁,h₂⟩ := hv
  let r := Real.sqrt (factor p)
  have hr : r ^ 2 = factor p := Real.sq_sqrt hf.le
  have hrl : r ≤ 1 := Real.sqrt_le_one.mpr hle
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  refine ⟨hc,hu,by simp [damp],?_,?_⟩
  · have E : firstMat (damp r v) = r • firstMat v + (1-r) • 1 := by
      ext i j : 1
      by_cases h : i = j
      · subst j
        simp [firstMat,toe,pad,zero_band,hz,damp,Complex.real_smul]
      have hij : (j.val : ℤ) - i.val ≠ 0 := by omega
      simp [firstMat,toe,h,damp_pad _ v _ hij,Complex.real_smul]
    rw [show Real.sqrt (factor p) = r by rfl,E]
    exact (h₁.smul hr0).add (Matrix.PosSemidef.one.smul (sub_nonneg.mpr hrl))
  have E : secondMat ((2:ℝ)^p) c (damp r v) =
      factor p • algebraicMat p c v + ((1-factor p)*(1-2*c)) • 1 := by
    ext i j : 1
    by_cases h : i = j
    · subst j
      simp [algebraicMat,secondMat,toe,algebraicBox,box,
        pad,zero_band,hz,damp,Complex.real_smul]
      ring
    have hij : (j.val : ℤ) - i.val ≠ 0 := by omega
    simp [algebraicMat,secondMat,toe,h,← factor_box p _ hij,
      damp_pad _ v _ hij,Complex.real_smul]
    rw [← hr]
    push_cast
    ring
  rw [show Real.sqrt (factor p) = r by rfl,E]
  exact (h₂.smul hf.le).add
    (Matrix.PosSemidef.one.smul (mul_nonneg (sub_nonneg.mpr hle) (by linarith)))

end BarnardSteinerberger

end

/-! ## An absolutely convergent expansion -/

noncomputable section
open MeasureTheory Set Module Matrix Filter
open scoped ENNReal ComplexConjugate InnerProductSpace ComplexOrder Topology

namespace BarnardSteinerberger
variable {p n : ℕ} {c : ℝ}

def degree (p : ℕ) := (2^(2*p+3)-1)*p

/-- All input data for this maximum are real algebraic. -/
def term (p : ℕ) : ℝ := sSup {c | ∃ v, algebraicTest p (degree p) c v}

lemma algebraic_compact (p n : ℕ) :
    IsCompact {x : ℝ × Spectrum n | algebraicTest p n x.1 x.2} := by
  have hbox : IsCompact (Icc (0:ℝ) (1/2)) := isCompact_Icc
  apply (hbox.prod (isCompact_closedBall (0 : Spectrum n) 1)).of_isClosed_subset
  · simp only [algebraicTest,Set.ofPred_and]
    apply (isClosed_le continuous_const continuous_fst).inter
    apply (isClosed_le continuous_fst continuous_const).inter
    apply (isClosed_eq ((continuous_apply _).comp continuous_snd) continuous_const).inter
    apply IsClosed.inter
    · exact psd_closed _ (fun i j => pad_cont n ((j.val : ℤ) - i.val))
    apply psd_closed
    intro i j
    have H := pad_cont n ((j.val : ℤ) - i.val)
    exact (H.star.mul H).sub ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const)
  intro x hx
  have h := first_bound (show (0:ℝ) < 1 by norm_num) hx.2.2.1 hx.2.2.2.1
  exact ⟨⟨hx.1,hx.2.1⟩,by simpa [Metric.mem_closedBall] using h⟩

theorem term_max (hp : 3 ≤ p) :
    IsGreatest {c | ∃ v, algebraicTest p (degree p) c v} (term p) := by
  obtain ⟨v,hv⟩ := (matrix_max (show (0:ℝ) < 2^p by positivity) (degree p)).1
  obtain ⟨x,hx,hmax⟩ := (algebraic_compact p (degree p)).exists_isMaxOn
    (show {x : ℝ × Spectrum (degree p) | algebraicTest p (degree p) x.1 x.2}.Nonempty from
       ⟨(_,v),to_algebraic hp hv⟩) (continuous_fst.continuousOn)
  have hg : IsGreatest {c | ∃ v, algebraicTest p (degree p) c v} x.1 := by
    refine ⟨⟨x.2,hx⟩,?_⟩
    rintro a ⟨w,hw⟩
    exact hmax (a := (a,w)) hw
  unfold term
  rw [hg.csSup_eq]
  exact hg

lemma term_comparison (hp : 3 ≤ p) :
    factor p * approx p ≤ term p ∧ term p ≤ approx p := by
  have h := matrix_max (show (0:ℝ) < 2^p by positivity) (degree p)
  obtain ⟨v,hv⟩ := h.1
  obtain ⟨w,hw⟩ := (term_max hp).1
  exact ⟨(term_max hp).2 ⟨v,to_algebraic hp hv⟩, h.2 ⟨_,from_algebraic hp hw⟩⟩

theorem enclose (hp : 3 ≤ p) :
    term p - 5/2 * (1/2:ℝ)^p ≤ value ∧ value ≤ term p + 3/2 * ((1/2:ℝ)^p)^2 := by
  have e := matrix_main.2.2.2 p hp
  rw [exact_eq] at e
  have h := term_comparison hp
  refine ⟨by linarith [h.2,e.2],?_⟩
  have hm : ∃ v, test ((2:ℝ)^p) (degree p) (approx p) v :=
    (matrix_max (by positivity) _).1
  obtain ⟨v,hv⟩ := hm
  have b : 1-3*((1/2:ℝ)^p)^2 ≤ factor p := by
    rw [div_pow,one_pow,div_pow, one_pow,← mul_div_assoc,mul_one]
    exact (factor_bounds hp).1
  have a := mul_le_mul_of_nonneg_right b hv.1
  have t := mul_le_mul_of_nonneg_left hv.2.1 (sq_nonneg ((1/2:ℝ)^p))
  linarith [h.1,e.1]

lemma term_error (hp : 3 ≤ p) :
    |term p - value| ≤ 5/2 * (1/2:ℝ)^p := by
  have hi := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := p)
  have lo : 0 ≤ (1/2:ℝ)^p := by positivity
  obtain ⟨a,b⟩ := enclose hp
  rw [abs_le]
  exact ⟨by nlinarith [mul_le_of_le_one_left lo hi], by linarith⟩

theorem term_tendsto : Tendsto term atTop (𝓝 value) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_atTop.mpr ⟨3, fun _ hp => by simpa [Real.norm_eq_abs] using term_error hp⟩)
    error_tends_zero

def increment (i : ℕ) := term (i+4) - term (i+3)

lemma increment_summable : Summable (fun i => ‖increment i‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    _ ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left 5)
  intro i
  have e := term_error (show 3 ≤ i+3 by omega)
  have e' := term_error (show 3 ≤ i+4 by omega)
  rw [pow_add, abs_le] at e e'
  rw [Real.norm_eq_abs,increment,abs_le]
  constructor <;> linarith [show 0 ≤ (1/2:ℝ)^i by positivity]

/-- A series of finite algebraic optimization problems. -/
def series : ℝ := term 3 + ∑' i : ℕ, increment i

theorem series_eq : series = value := by
  have H : HasSum increment (value - term 3) := by
    rw [(summable_norm_iff.mp increment_summable).hasSum_iff_tendsto_nat]
    have E (m : ℕ) : ∑ i ∈ Finset.range m, increment i = term (m+3)-term 3 :=
      Finset.sum_range_sub (fun n => term (n+3)) m
    simp_rw [E]
    exact (term_tendsto.comp (tendsto_add_atTop_nat 3)).sub_const _
  rw [series,H.tsum_eq]
  ring

/-- Exact value, absolute convergence and a usable stopping rule.
The truncation after m differences equals term (m+3). -/
theorem algebraic_main :
    IsLUB {c | Attainable c} series ∧
    Summable (fun i => ‖increment i‖) ∧
    ∀ p : ℕ, 3 ≤ p →
      IsGreatest {c | ∃ v, algebraicTest p (degree p) c v} (term p) ∧
      term p - 5/2 * (1/2:ℝ)^p ≤ series ∧ series ≤ term p + 3/2 * ((1/2:ℝ)^p)^2 := by
  rw [series_eq]
  exact ⟨value_lub,increment_summable,fun _ hp => ⟨term_max hp,enclose hp⟩⟩

end BarnardSteinerberger

end

/-! ## Existence of a minimizing lag -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace BarnardSteinerberger
variable {f g : ℝ → ℝ≥0∞}

/-- Extended values are needed, for example when f is in L¹ but not L². -/
def corr (f : ℝ → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ := ∫⁻ x, f x * f (x+t)

lemma corr_congr (h : f =ᵐ[volume] g) : corr f = corr g := by
  ext t : 1
  apply lintegral_congr_ae
  filter_upwards [h, (measurePreserving_add_right volume t).quasiMeasurePreserving.ae h]
    with x hx hx'
  exact congrArg₂ (· * ·) hx hx'

lemma corr_even (f : ℝ → ℝ≥0∞) (t : ℝ) : corr f (-t) = corr f t := by
  unfold corr
  rw [← lintegral_add_right_eq_self (fun x => f x * f (x + -t)) t]
  simp [mul_comm]

lemma corr_abs (f : ℝ → ℝ≥0∞) (t : ℝ) : corr f |t| = corr f t := by
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
  rw [abs_of_nonpos h,corr_even]

lemma corr_continuous {u : ℝ → ℝ} (hu : MemLp u 2 volume) (h₀ : ∀ x, 0 ≤ u x) :
    Continuous (corr (fun x => ENNReal.ofReal (u x))) := by
  let F := hu.toLp u
  let T (t : ℝ) : C(ℝ,ℝ) := ⟨fun x => x+t, continuous_id.add continuous_const⟩
  have ht : Continuous T :=
    ContinuousMap.continuous_of_continuous_uncurry T (continuous_snd.add continuous_fst)
  have hm (t : ℝ) : MeasurePreserving (T t) volume volume :=
    measurePreserving_add_right volume t
  let G (t : ℝ) := Lp.compMeasurePreserving (T t) (hm t) F
  have hg : Continuous G :=
    (continuous_const (y := F)).compMeasurePreservingLp ht hm (by norm_num)
  have he : corr (fun x => ENNReal.ofReal (u x)) =
      (fun t => ENNReal.ofReal ⟪F,G t⟫_ℝ) := by
    funext t
    have e₁ : ⇑F =ᵐ[volume] u := hu.coeFn_toLp
    have e₂ : ⇑(G t) =ᵐ[volume] fun x => u (x+t) :=
      (Lp.coeFn_compMeasurePreserving F (hm t)).trans ((hm t).quasiMeasurePreserving.ae e₁)
    rw [L2.inner_def, ofReal_integral_eq_lintegral_ofReal (L2.integrable_inner F (G t))]
    · apply lintegral_congr_ae
      filter_upwards [e₁,e₂] with x hx hx'
      simp only [hx,hx',Real.inner_apply,ENNReal.ofReal_mul (h₀ _)]
    filter_upwards [e₁,e₂] with x hx hx'
    simp only [Pi.zero_apply,hx,hx',Real.inner_apply]
    exact mul_nonneg (h₀ _) (h₀ _)
  rw [he]
  exact ENNReal.continuous_ofReal.comp (continuous_const.inner hg)

def clipped (f : ℝ → ℝ≥0∞) (n : ℕ) (x : ℝ) : ℝ≥0∞ := min (f x) n

lemma corr_clip (hf : Measurable f) (hn : (∫⁻ x, f x) ≠ ∞) (n : ℕ) :
    Continuous (corr (clipped f n)) := by
  let u (x : ℝ) := (clipped f n x).toReal
  have hm : Measurable (clipped f n) := hf.min measurable_const
  have hu : Measurable u := hm.ennreal_toReal
  have h₀ (x : ℝ) : 0 ≤ u x := ENNReal.toReal_nonneg
  have hv : (∫⁻ x, clipped f n x) ≠ ∞ :=
    ne_top_of_le_ne_top hn (lintegral_mono fun _ => min_le_left _ _)
  have hi : Integrable u volume := integrable_toReal_of_lintegral_ne_top hm.aemeasurable hv
  have h₂ : MemLp u 2 volume := by
    rw [memLp_two_iff_integrable_sq hu.aestronglyMeasurable]
    apply (hi.const_mul (n:ℝ)).mono' (hu.pow_const 2).aestronglyMeasurable
    filter_upwards with x
    have hl : u x ≤ n := by
      simpa only [ENNReal.toReal_natCast] using
        (ENNReal.toReal_mono (ENNReal.natCast_ne_top n)
          (show clipped f n x ≤ n from min_le_right _ _))
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq]
    exact mul_le_mul_of_nonneg_right hl (h₀ x)
  have E : clipped f n = (fun x => ENNReal.ofReal (u x)) := by
    funext x
    exact (ENNReal.ofReal_toReal
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_right _ _))).symm
  rw [E]
  exact corr_continuous h₂ h₀

lemma corr_lsc (hf : Measurable f) (hn : (∫⁻ x, f x) ≠ ∞) :
    LowerSemicontinuous (corr f) := by
  have E : corr f = fun t => ⨆ n, corr (clipped f n) t := by
    funext t
    let u (n : ℕ) (x : ℝ) := clipped f n x * clipped f n (x+t)
    have hm (n : ℕ) : Measurable (u n) :=
      (hf.min measurable_const).mul ((hf.comp (measurable_id.add_const t)).min measurable_const)
    have hmono : Monotone u := by
      intro i j hij x
      have h : (i:ℝ≥0∞) ≤ j := by exact_mod_cast hij
      exact mul_le_mul' (min_le_min_left _ h) (min_le_min_left _ h)
    change corr f t = ⨆ n, ∫⁻ x, u n x
    rw [← lintegral_iSup hm hmono]
    apply lintegral_congr_ae
    have ht := ae_lt_top hf hn
    filter_upwards [ht, (measurePreserving_add_right volume t).quasiMeasurePreserving.ae ht]
      with x hx hy
    obtain ⟨n,h⟩ := ENNReal.exists_nat_gt (show max (f x) (f (x+t)) ≠ ∞ from
      (max_lt hx hy).ne)
    refine le_antisymm ?_ (iSup_le fun i => mul_le_mul' (min_le_left _ _) (min_le_left _ _))
    apply le_iSup_of_le n
    simp [u,clipped,min_eq_left (max_lt_iff.mp h).1.le,min_eq_left (max_lt_iff.mp h).2.le]
  rw [E]
  exact lowerSemicontinuous_iSup fun n => (corr_clip hf hn n).lowerSemicontinuous

/-- Attainment of the minimum, even without an L² assumption. -/
theorem corr_minimum (hf : Measurable f) (hn : (∫⁻ x, f x) ≠ ∞) :
    ∃ t ∈ Icc (0:ℝ) 1, IsMinOn (corr f) (Icc 0 1) t :=
  LowerSemicontinuousOn.exists_isMinOn ⟨0,left_mem_Icc.mpr zero_le_one⟩
    isCompact_Icc ((corr_lsc hf hn).lowerSemicontinuousOn _)

end BarnardSteinerberger

end

/-! ## The sharp inequality for all nonnegative integrable real functions -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace BarnardSteinerberger
variable {f : ℝ → ℝ≥0∞}

/-- The original inequality. The minimum over 0 ≤ t ≤ 1 is attained and
finite. Other individual values of the autocorrelation may be infinite. -/
def Inequality (C : ℝ) : Prop :=
  ∀ u : ℝ → ℝ, Integrable u volume → (∀ᵐ x, 0 ≤ u x) →
    ∃ t ∈ Icc (0:ℝ) 1,
      IsMinOn (corr (fun x => ENNReal.ofReal (u x))) (Icc 0 1) t ∧
      corr (fun x => ENNReal.ofReal (u x)) t ≠ ∞ ∧
      (corr (fun x => ENNReal.ofReal (u x)) t).toReal ≤ C * (∫ x, u x)^2

lemma normalized_bound (hf : Measurable f) (hn : (∫⁻ x, f x) = 1) {t : ℝ}
    (ht : IsMinOn (corr f) (Icc 0 1) t) : corr f t ≤ ENNReal.ofReal value := by
  by_contra! h
  obtain ⟨r,hr,h₁,h₂⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have ha : Attainable r := by
    refine ⟨hr,f,hf,hn,?_⟩
    intro x hx
    have H := isMinOn_iff.mp ht |x| ⟨abs_nonneg _,hx⟩
    rw [corr_abs] at H
    exact h₂.le.trans H
  exact h₁.not_ge (ENNReal.ofReal_le_ofReal (value_lub.1 ha))

lemma scaled_bound (hf : Measurable f) (hn : (∫⁻ x, f x) ≠ ∞) {t : ℝ}
    (ht : IsMinOn (corr f) (Icc 0 1) t) :
    corr f t ≤ ENNReal.ofReal value * (∫⁻ x, f x)^2 := by
  by_cases h : (∫⁻ x, f x) = 0
  · rw [corr_congr ((lintegral_eq_zero_iff hf).mp h)]
    simp [corr]
  let a := ∫⁻ x, f x
  let g (x : ℝ) := a⁻¹ * f x
  have he (y : ℝ) : corr g y = (a^2)⁻¹ * corr f y := by
    unfold corr g
    rw [ENNReal.inv_pow,sq]
    rw [← lintegral_const_mul (f := fun x => f x * f (x+y)) _ (by fun_prop)]
    apply lintegral_congr
    intro x
    change a⁻¹*f x*(a⁻¹*f (x+y)) = a⁻¹*a⁻¹*(f x*f (x+y))
    ac_rfl
  have hm : IsMinOn (corr g) (Icc 0 1) t := by
    rw [isMinOn_iff]
    intro x hx
    rw [he,he]
    exact mul_le_mul' le_rfl (isMinOn_iff.mp ht x hx)
  have hg : (∫⁻ x, g x) = 1 := by
    unfold g
    rw [lintegral_const_mul _ hf]
    exact ENNReal.inv_mul_cancel h hn
  have hu := normalized_bound (f := g) (measurable_const.mul hf) hg hm
  rw [he] at hu
  have hmul := mul_le_mul' (le_refl (a^2)) hu
  rw [ENNReal.mul_inv_cancel_left (ENNReal.pow_ne_zero h _) (ENNReal.pow_ne_top hn),
    mul_comm] at hmul
  exact hmul

lemma valid : Inequality value := by
  intro u hu h₀
  let f (x : ℝ) := ENNReal.ofReal (u x)
  have hf : AEMeasurable f volume := hu.aemeasurable.ennreal_ofReal
  let g := hf.mk f
  have hg : Measurable g := hf.measurable_mk
  have hv : 0 ≤ value := value_lub.1 zero_attainable
  have hI : 0 ≤ ∫ x, u x := integral_nonneg_of_ae h₀
  have he : (∫⁻ x, g x) = ENNReal.ofReal (∫ x, u x) :=
    (lintegral_congr_ae hf.ae_eq_mk.symm).trans
      (ofReal_integral_eq_lintegral_ofReal hu h₀).symm
  have hn : (∫⁻ x, g x) ≠ ∞ := by rw [he]; exact ENNReal.ofReal_ne_top
  obtain ⟨t,ht,hm⟩ := corr_minimum hg hn
  have hb := scaled_bound hg hn hm
  rw [he,← ENNReal.ofReal_pow hI,← ENNReal.ofReal_mul hv] at hb
  refine ⟨t,ht,?_⟩
  rw [corr_congr hf.ae_eq_mk]
  exact ⟨hm,ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb,
    ENNReal.toReal_le_of_le_ofReal (by positivity) hb⟩

lemma optimal {C : ℝ} (hC : Inequality C) : value ≤ C := by
  apply value_lub.2
  rintro c ⟨hc,f,hf,hn,ha⟩
  have hfin : (∫⁻ x, f x) ≠ ∞ := by simp [hn]
  have hlt := ae_lt_top hf hfin
  have hi := integrable_toReal_of_lintegral_ne_top hf.aemeasurable hfin
  obtain ⟨t,ht,_,htop,hb⟩ := hC _ hi (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  have he : (fun x => ENNReal.ofReal (f x).toReal) =ᵐ[volume] f := by
    filter_upwards [hlt] with x hx
    exact ENNReal.ofReal_toReal hx.ne
  rw [corr_congr he] at htop hb
  rw [integral_toReal hf.aemeasurable hlt,hn,ENNReal.toReal_one,one_pow,mul_one] at hb
  exact (ENNReal.ofReal_le_iff_le_toReal htop |>.mp
    (ha t (by rw [abs_of_nonneg ht.1]; exact ht.2))).trans hb

/-- The absolutely convergent series gives the smallest constant in the
original real-line problem with arbitrary nonnegative L¹ functions. -/
theorem sharp_constant : IsLeast {C | Inequality C} series := by
  rw [series_eq]
  exact ⟨valid, fun _ h => optimal h⟩

end BarnardSteinerberger

end

/-! ## Exact sampling identities -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal ComplexConjugate

namespace BarnardSteinerberger
variable {d n N : ℕ}

lemma grid_orthogonal (hd : 0 < d) (hn : 0 < n) {j : ℤ} (hj : |j| < (d:ℤ)*n)
    (u : ℝ) :
    (∑ i ∈ Finset.range (d*n), wave d j (u+i/(n:ℝ))) =
      if j = 0 then (d:ℂ)*n else 0 := by
  by_cases h : j = 0
  · simp [h]
  rw [if_neg h]
  let z := wave d j (1/(n:ℝ))
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have H (i : ℕ) : wave d j (i/(n:ℝ)) = z^i := by
    unfold z wave
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hz : z ≠ 1 := by
    intro he
    obtain ⟨k,hk⟩ := Complex.exp_eq_one_iff.mp he
    have Hk : ↑(2*Real.pi*(j:ℝ)*(1/(n:ℝ))/d) = ((k:ℤ):ℂ) * (2 * ↑Real.pi) := by
      exact mul_right_cancel₀ Complex.I_ne_zero (hk.trans (mul_assoc _ _ _).symm)
    have h' : (j:ℝ) = d*(n:ℝ)*(k:ℝ) := by
      have hh : 2*Real.pi*(j:ℝ)*(1/(n:ℝ))/d = (k:ℝ) * (2 * Real.pi) := by
        apply Complex.ofReal_injective
        simpa using Hk
      have := Real.pi_pos
      field_simp at hh
      linarith
    have E : j = (d:ℤ)*n*k := by exact_mod_cast h'
    exact h (Int.eq_zero_of_abs_lt_dvd ⟨k,E⟩ hj)
  have he : z^(d*n) = 1 := by
    rw [← H, Nat.cast_mul,mul_div_cancel_right₀ _ hn'.ne']
    simpa [wave] using wave_periodic hd' j 0
  simp_rw [wave_add,H,← Finset.mul_sum,geom_sum_eq hz,he,sub_self,zero_div,mul_zero]

lemma grid_mean (hd : 0 < d) (hn : 0 < n) (hN : N < d*n)
    {f : ℝ → ℝ} (hf : InBand d N (fun x => (f x:ℂ))) (u : ℝ) :
    (∑ i ∈ Finset.range (d*n), f (u+i/(n:ℝ))) = (∫ x in Icc u (u+d), f x) * n := by
  obtain ⟨a,ha⟩ := hf
  have E (j : ℤ) (hj : j ∈ band N) :
      ∑ i ∈ Finset.range (d*n), a j * wave d j (u+i/(n:ℝ)) =
        if j=0 then a j * (d*n:ℂ) else 0 := by
    have hb : |j| < (d:ℤ)*n := (abs_le.mpr (mem_band.mp hj)).trans_lt (by exact_mod_cast hN)
    rw [← Finset.mul_sum,grid_orthogonal hd hn hb]
    split <;> simp
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_mul,← integral_complex_ofReal,Complex.ofReal_natCast]
  simp_rw [← ha]
  rw [trig_mean (by positivity) (zero_band N)]
  simp only [trig]
  rw [Finset.sum_comm,Finset.sum_congr rfl E]
  simp [mul_assoc]

lemma grid_corr (hd : 0 < d) (hn : 0 < n) (hN : N+N < d*n)
    {f : ℝ → ℝ} (hf : InBand d N (fun x => (f x:ℂ))) (u : ℝ) (j : ℕ) :
    let a (i : ℕ) := f (u+i/(n:ℝ)) / n
    ∑ i ∈ Finset.range (d*n), a i * a (i+j) =
      (∫ x in Icc u (u+d), f x * f (x+j/(n:ℝ))) / n := by
  have H : InBand d N (fun x => (f (x+j/(n:ℝ)):ℂ)) := by
    obtain ⟨a,h⟩ := hf
    exact ⟨_,fun x => (shift_trig _ _ a _ x).trans (h _)⟩
  have h : InBand d (N+N) (fun x => ((f x * f (x+j/(n:ℝ)) : ℝ):ℂ)) := by
    simp only [Complex.ofReal_mul]
    exact hf.mul H
  dsimp only
  simp_rw [Nat.cast_add,add_div,← add_assoc,div_mul_div_comm,← Finset.sum_div]
  rw [grid_mean hd hn hN h u]
  field_simp
  simp [mul_comm]

end BarnardSteinerberger

end

/-! ## Interpolation of a finite array on the real line -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace BarnardSteinerberger
variable {M l : ℕ} {a : ℕ → ℝ} {c : ℝ}

/-- The array is extended by zero on the right. -/
def dotLag (M : ℕ) (a : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ Finset.range M, a i * a (i+j)

def tile (i : ℕ) (b : ℝ) := (Ico (i:ℝ) (i+1)).indicator (fun _ => ENNReal.ofReal b)

def stairs (M : ℕ) (a : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ Finset.range M, tile i (a i) x

lemma tile_meas (i : ℕ) (b : ℝ) : Measurable (tile i b) :=
  measurable_const.indicator measurableSet_Ico

lemma stairs_meas (M : ℕ) (a : ℕ → ℝ) : Measurable (stairs M a) :=
  Finset.measurable_fun_sum _ fun _ _ => tile_meas _ _

lemma stairs_mass (M : ℕ) (ha : ∀ i, 0 ≤ a i) :
    (∫⁻ x, stairs M a x) = ENNReal.ofReal (∑ i ∈ Finset.range M, a i) := by
  unfold stairs
  rw [lintegral_finsetSum _ (fun i _ => tile_meas i _),
      ENNReal.ofReal_sum_of_nonneg (fun i _ => ha i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [tile, lintegral_indicator_const measurableSet_Ico,Real.volume_Ico]
  simp

lemma stairs_high (hz : ∀ i, M ≤ i → a i = 0)
    (i : ℕ) {x : ℝ} (hx : x ∈ Ico (i:ℝ) (i+1)) :
    ENNReal.ofReal (a i) ≤ stairs M a x := by
  by_cases h : i < M
  · have hh : tile i (a i) x = ENNReal.ofReal (a i) := indicator_of_mem hx _
    rw [← hh]
    exact Finset.single_le_sum (f := fun j => tile j (a j) x)
      (fun _ _ => bot_le) (Finset.mem_range.mpr h)
  simp [hz i (Nat.le_of_not_lt h)]

lemma dotLag_blend (ha : ∀ i, 0 ≤ a i) (hz : ∀ i, M ≤ i → a i = 0)
    (i j : ℕ) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) :
    ENNReal.ofReal (a i * a (i+j) * (1-y) + a i * a (i+(j+1)) * y) ≤
      ∫⁻ x, tile i (a i) x * stairs M a (x+(j+y)) := by
  let u := Ico (i:ℝ) (i+1-y)
  let v := Ico (i+1-y:ℝ) (i+1)
  have he : ENNReal.ofReal (a i * a (i+j) * (1-y) + a i * a (i+(j+1)) * y) =
      ∫⁻ x, u.indicator (fun _ => ENNReal.ofReal (a i * a (i+j))) x +
        v.indicator (fun _ => ENNReal.ofReal (a i * a (i+(j+1)))) x := by
    have hu : MeasurableSet u := measurableSet_Ico
    have hv : MeasurableSet v := measurableSet_Ico
    rw [lintegral_add_left (measurable_const.indicator hu) _,
      lintegral_indicator_const hu,lintegral_indicator_const hv,
      ENNReal.ofReal_add (mul_nonneg (mul_nonneg (ha _) (ha _)) (sub_nonneg.mpr hy'))
        (mul_nonneg (mul_nonneg (ha _) (ha _)) hy),
      ENNReal.ofReal_mul (mul_nonneg (ha i) (ha (i+j))),
      ENNReal.ofReal_mul (mul_nonneg (ha i) (ha (i+(j+1))))]
    unfold u v
    rw [Real.volume_Ico,Real.volume_Ico,show (i:ℝ)+1-y-i=1-y by ring,
      show (i:ℝ)+1-(i+1-y)=y by ring]
  rw [he]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases hx : x ∈ u
  · have hi : x ∈ Ico (i:ℝ) (i+1) := ⟨hx.1,by linarith [hx.2]⟩
    have hv : x ∉ v := fun h => hx.2.not_ge h.1
    rw [indicator_of_mem hx,indicator_of_notMem hv,add_zero,tile,indicator_of_mem hi,
      ENNReal.ofReal_mul (ha i)]
    apply mul_le_mul' le_rfl
    apply stairs_high hz
    simp only [mem_Ico, Nat.cast_add]
    constructor <;> linarith [hx.1,hx.2]
  rw [indicator_of_notMem hx,zero_add]
  by_cases hv : x ∈ v
  · have hi : x ∈ Ico (i:ℝ) (i+1) := ⟨by linarith [hv.1],hv.2⟩
    rw [indicator_of_mem hv,tile,indicator_of_mem hi,ENNReal.ofReal_mul (ha i)]
    apply mul_le_mul' le_rfl
    apply stairs_high hz
    simp only [mem_Ico, Nat.cast_add,Nat.cast_one]
    constructor <;> linarith [hv.1,hv.2]
  rw [indicator_of_notMem hv]
  exact bot_le

lemma stairs_corr (ha : ∀ i, 0 ≤ a i) (hz : ∀ i, M ≤ i → a i = 0)
    (h : ∀ j ≤ l, c ≤ dotLag M a j) {t : ℝ} (ht : |t| ≤ l) :
    ENNReal.ofReal c ≤ corr (stairs M a) t := by
  rw [← corr_abs]
  let j := ⌊|t|⌋₊
  let y := |t| - j
  have hj : j ≤ l := Nat.floor_le_of_le ht
  have hy : 0 ≤ y := sub_nonneg.mpr (Nat.floor_le (abs_nonneg _))
  have hy' : y ≤ 1 := by unfold y j; linarith [Nat.lt_floor_add_one |t|]
  have hc : c ≤ dotLag M a j * (1-y) + dotLag M a (j+1) * y := by
    rcases eq_or_lt_of_le hj with he|hl
    · have he' : y = 0 := by
        apply le_antisymm _ hy
        unfold y
        rw [he]
        exact sub_nonpos.mpr ht
      simpa [he'] using h j hj
    nlinarith [mul_le_mul_of_nonneg_right (h j hj) (sub_nonneg.mpr hy'),
               mul_le_mul_of_nonneg_right (h (j+1) hl) hy]
  refine (ENNReal.ofReal_le_ofReal hc).trans ?_
  unfold dotLag
  rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,ENNReal.ofReal_sum_of_nonneg]
  · unfold corr
    rw [show |t| = j + y by unfold y; ring]
    have hi (i : ℕ) : Measurable (fun x => tile i (a i) x * stairs M a (x+(j+y))) :=
      (tile_meas _ _).mul ((stairs_meas _ _).comp (measurable_id.add_const _))
    have he (x : ℝ) :
        stairs M a x * stairs M a (x+(j+y)) =
        ∑ i ∈ Finset.range M, tile i (a i) x * stairs M a (x+(j+y)) :=
      Finset.sum_mul _ _ _
    simp_rw [he]
    rw [lintegral_finsetSum _ (fun i _ => hi i)]
    exact Finset.sum_le_sum fun i _ => dotLag_blend ha hz i j hy hy'
  exact fun i _ => add_nonneg
    (mul_nonneg (mul_nonneg (ha _) (ha _)) (sub_nonneg.mpr hy'))
    (mul_nonneg (mul_nonneg (ha _) (ha _)) hy)

end BarnardSteinerberger

end

/-! ## A quadratic program with rational data -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace BarnardSteinerberger
variable {M l : ℕ} {a : ℕ → ℝ} {c : ℝ}

def arrayScore (M l : ℕ) (c : ℝ) (a : ℕ → ℝ) : Prop :=
  0 ≤ c ∧ (∀ i, 0 ≤ a i) ∧ (∀ i, M ≤ i → a i = 0) ∧
  (∑ i ∈ Finset.range M, a i) ≤ 1 ∧ ∀ j ≤ l, c ≤ l * dotLag M a j

lemma array_attainable (hl : 0 < l) (h : arrayScore M l c a) : Attainable c := by
  obtain ⟨hc,ha,hz,hm,hq⟩ := h
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  by_cases hc0 : c = 0
  · rw [hc0]; exact zero_attainable
  let m := ∑ i ∈ Finset.range M, a i
  have hm0 : 0 < m := by
    by_contra! hle
    have H : ∀ i ∈ Finset.range M, a i = 0 := by
      intro i hi
      exact le_antisymm ((Finset.single_le_sum (f := a) (fun j _ => ha j) hi).trans hle) (ha _)
    have H0 : dotLag M a 0 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [H i hi,zero_mul]
    have h0 := hq 0 (Nat.zero_le _)
    rw [H0,mul_zero] at h0
    exact hc0 (le_antisymm h0 hc)
  have he (j : ℕ) (hj : j ≤ l) : c / l ≤ dotLag M a j := by
    rw [div_le_iff₀ hl',mul_comm]
    exact hq _ hj
  have H := attain_scaled (stairs_meas M a) hm0 (stairs_mass M ha) hl'
    (div_nonneg hc hl'.le) (fun _ ht => stairs_corr ha hz he ht)
  apply attainable_of_le H hc
  change c ≤ l * (c / l) / m^2
  rw [le_div_iff₀ (by positivity),mul_div_cancel₀ _ hl'.ne']
  exact mul_le_of_le_one_right hc (pow_le_one₀ hm0.le hm)

def extend (v : Fin M → ℝ) (i : ℕ) : ℝ := if h : i < M then v ⟨i,h⟩ else 0

/-- Only M nonnegative variables with sum at most one. -/
def quadraticTest (M l : ℕ) (c : ℝ) (v : Fin M → ℝ) : Prop :=
  0 ≤ c ∧ 0 ≤ v ∧ (∑ i ∈ Finset.range M, extend v i) ≤ 1 ∧
  ∀ j ≤ l, c ≤ l * dotLag M (extend v) j

def quadraticMax (M l : ℕ) : ℝ := sSup {c | ∃ v, quadraticTest M l c v}

lemma asArray {v : Fin M → ℝ} (hv : quadraticTest M l c v) :
    arrayScore M l c (extend v) := by
  refine ⟨hv.1,?_,?_,hv.2.2⟩
  · intro i
    unfold extend
    split
    · exact hv.2.1 _
    exact le_rfl
  intro i hi
  exact dif_neg (not_lt.mpr hi)

lemma asFinite (h : arrayScore M l c a) :
    ∃ v, quadraticTest M l c v := by
  let v (i : Fin M) := a i
  have he : extend v = a := by
    funext i
    unfold extend
    split
    · rfl
    exact (h.2.2.1 i (by omega)).symm
  refine ⟨v,h.1,fun i => h.2.1 i.val,?_⟩
  rw [he]
  exact h.2.2.2

lemma quadratic_zero (M l : ℕ) : quadraticTest M l 0 0 := by
  have h : extend (0 : Fin M → ℝ) = 0 := by
    funext i
    unfold extend
    split <;> rfl
  simp [quadraticTest,h,dotLag]

lemma quadratic_closed (M l : ℕ) :
    IsClosed {p : ℝ × (Fin M → ℝ) | quadraticTest M l p.1 p.2} := by
  have he (i : ℕ) : Continuous (fun p : ℝ × (Fin M → ℝ) => extend p.2 i) := by
    unfold extend
    by_cases h : i < M
    · simp only [dif_pos h]
      exact (continuous_apply _).comp continuous_snd
    simp only [dif_neg h]
    exact continuous_const
  simp only [quadraticTest,Set.ofPred_and]
  apply (isClosed_le continuous_const continuous_fst).inter
  apply (isClosed_le continuous_const continuous_snd).inter
  apply (isClosed_le (continuous_finsetSum _ (fun i _ => he i)) continuous_const).inter
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun j => ?_
  rw [Set.ofPred_forall]
  refine isClosed_iInter fun _ => ?_
  apply isClosed_le continuous_fst
  exact continuous_const.mul (continuous_finsetSum _ (fun i _ => (he i).mul (he (i+j))))

theorem quadratic_maximum (M : ℕ) (hl : 0 < l) :
    IsGreatest {c | ∃ v, quadraticTest M l c v} (quadraticMax M l) := by
  let A := {p : ℝ × (Fin M → ℝ) | quadraticTest M l p.1 p.2}
  have hne : A.Nonempty := ⟨(0,0),quadratic_zero M l⟩
  have hA : IsCompact A := by
    apply ((isCompact_Icc (a := (0:ℝ)) (b := value)).prod
      (isCompact_Icc (a := (0:Fin M → ℝ)) (b := 1))).of_isClosed_subset (quadratic_closed M l)
    intro p hp
    have h := asArray (show quadraticTest M l p.1 p.2 from hp)
    refine ⟨⟨hp.1, value_lub.1 (array_attainable hl h)⟩,hp.2.1,?_⟩
    intro i
    have H := (Finset.single_le_sum (f := extend p.2) (fun j _ => h.2.1 j)
      (Finset.mem_range.mpr i.isLt)).trans hp.2.2.1
    simpa [extend,i.isLt] using H
  obtain ⟨p,hp,hmax⟩ := hA.exists_isMaxOn hne continuous_fst.continuousOn
  have hg : IsGreatest {c | ∃ v, quadraticTest M l c v} p.1 := by
    refine ⟨⟨p.2,hp⟩,?_⟩
    rintro a ⟨w,hw⟩
    exact hmax (a := (a,w)) hw
  unfold quadraticMax
  rw [hg.csSup_eq]
  exact hg

lemma quadratic_le (M : ℕ) (hl : 0 < l) : quadraticMax M l ≤ value := by
  obtain ⟨_,h⟩ := (quadratic_maximum M hl).1
  exact value_lub.1 (array_attainable hl (asArray h))

end BarnardSteinerberger

end

/-! ## Finding many comparable blocks of mass -/

noncomputable section
open MeasureTheory Set

namespace BarnardSteinerberger
variable {p d : ℕ} {q : ℕ → ℝ}

/-- Every cell of appreciable mass lies close to a cell whose two
neighbours have mass at most twice its own. -/
lemma nearby_peak (hq : ∀ i, q i ≤ 1) (p i : ℕ) (hi : 1 / (2:ℝ)^p < q i) :
    ∃ j, i < j+p ∧ j < i+p ∧ q i ≤ q j ∧
          q (j-1) ≤ 2*q j ∧ q (j+1) ≤ 2*q j := by
  induction p generalizing i with
  | zero =>
    simp only [pow_zero,div_one] at hi
    exact (hi.not_ge (hq i)).elim
  | succ p ih =>
    have h : 1 / (2:ℝ)^p < 2 * q i := by
      rw [pow_succ] at hi
      field_simp at hi ⊢
      linarith
    have H (k : ℕ) (h₁ : k ≤ i+1) (h₂ : i ≤ k+1) (hk : 2*q i < q k) :
        ∃ j, i < j+p.succ ∧ j < i+p.succ ∧ q i ≤ q j ∧
              q (j-1) ≤ 2*q j ∧ q (j+1) ≤ 2*q j := by
      obtain ⟨j,h₃,h₄,h₅,h₆⟩ := ih k (h.trans hk)
      have h₀ : 0 < q i := lt_trans (by positivity) hi
      exact ⟨j,by omega,by omega,by linarith,h₆⟩
    by_cases h₁ : q (i-1) ≤ 2*q i
    · by_cases h₂ : q (i+1) ≤ 2*q i
      · exact ⟨i,by omega,by omega,le_rfl,h₁,h₂⟩
      exact H (i+1) le_rfl (by omega) (not_le.mp h₂)
    exact H (i-1) (by omega) (by omega) (not_le.mp h₁)

lemma level_exists {y : ℝ} (p : ℕ) (hl : 1 / (2:ℝ)^p < y) (hu : y ≤ 1) :
    ∃ r ∈ Finset.range p, 1 / (2:ℝ)^r / 2 < y ∧ y ≤ 1 / (2:ℝ)^r := by
  induction p with
  | zero => simp only [pow_zero,div_one] at hl; exact (hl.not_ge hu).elim
  | succ p ih =>
    by_cases h : y ≤ 1 / (2:ℝ)^p
    · exact ⟨p,Finset.mem_range.mpr (by omega),by rw [pow_succ] at hl; field_simp at hl ⊢; linarith,h⟩
    obtain ⟨r,hr,he⟩ := ih (not_le.mp h)
    exact ⟨r,Finset.range_mono (Nat.le_succ p) hr,he⟩

/-- A set of many cells at one level, with controlled neighbours. -/
lemma peak_set (hp : 0 < p) (hd : p*96*(2*p) ≤ d) (hq : ∀ i, q i ≤ 1)
    (hmin : ∀ i < d, q 0 ≤ q i) (h : 1/(2:ℝ)^p < q 0) :
    ∃ (I : Finset ℕ) (u : ℝ), 0 < u ∧ q 0 ≤ u ∧ 48*u ≤ ∑ j ∈ I, q j ∧
      ∀ j ∈ I, 0 < j ∧ j < d ∧ q j ≤ u ∧ q (j-1) ≤ 2*u ∧ q (j+1) ≤ 2*u := by
  have E (b : ℕ) (hb : b ∈ Finset.range (p*96)) :
      ∃ j, b*(2*p) < j ∧ j < (b+1)*(2*p) ∧
        q (j-1) ≤ 2*q j ∧ q (j+1) ≤ 2*q j := by
    have ha := Nat.mul_le_mul_right (2*p) (show b+1 ≤ p*96 from Finset.mem_range.mp hb)
    rw [add_mul,one_mul] at ha
    obtain ⟨j,h₁,h₂,_,h₃⟩ := nearby_peak hq p (b*(2*p)+p)
      (h.trans_le (hmin _ (by omega)))
    rw [add_mul,one_mul]
    exact ⟨j,by omega,by omega,h₃⟩
  choose! j hj using E
  let J := (Finset.range (p*96)).image j
  have hi : Set.InjOn j (↑(Finset.range (p*96))) := by
    intro x hx y hy he
    have hx' := hj x hx
    have hy' := hj y hy
    rcases lt_trichotomy x y with hxy|hxy|hxy
    · have := Nat.mul_le_mul_right (2*p) (show x+1 ≤ y from hxy)
      omega
    · exact hxy
    have := Nat.mul_le_mul_right (2*p) (show y+1 ≤ x from hxy)
    omega
  have hj' (i : ℕ) (hi : i ∈ J) : 0 < i ∧ i < d ∧
      q (i-1) ≤ 2*q i ∧ q (i+1) ≤ 2*q i := by
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨h₁,h₂,h₃⟩ := hj b hb
    have ha := Nat.mul_le_mul_right (2*p) (show b+1 ≤ p*96 from Finset.mem_range.mp hb)
    exact ⟨by omega,by omega,h₃⟩
  have HC (i : ℕ) (hi : i ∈ J) :=
    level_exists p (h.trans_le (hmin i (hj' i hi).2.1)) (hq i)
  choose! k hk he using HC
  obtain ⟨r,_,hr⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
    hk (Finset.nonempty_range_iff.mpr hp.ne')
    (show (Finset.range p).card*96 ≤ J.card by
      simp only [J,Finset.card_image_iff.mpr hi,Finset.card_range,le_refl])
  let I := J.filter (fun i => k i = r)
  let u := 1/(2:ℝ)^r
  have hu : 0 < u := by unfold u; positivity
  have hb (i : ℕ) (hi : i ∈ I) :
      0 < i ∧ i < d ∧ u/2 < q i ∧ q i ≤ u ∧ q (i-1) ≤ 2*u ∧ q (i+1) ≤ 2*u := by
    obtain ⟨hi,hk⟩ := Finset.mem_filter.mp hi
    have he' := he i hi
    rw [hk] at he'
    obtain ⟨a,b,c,e⟩ := hj' i hi
    exact ⟨a,b,he'.1,he'.2,c.trans (by unfold u; linarith [he'.2]),
      e.trans (by unfold u; linarith [he'.2])⟩
  have hs : 96 ≤ I.card := hr
  obtain ⟨i,hi'⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
  refine ⟨I,u,hu,(hmin i (hb i hi').2.1).trans (hb i hi').2.2.2.1,?_,?_⟩
  · apply le_trans _ (Finset.sum_le_sum (s := I) (f := fun _ => u/2)
      (g := q) fun j h => (hb j h).2.2.1.le)
    rw [Finset.sum_const,nsmul_eq_mul]
    have hc : (96:ℝ) ≤ I.card := by exact_mod_cast hs
    nlinarith
  intro j hj
  exact ⟨(hb j hj).1,(hb j hj).2.1,(hb j hj).2.2.2⟩

end BarnardSteinerberger

end

/-! ## Bounding the neighbourhood of each selected index -/

noncomputable section
open MeasureTheory Set

namespace BarnardSteinerberger
variable {d n M : ℕ} {a : ℕ → ℝ} {u : ℝ}

def cell (n j : ℕ) := Finset.Ico (j*n) ((j+1)*n)

def blockMass (n : ℕ) (a : ℕ → ℝ) (j : ℕ) := ∑ i ∈ cell n j, a i

lemma block_sum (n : ℕ) (a : ℕ → ℝ) (j : ℕ) :
    blockMass n a j = ∑ x ∈ Finset.range n, a (j*n+x) := by
  rw [blockMass,cell,Finset.sum_Ico_eq_sum_range,add_mul,one_mul,Nat.add_sub_cancel_left]

lemma cells_disjoint (n : ℕ) (I : Finset ℕ) :
    (↑I : Set ℕ).PairwiseDisjoint (cell n) := by
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro x hi hj
  rw [cell,Finset.mem_Ico] at hi hj
  rcases Nat.lt_or_gt_of_ne hij with h|h
  · have := Nat.mul_le_mul_right n (show i+1 ≤ j from h)
    omega
  have := Nat.mul_le_mul_right n (show j+1 ≤ i from h)
  omega

def nearSum (M n : ℕ) (a : ℕ → ℝ) (i : ℕ) :=
  ∑ y ∈ Finset.range M, if i ≤ y+n ∧ y ≤ i+n then a y else 0

lemma near_bound (ha : ∀ i, 0 ≤ a i) {j i : ℕ} (hj : 0 < j) (hi : i ∈ cell n j)
    (h₀ : blockMass n a j ≤ u) (h₁ : blockMass n a (j-1) ≤ 2*u)
    (h₂ : blockMass n a (j+1) ≤ 2*u) :
    nearSum M n a i ≤ 5*u := by
  have E : blockMass n a (j-1) + blockMass n a j + blockMass n a (j+1) =
      ∑ y ∈ Finset.Ico ((j-1)*n) ((j+1+1)*n), a y := by
    unfold blockMass cell
    have H := Nat.mul_le_mul_right n (Nat.sub_le j 1)
    have H' := Nat.mul_le_mul_right n (Nat.le_succ j)
    rw [Nat.sub_add_cancel hj,Finset.sum_Ico_consecutive a H H',
        Finset.sum_Ico_consecutive a (H.trans H') (Nat.mul_le_mul_right n (Nat.le_succ _))]
  refine le_trans ?_ (show _ ≤ 5*u from (E.symm.le.trans (by linarith)))
  rw [nearSum,← Finset.sum_filter]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun y _ _ => ha y)
  intro y hy
  rw [cell,Finset.mem_Ico] at hi
  obtain ⟨_,h,h'⟩ := Finset.mem_filter.mp hy
  have H : (j-1)*n+n=j*n := by rw [← Nat.succ_mul,show (j-1).succ=j by omega]
  rw [Finset.mem_Ico,add_mul (j+1) 1,one_mul]
  omega

/-- The selected indices are disjoint whole cells. Every selected
index sees little total mass at all lags of absolute value at most n. -/
lemma indices_to_trim (ha : ∀ i, 0 ≤ a i) (hM : d*n ≤ M)
    {I : Finset ℕ} (hI : ∀ j ∈ I, 0 < j ∧ j < d ∧ blockMass n a j ≤ u ∧
                            blockMass n a (j-1) ≤ 2*u ∧ blockMass n a (j+1) ≤ 2*u) :
    ∃ J ⊆ Finset.range M, (∑ i ∈ J, a i) = (∑ j ∈ I, blockMass n a j) ∧
      ∀ i ∈ J, nearSum M n a i ≤ 5*u := by
  refine ⟨I.biUnion (cell n),?_,Finset.sum_biUnion (cells_disjoint n I),?_⟩
  · intro i hi
    obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp hi
    have h := Nat.mul_le_mul_right n (show j+1 ≤ d from (hI j hj).2.1)
    exact Finset.mem_range.mpr ((Finset.mem_Ico.mp hij).2.trans_le (h.trans hM))
  intro i hi
  obtain ⟨j,hj,hij⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨hj',-,h₀,h₁,h₂⟩ := hI j hj
  exact near_bound ha hj' hij h₀ h₁ h₂

end BarnardSteinerberger

end

/-! ## Bounding the total loss on all short lags -/

noncomputable section
open MeasureTheory Set

namespace BarnardSteinerberger
variable {M n : ℕ} {a b : ℕ → ℝ} {u : ℝ}

lemma dotLag_pairs (hz : ∀ i, M ≤ i → a i = 0) (j : ℕ) :
    dotLag M a j =
      ∑ i ∈ Finset.range M, ∑ k ∈ Finset.range M, if i+j = k then a i*a k else 0 := by
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i+j < M
  · simp [h]
  simp [h,hz (i+j) (not_lt.mp h)]

lemma near_term {r : ℝ} (hr : 0 ≤ r) (n i k : ℕ) :
    (∑ j ∈ Finset.range (n+1), if i+j=k then r else 0) ≤
      if i ≤ k+n ∧ k ≤ i+n then r else 0 := by
  by_cases hi : i ≤ k
  · have H (j : ℕ) : i+j=k ↔ j=k-i := by omega
    simp only [H,Finset.sum_ite_eq',Finset.mem_range]
    split_ifs <;> first | exact le_rfl | exact hr | omega
  have H (j : ℕ) : ¬ i+j=k := by omega
  simp only [H,if_false,Finset.sum_const_zero]
  split <;> first | exact hr | exact le_rfl

lemma dotLag_loss (ha : ∀ i, 0 ≤ a i) (hz : ∀ i, M ≤ i → a i = 0)
    (hb : ∀ i, 0 ≤ b i) (hle : ∀ i, b i ≤ a i) (n : ℕ) :
    (∑ j ∈ Finset.range (n+1), (dotLag M a j - dotLag M (a-b) j)) ≤
      2 * ∑ i ∈ Finset.range M, b i * nearSum M n a i := by
  have hz' : ∀ i, M ≤ i → (a-b) i = 0 := by
    intro i hi
    have H := hle i
    rw [hz i hi] at H
    rw [Pi.sub_apply,hz i hi,le_antisymm H (hb i),sub_zero]
  let r (i k : ℕ) := a i*a k-(a-b) i*(a-b) k
  have hr (i k : ℕ) : 0 ≤ r i k := by
    exact sub_nonneg.mpr (mul_le_mul (sub_le_self _ (hb i))
      (sub_le_self _ (hb k)) (sub_nonneg.mpr (hle k)) (ha i))
  have H (j : ℕ) : dotLag M a j - dotLag M (a-b) j =
      ∑ i ∈ Finset.range M, ∑ k ∈ Finset.range M, if i+j=k then r i k else 0 := by
    rw [dotLag_pairs hz,dotLag_pairs hz',← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro k _
    split <;> simp [r]
  let F (i k : ℕ) := b i * (if i ≤ k+n ∧ k ≤ i+n then a k else 0)
  have he (i : ℕ) : ∑ k ∈ Finset.range M, F i k = b i * nearSum M n a i :=
    (Finset.mul_sum _ _ _).symm
  have hsum : (∑ i ∈ Finset.range M, ∑ k ∈ Finset.range M, (F i k + F k i)) =
      2 * ∑ i ∈ Finset.range M, b i * nearSum M n a i := by
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i k => F k i),← two_mul]
    simp_rw [he]
  rw [← hsum]
  simp_rw [H]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro k _
  apply le_trans (near_term (hr i k) n i k)
  unfold F
  by_cases h : i ≤ k+n ∧ k ≤ i+n
  · rw [if_pos h,if_pos h,if_pos (And.symm h)]
    unfold r
    simp only [Pi.sub_apply]
    nlinarith [mul_nonneg (hb i) (hb k)]
  simp [h,mt And.symm h]

def erased (J : Finset ℕ) (a : ℕ → ℝ) (i : ℕ) := if i ∈ J then a i else 0

lemma erase_bounds (ha : ∀ i, 0 ≤ a i) {J : Finset ℕ} (hj : J ⊆ Finset.range M)
    (hnear : ∀ i ∈ J, nearSum M n a i ≤ 5*u)
    (hz : ∀ i, M ≤ i → a i = 0) :
    let b := a - erased J a
    (∀ i, 0 ≤ b i) ∧ (∀ i, M ≤ i → b i = 0) ∧
    (∑ i ∈ Finset.range M, b i) = (∑ i ∈ Finset.range M, a i) - (∑ i ∈ J, a i) ∧
    (∀ j, 0 ≤ dotLag M a j - dotLag M b j) ∧
    (∑ j ∈ Finset.range (n+1), (dotLag M a j - dotLag M b j)) ≤ 10*u * (∑ i ∈ J, a i) := by
  have he (i : ℕ) : 0 ≤ erased J a i := by unfold erased; split <;> simp [ha]
  have hl (i : ℕ) : erased J a i ≤ a i := by unfold erased; split <;> simp [ha]
  have hb (i : ℕ) : 0 ≤ (a - erased J a) i := sub_nonneg.mpr (hl i)
  have hh : (Finset.range M).filter (· ∈ J) = J :=
    Finset.ext fun i => by simp only [Finset.mem_filter]; exact and_iff_right_of_imp (fun h => hj h)
  refine ⟨hb,?_,?_,?_,?_⟩
  · intro i hi
    simp [erased,hz i hi]
  · simp only [Pi.sub_apply,Finset.sum_sub_distrib,erased,← Finset.sum_filter,hh]
  · intro j
    apply sub_nonneg.mpr
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul (sub_le_self _ (he i)) (sub_le_self _ (he (i+j))) (hb _) (ha _)
  apply le_trans (dotLag_loss ha hz he hl n)
  have h : (∑ i ∈ Finset.range M, erased J a i * nearSum M n a i) ≤
      ∑ i ∈ Finset.range M, erased J a i * (5*u) := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hi : i ∈ J
    · exact mul_le_mul_of_nonneg_left (hnear i hi) (he i)
    simp [erased,hi]
  apply le_trans (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  rw [← Finset.sum_mul]
  simp only [erased,← Finset.sum_filter,hh]
  exact le_of_eq (by ring)

end BarnardSteinerberger

end

/-! ## Repairing all losses with one spike -/

noncomputable section
open MeasureTheory Set

namespace BarnardSteinerberger
variable {M n p d : ℕ} {a b h : ℕ → ℝ} {u s : ℝ}

/-- Spend s on a point at zero, then h(j)/s at the other end of each
lag j. Just the interactions with the first point repair every loss. -/
lemma add_spike (hn : n < M) (hb : ∀ i, 0 ≤ b i) (hz : ∀ i, M ≤ i → b i = 0)
    (hs : 0 < s) (hh : ∀ j, 0 ≤ h j) :
    ∃ z : ℕ → ℝ, (∀ i, 0 ≤ z i) ∧ (∀ i, M ≤ i → z i = 0) ∧
      (∑ i ∈ Finset.range M, z i) = (∑ i ∈ Finset.range M, b i) + s +
        (∑ j ∈ Finset.range (n+1), h j) / s ∧
      ∀ j ≤ n, dotLag M b j + h j ≤ dotLag M z j := by
  let z (i : ℕ) := b i + (if i=0 then s else 0) + (if i < n+1 then h i / s else 0)
  have he (i : ℕ) : b i ≤ z i := by
    unfold z
    have := hh i
    split_ifs <;> linarith [div_nonneg (hh i) hs.le]
  have hp (i : ℕ) := (hb i).trans (he i)
  have hM : 0 < M := by omega
  refine ⟨z,hp,?_,?_,?_⟩
  · intro i hi
    simp [z,hz i hi,show i ≠ 0 by omega,show ¬ i ≤ n by omega]
  · have H : (Finset.range M).filter (· < n+1) = Finset.range (n+1) := by
      ext i
      simp only [Finset.mem_filter,Finset.mem_range]
      omega
    unfold z
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_filter (fun i => i < n+1),H,
      ← Finset.sum_div]
    simp [hM]
  intro j hj
  have E : h j = ∑ i ∈ Finset.range M, if i=0 then h j else 0 := by simp [hM]
  rw [E,dotLag,dotLag,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i=0
  · subst i
    rw [if_pos rfl,zero_add]
    have h₀ : b 0+s ≤ z 0 := by
      simp [z,div_nonneg (hh 0) hs.le]
    have hj' : b j+h j/s ≤ z j := by
      unfold z
      rw [if_pos (show j<n+1 by omega)]
      split <;> linarith
    have hu := mul_le_mul h₀ hj' (add_nonneg (hb _) (div_nonneg (hh _) hs.le)) (hp 0)
    have hv : s*(h j/s)=h j := by field_simp
    nlinarith [mul_nonneg (hb 0) (div_nonneg (hh j) hs.le),mul_nonneg hs.le (hb j)]
  rw [if_neg hi,add_zero]
  exact mul_le_mul (he _) (he _) (hb _) (hp _)

lemma repair (hn : n < M) (ha : ∀ i, 0 ≤ a i) (hz : ∀ i, M ≤ i → a i = 0)
    (hu : 0 < u) (hm : (∑ i ∈ Finset.range M, a i) ≤ 1+u)
    {J : Finset ℕ} (hj : J ⊆ Finset.range M)
    (hs : 48*u ≤ ∑ i ∈ J, a i) (hnear : ∀ i ∈ J, nearSum M n a i ≤ 5*u) :
    ∃ z : ℕ → ℝ, (∀ i, 0 ≤ z i) ∧ (∀ i, M ≤ i → z i = 0) ∧
      (∑ i ∈ Finset.range M, z i) ≤ 1 ∧ ∀ j ≤ n, dotLag M a j ≤ dotLag M z j := by
  let b := a - erased J a
  let S := ∑ i ∈ J, a i
  have hS : 0 < S := lt_of_lt_of_le (by positivity) hs
  obtain ⟨hb,hz',hbm,hh,hq⟩ := erase_bounds ha hj hnear hz
  obtain ⟨z,hz₀,hz₁,hm',hz₂⟩ := add_spike hn hb hz' (half_pos hS) hh
  refine ⟨z,hz₀,hz₁,?_,?_⟩
  · have hq' : (∑ j ∈ Finset.range (n+1), (dotLag M a j - dotLag M b j)) / (S/2) ≤ 20*u := by
      rw [div_le_iff₀ (half_pos hS)]
      exact hq.trans (le_of_eq (by unfold S;ring))
    rw [hm',hbm]
    unfold b S at *
    linarith
  intro j hj
  have H := hz₂ j hj
  linarith

/-- Either the duplicated block was cheap or the array can be trimmed
and repaired. The number of unit blocks required is quadratic in p. -/
lemma localize (hp : 0 < p) (hd : 0 < d) (hn : 0 < n)
    (ha : ∀ i, 0 ≤ a i) (hz : ∀ i, (d+1)*n ≤ i → a i = 0)
    (hm : (∑ i ∈ Finset.range ((d+1)*n), a i) ≤ 1 + blockMass n a 0)
    (hu : ∀ i, blockMass n a i ≤ 1)
    (hmin : ∀ i < d, blockMass n a 0 ≤ blockMass n a i)
    (hL : d = 2^p ∨ p*96*(2*p) ≤ d)
    (hcheap : d = 2^p → blockMass n a 0 ≤ 1/(2:ℝ)^p) :
    let M := (d+1)*n
    ∃ z : ℕ → ℝ, (∀ i, 0 ≤ z i) ∧ (∀ i, M ≤ i → z i = 0) ∧
      (∑ i ∈ Finset.range M, z i) ≤ 1 + 1/(2:ℝ)^p ∧
      ∀ j ≤ n, dotLag M a j ≤ dotLag M z j := by
  by_cases h : blockMass n a 0 ≤ 1/(2:ℝ)^p
  · exact ⟨a,ha,hz,hm.trans (by linarith),fun _ _ => le_rfl⟩
  have hsize := hL.resolve_left (mt hcheap h)
  obtain ⟨I,u,hu',hb,hs,hh⟩ := peak_set hp hsize hu hmin (not_le.mp h)
  have H : d*n ≤ (d+1)*n := Nat.mul_le_mul_right _ (by omega)
  obtain ⟨J,hj,he,hnear⟩ := indices_to_trim ha H hh
  have hM : n < (d+1)*n := by rw [add_mul,one_mul]; exact Nat.lt_add_of_pos_left (by positivity)
  obtain ⟨z,hz₀,hz₁,hm',hg⟩ :=
    repair hM ha hz hu' (hm.trans (by linarith)) hj (hs.trans he.ge) hnear
  exact ⟨z,hz₀,hz₁,hm'.trans (le_add_of_nonneg_right (by positivity)),hg⟩

end BarnardSteinerberger

end

/-! ## From a periodic polynomial to a short array -/

noncomputable section
open MeasureTheory Set

namespace BarnardSteinerberger
variable {d n p N : ℕ} {f : ℝ → ℝ} {a : ℕ → ℝ} {c : ℝ}

lemma sum_blocks (d n : ℕ) (a : ℕ → ℝ) :
    (∑ j ∈ Finset.range d, blockMass n a j) = ∑ i ∈ Finset.range (d*n), a i := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ,ih,block_sum,Nat.succ_mul,Finset.sum_range_add]

def sample (f : ℝ → ℝ) (n : ℕ) (u : ℝ) (i : ℕ) := f (u+i/(n:ℝ)) / n

lemma sample_block (hn : 0 < n) (f : ℝ → ℝ) (u : ℝ) (j : ℕ) :
    blockMass n (sample f n u) j = blockMass n (sample f n (u+j)) 0 := by
  rw [block_sum,block_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [sample,zero_mul,zero_add,Nat.cast_add,Nat.cast_mul,add_div,
    mul_div_cancel_right₀ _ (show (n:ℝ) ≠ 0 by positivity),add_assoc]

lemma choose_origin (hd : 0 < d) (hn : 0 < n) (hN : N < d*n)
    (hf : InBand d N (fun x => (f x:ℂ))) (hm : ∀ u : ℝ, (∫ x in Icc u (u+d), f x) = 1) :
    ∃ u : ℝ, let q := blockMass n (sample f n u)
             q d = q 0 ∧ q 0 ≤ 1/(d:ℝ) ∧ ∀ i < d, q 0 ≤ q i := by
  let Q (j : ℕ) := blockMass n (sample f n j) 0
  have H (j i : ℕ) : blockMass n (sample f n j) i = Q (j+i) := by
    unfold Q; rw [sample_block hn,Nat.cast_add]
  have hper : Function.Periodic Q d := by
    obtain ⟨b,hb⟩ := hf
    have e (x : ℝ) : f (x+d) = f x := by
      apply Complex.ofReal_injective
      simp_rw [← hb]
      exact trig_periodic (by positivity) _ b x
    intro j
    unfold Q
    rw [block_sum,block_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold sample
    rw [Nat.cast_add,add_right_comm (j:ℝ),e]
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image _ Q (Finset.nonempty_range_iff.mpr hd.ne')
  have hle (i : ℕ) : blockMass n (sample f n j) 0 ≤ blockMass n (sample f n j) i := by
    rw [H j i,← hper.map_mod_nat]
    exact hj _ (Finset.mem_range.mpr (Nat.mod_lt _ hd))
  refine ⟨j,?_⟩
  dsimp only
  refine ⟨(H j d).trans (hper j),?_,fun i _ => hle i⟩
  have h := Finset.sum_le_sum (s := Finset.range d) (fun i _ => hle i)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,sum_blocks] at h
  have hsum : ∑ i ∈ Finset.range (d*n), sample f n j i = 1 := by
    unfold sample
    rw [← Finset.sum_div,grid_mean hd hn hN hf,hm,one_mul,div_self (by positivity)]
  rw [hsum] at h
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact h

def takePrefix (M : ℕ) (a : ℕ → ℝ) (i : ℕ) := if i < M then a i else 0

lemma block_prefix (d n : ℕ) (a : ℕ → ℝ) (i : ℕ) :
    blockMass n (takePrefix (d*n) a) i = if i < d then blockMass n a i else 0 := by
  by_cases h : i < d
  · rw [if_pos h]
    apply Finset.sum_congr rfl
    intro k hk
    have hb := Nat.mul_le_mul_right n (show i+1 ≤ d from h)
    exact if_pos ((Finset.mem_Ico.mp hk).2.trans_le hb)
  rw [if_neg h]
  apply Finset.sum_eq_zero
  intro k hk
  have hb := Nat.mul_le_mul_right n (not_lt.mp h)
  exact if_neg (not_lt.mpr (hb.trans (Finset.mem_Ico.mp hk).1))

lemma sample_local (hp : 0 < p) (hd : 0 < d) (hn : 0 < n)
    (hL : d = 2^p ∨ p*96*(2*p) ≤ d) (hN : N < d*n)
    (hf : InBand d N (fun x => (f x:ℂ))) (hf₀ : ∀ x, 0 ≤ f x)
    (hm : ∀ u : ℝ, (∫ x in Icc u (u+d), f x) = 1) :
    let M := (d+1)*n
    ∃ (u : ℝ) (z : ℕ → ℝ), (∀ i, 0 ≤ z i) ∧ (∀ i, M ≤ i → z i = 0) ∧
      (∑ i ∈ Finset.range M, z i) ≤ 1 + 1/(2:ℝ)^p ∧
      ∀ j ≤ n, dotLag (d*n) (sample f n u) j ≤ dotLag M z j := by
  let M := (d+1)*n
  obtain ⟨u,hq,hl,hlo⟩ := choose_origin hd hn hN hf hm
  let v := sample f n u
  let a := takePrefix M v
  have hv (i : ℕ) : 0 ≤ v i := div_nonneg (hf₀ _) (by positivity)
  have ha (i : ℕ) : 0 ≤ a i := by unfold a takePrefix;split <;> simp [hv]
  have hz (i : ℕ) (hi : M ≤ i) : a i = 0 := if_neg (not_lt.mpr hi)
  have he (i : ℕ) (hi : i ≤ d) : blockMass n a i = blockMass n v i := by
    rw [show a = _ from rfl,block_prefix,if_pos (show i<d+1 by omega)]
  have hs : (∑ j ∈ Finset.range d, blockMass n a j) = 1 := by
    rw [Finset.sum_congr rfl (fun j hj => he j (Finset.mem_range.mp hj).le),sum_blocks]
    unfold v sample
    rw [← Finset.sum_div,grid_mean hd hn hN hf,hm,one_mul,div_self (by positivity)]
  have h0 := he 0 (Nat.zero_le _)
  have hm' : (∑ i ∈ Finset.range M, a i) ≤ 1+blockMass n a 0 := by
    unfold M
    rw [← sum_blocks,Finset.sum_range_succ,hs,he d le_rfl,h0]
    exact le_of_eq (congrArg (1 + ·) hq)
  have hu (j : ℕ) : blockMass n a j ≤ 1 := by
    by_cases h : j < d
    · exact (Finset.single_le_sum (f := blockMass n a)
        (fun _ _ => Finset.sum_nonneg fun _ _ => ha _) (Finset.mem_range.mpr h)).trans hs.le
    by_cases h' : j=d
    · subst j
      rw [he d le_rfl]
      have h1 : (1:ℝ) ≤ d := by exact_mod_cast hd
      exact hq.le.trans (hl.trans (one_div_le_one_div_of_le zero_lt_one h1 |>.trans (by norm_num)))
    unfold a M
    rw [block_prefix,if_neg (show ¬j<d+1 by omega)]
    norm_num
  have hmin (i : ℕ) (hi : i < d) : blockMass n a 0 ≤ blockMass n a i := by
    rw [h0,he _ hi.le]; exact hlo _ hi
  have hcheap (he : d = 2^p) : blockMass n a 0 ≤ 1/(2:ℝ)^p := by
    rw [h0]
    exact hl.trans (by rw [he];push_cast;exact le_rfl)
  obtain ⟨z,hz₀,hz₁,hmz,hzg⟩ := localize hp hd hn ha hz hm' hu hmin hL hcheap
  refine ⟨u,z,hz₀,hz₁,hmz,?_⟩
  intro j hj
  apply le_trans _ (hzg j hj)
  have hsub : d*n ≤ M := Nat.mul_le_mul_right n (by omega)
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => a i * a (i+j))
    (Finset.range_mono hsub) (fun _ _ _ => mul_nonneg (ha _) (ha _)))
  apply Finset.sum_le_sum
  intro i hi
  have hi' := Finset.mem_range.mp hi
  have hi'' : i+j < M := by unfold M;rw [Nat.succ_mul];omega
  change v i * v (i+j) ≤ a i * a (i+j)
  simp [a,takePrefix,hi'.trans_le hsub,hi'']

end BarnardSteinerberger

end

/-! ## A truncation with a nearly linear number of variables -/

noncomputable section
open MeasureTheory Set

namespace BarnardSteinerberger
variable {d n p N l : ℕ} {f : ℝ → ℝ} {c : ℝ}

lemma sample_lower (hp : 0 < p) (hd : 0 < d) (hn : 0 < n) (hl : 0 < l) (hl' : l ≤ n)
    (hL : d = 2^p ∨ p*96*(2*p) ≤ d) (hN : N+N < d*n)
    (hf : InBand d N (fun x => (f x:ℂ))) (hf₀ : ∀ x, 0 ≤ f x)
    (hm : ∀ u : ℝ, (∫ x in Icc u (u+d), f x) = 1) (hc : 0 ≤ c)
    (hq : ∀ t : ℝ, |t| ≤ l/(n:ℝ) → ∀ u : ℝ, c ≤ ∫ x in Icc u (u+d), f x * f (x+t)) :
    l * (c/n) / (1 + 1/(2:ℝ)^p)^2 ≤ quadraticMax ((d+1)*n) l := by
  obtain ⟨u,z,h₀,h₁,hmz,hzg⟩ :=
    sample_local hp hd hn hL (show N < d*n by omega) hf hf₀ hm
  let B := 1 + 1/(2:ℝ)^p
  have hb : 0 < B := by unfold B; positivity
  apply (quadratic_maximum _ hl).2
  apply asFinite (a := fun i => z i/B)
  refine ⟨by positivity,fun i => div_nonneg (h₀ i) hb.le,?_,?_,?_⟩
  · intro i hi
    simp only [h₁ i hi,zero_div]
  · rw [← Finset.sum_div,div_le_one hb]
    exact hmz
  intro j hj
  have h := hzg j (hj.trans hl')
  have E : dotLag (d*n) (sample f n u) j =
      (∫ x in Icc u (u+d), f x * f (x+j/(n:ℝ))) / n := grid_corr hd hn hN hf u j
  rw [E] at h
  have H := hq (j/(n:ℝ)) (by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hj) (by positivity)) u
  have HH := (div_le_div_of_nonneg_right H (by positivity : 0 ≤ (n:ℝ))).trans h
  change l * (c/n) / B^2 ≤ l * ∑ i ∈ Finset.range ((d+1)*n), (z i/B)*(z (i+j)/B)
  simp_rw [div_mul_div_comm,← Finset.sum_div,← sq B]
  rw [← mul_div_assoc _ _ (B^2)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left HH (Nat.cast_nonneg l)) (sq_nonneg B)

def width (p : ℕ) := min (2^p) (p*96*(2*p))
def mesh (p : ℕ) := 32*p*2^p
def lags (p : ℕ) := 32*p*(2^p - 1)
def arraySize (p : ℕ) := (width p + 1)*mesh p
def depth (p : ℕ) := Nat.clog 2 (8*width p*2^p)
def order (p : ℕ) := (2^depth p - 1)*p
def fast (p : ℕ) := quadraticMax (arraySize p) (lags p)

lemma width_pos (hp : 0 < p) : 0 < width p := by unfold width; positivity
lemma mesh_pos (hp : 0 < p) : 0 < mesh p := by unfold mesh; positivity
lemma lags_pos (hp : 0 < p) : 0 < lags p := by
  have h : 1 < 2^p := one_lt_pow₀ (by norm_num) hp.ne'
  unfold lags
  exact Nat.mul_pos (by positivity) (by omega)

lemma depth_bound (hp : 0 < p) :
    8*width p*2^p ≤ 2^depth p ∧ 2^depth p ≤ 8*(2^p)^2 ∧
    2^depth p < 16*width p*2^p := by
  have hd := width_pos hp
  have h : 1 < 8*width p*2^p := by
    apply lt_of_lt_of_le (b := 8*width p)
    · omega
    exact Nat.le_mul_of_pos_right _ (by positivity)
  have he : 8*(2^p)^2 = (2:ℕ)^(2*p+3) := by
    rw [pow_add,mul_comm 2 p,pow_mul]
    ring
  have h₁ : 8*width p*2^p ≤ 2^depth p := Nat.le_pow_clog (by decide) _
  refine ⟨h₁,?_,?_⟩
  · rw [he]
    apply Nat.pow_le_pow_right (by decide)
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [← he,sq,← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (min_le_left _ _))
  have hl : 2^(depth p).pred < 8*width p*2^p :=
    Nat.pow_pred_clog_lt_self (by decide) h
  have hs : depth p ≠ 0 := by
    intro he
    rw [he,pow_zero] at h₁
    omega
  calc
    2^depth p = 2^(depth p).pred * 2 := by rw [← pow_succ,show (depth p).pred+1=depth p from Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hs)]
    _ < 8*width p*2^p*2 := Nat.mul_lt_mul_of_pos_right hl (by decide)
    _ = _ := by ring

lemma order_bound (hp : 0 < p) : order p + order p < width p * mesh p := by
  have h := (depth_bound hp).2.2
  have h' := Nat.mul_lt_mul_of_pos_right
    (show 2^depth p-1 < 16*width p*2^p from (Nat.sub_le _ _).trans_lt h) hp
  unfold order mesh
  linarith

lemma lags_ratio (hp : 0 < p) :
    (lags p:ℝ) / mesh p = 1-1/(2:ℝ)^p := by
  unfold lags mesh
  have h : 1 ≤ (2:ℕ)^p := Nat.one_le_pow p 2 (by decide)
  rw [Nat.cast_mul,Nat.cast_sub h]
  push_cast
  field_simp

lemma size_bound (p : ℕ) :
    arraySize p ≤ (192*p^2 + 1) * (32*p*2^p) := by
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_right
  exact (min_le_right _ _).trans (le_of_eq (by ring))

end BarnardSteinerberger

end

/-! ## The error bound for the quadratic formula -/

noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace BarnardSteinerberger
variable {p : ℕ} {c : ℝ} {z : ℤ → ℂ}

lemma fast_lower (hp : 3 ≤ p) (hz : Feasible (width p) (band (order p)) c z) :
    c - 5/2 * (1/2:ℝ)^p ≤ fast p := by
  let k := (2:ℝ)^p
  let L : ℝ := width p
  let S := band (order p)
  have hp' : 0 < p := by omega
  have hd := width_pos hp'
  have hL : 1 ≤ L := by unfold L; exact_mod_cast hd
  have hL0 : 0 < L := by linarith
  have hk : 1 < k := one_lt_pow₀ (by norm_num) hp'.ne'
  have hk0 : 0 < k := by linarith
  have hd' : 2*(1/(2*k)) = 1/k := by field_simp
  have hr : 1/k < 1 := (div_lt_one hk0).mpr hk
  have hh : width p = 2^p ∨ p*96*(2*p) ≤ width p := by
    unfold width
    rcases min_choice (2^p) (p*96*(2*p)) with h|h
    · exact Or.inl h
    · exact Or.inr h.ge
  have lo : 8*L*(2:ℝ)^p ≤ (2:ℝ)^depth p := by unfold L;exact_mod_cast (depth_bound hp').1
  have hi : (2:ℝ)^depth p ≤ 8*((2:ℝ)^p)^2 := by exact_mod_cast (depth_bound hp').2.1
  obtain ⟨a,ha,hm,hk'⟩ := kernel_generic hp hL lo hi
  let b (j : ℤ) := a j*z j
  let f (x : ℝ) := (trig L S b x).re
  let w := core (fun x => (trig L S a x).re) (1/(2*k))
  have hf : InBand L (order p) (fun x => (f x:ℂ)) :=
    ⟨b,fun x => (smoothed_positive hz ha x).coe_re.symm⟩
  have hf₀ (x : ℝ) : 0 ≤ f x := (smoothed_positive hz ha x).1
  have hfm (u : ℝ) : (∫ x in Icc u (u+L), f x) = 1 := by
    change (∫ x in Icc u (u+L), (trig L S (fun j => a j*z j) x).re) = 1
    rw [smoothed_mean hL0 (zero_band _) hz ha u (-L/2),show -L/2+L = L/2 by ring]
    exact hm
  have high (t : ℝ) (ht : |t| ≤ lags p/(mesh p:ℝ)) (u : ℝ) :
      c*w^2 ≤ ∫ x in Icc u (u+L), f x * f (x+t) := by
    rw [lags_ratio hp'] at ht
    exact smoothed_corr hL0 hz ha (by positivity : 0 ≤ 1/(2*k))
      (by rw [hd'];linarith) (by rwa [hd']) u
  have H := sample_lower hp' hd (mesh_pos hp') (lags_pos hp')
    (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) hh (order_bound hp') hf hf₀ hfm
    (mul_nonneg hz.1 (sq_nonneg _)) high
  rw [show (lags p:ℝ)*(c*w^2/mesh p) = (lags p/(mesh p:ℝ))*(c*w^2) by ring,
      lags_ratio hp'] at H
  rw [div_pow,one_pow]
  apply le_trans (ratio_bound (by positivity : 0 ≤ 1/k) hz.1 hz.2.1)
  apply le_trans _ H
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith : 0 ≤ 1-1/k) hk' 2) hz.1)
      (by linarith)) (by positivity)

theorem fast_error (hp : 3 ≤ p) :
    fast p ≤ value ∧ value ≤ fast p + 5/2 * (1/2:ℝ)^p := by
  refine ⟨quadratic_le _ (lags_pos (by omega)),?_⟩
  apply value_lub.2
  intro c hc
  obtain ⟨z,hz⟩ := attainable_feasible hc (width p) (band (order p))
  exact sub_le_iff_le_add.mp (fast_lower hp hz)

theorem fast_tendsto : Tendsto fast atTop (𝓝 value) := by
  have h : Tendsto (fun p : ℕ => value - 5/2 * (1/2:ℝ)^p) atTop (𝓝 value) := by
    simpa using error_tends_zero.const_sub value
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    (eventually_atTop.mpr ⟨3, fun _ hp => sub_le_iff_le_add.mpr (fast_error hp).2⟩)
    (eventually_atTop.mpr ⟨3, fun _ hp => (fast_error hp).1⟩)

/-- The quadratic formulation has O(p³ 2^p) entries, rational input
and the same explicit error as the longer dyadic Fourier formulation. -/
theorem fast_main :
    IsLeast {C | Inequality C} series ∧ Tendsto fast atTop (𝓝 series) ∧
    ∀ p : ℕ, 3 ≤ p →
      IsGreatest {c | ∃ v, quadraticTest (arraySize p) (lags p) c v} (fast p) ∧
      arraySize p ≤ (192*p^2 + 1) * (32*p*2^p) ∧
      fast p ≤ series ∧ series ≤ fast p + 5/2 * (1/2:ℝ)^p := by
  refine ⟨sharp_constant,?_⟩
  rw [series_eq]
  exact ⟨fast_tendsto,fun p hp =>
    ⟨quadratic_maximum _ (lags_pos (by omega)),size_bound p,fast_error hp⟩⟩

end BarnardSteinerberger

end

/-! ## A finite arithmetic formula -/

noncomputable section
open Finset
namespace BarnardSteinerberger
variable {M l B k : ℕ}

/-- A finite word, padded by zeros. -/
def entry (w : Fin M → Fin (B+1)) (i : ℕ) : ℕ :=
  if h : i < M then (w ⟨i,h⟩).val else 0

def intCorr (w : Fin M → Fin (B+1)) (j : ℕ) : ℕ :=
  ∑ i ∈ range M, entry w i * entry w (i+j)

def points (l : ℕ) (w : Fin M → Fin (B+1)) : ℕ :=
  if (∑ i ∈ range M, entry w i) ≤ B then
    (range (l+1)).inf' (nonempty_range_iff.mpr (by omega)) (intCorr w)
  else 0

/-- Entirely finite. Exhaustive search is a fallback and is exponential in the
array length. The certificate method in the accompanying note is much faster. -/
def best (M l B : ℕ) : ℕ :=
  (univ : Finset (Fin M → Fin (B+1))).sup (points l)

def score (M l B : ℕ) : ℝ := l * (best M l B : ℝ) / (B:ℝ)^2

lemma best_word (M l B : ℕ) : ∃ w : Fin M → Fin (B+1),
    (∑ i ∈ range M, entry w i) ≤ B ∧ ∀ j ≤ l, best M l B ≤ intCorr w j := by
  obtain ⟨w,_,hw⟩ := (univ : Finset (Fin M → Fin (B+1))).exists_mem_eq_sup
    univ_nonempty (points l)
  have he : best M l B = points l w := hw
  unfold points at he
  split at he
  · rename_i h
    refine ⟨w,h,fun j hj => ?_⟩
    rw [he]
    exact inf'_le _ (mem_range.mpr (by omega))
  · refine ⟨0,?_,fun j _ => he.le.trans (Nat.zero_le _)⟩
    simp [entry]

lemma score_le (M : ℕ) (hl : 0 < l) (hB : 0 < B) :
    score M l B ≤ quadraticMax M l := by
  obtain ⟨w,hm,hw⟩ := best_word M l B
  have hb : (0:ℝ) < B := by exact_mod_cast hB
  apply (quadratic_maximum M hl).2
  apply asFinite (a := fun i => (entry w i:ℝ)/B)
  refine ⟨by unfold score; positivity,fun i => by positivity,?_,?_,?_⟩
  · intro i hi
    simp [entry,not_lt.mpr hi]
  · rw [← sum_div,← Nat.cast_sum,div_le_one hb]
    exact_mod_cast hm
  intro j hj
  unfold dotLag score
  simp_rw [div_mul_div_comm,← pow_two]
  rw [← sum_div,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast hw j hj

lemma word_best (w : Fin M → Fin (B+1))
    (hm : (∑ i ∈ range M, entry w i) ≤ B) :
    ∃ j ≤ l, intCorr w j ≤ best M l B := by
  have h : points l w ≤ best M l B := le_sup (f := points l) (mem_univ w)
  unfold points at h
  rw [if_pos hm] at h
  obtain ⟨j,hj,e⟩ := (range (l+1)).exists_mem_eq_inf'
    (nonempty_range_iff.mpr (by omega)) (intCorr w)
  exact ⟨j,Nat.le_of_lt_succ (mem_range.mp hj),e.ge.trans h⟩

end BarnardSteinerberger

end

/-! ## Rounding with guaranteed mass and height -/

noncomputable section
open Finset Filter
open scoped Topology
namespace BarnardSteinerberger
variable {M l k p : ℕ}

lemma round_word (hk : 0 < k) {a : ℕ → ℝ}
    (ha : ∀ i, 0 ≤ a i) (hz : ∀ i, M ≤ i → a i = 0)
    (hm : ∑ i ∈ range M, a i ≤ 1) :
    ∃ w : Fin M → Fin (M*k+1), (∑ i ∈ range M, entry w i) ≤ M*k ∧
      ∀ j, ((M:ℝ)*(k-1))^2 * dotLag M a j ≤ intCorr w j := by
  let t : ℝ := M*((k:ℝ)-1)
  have ht : 0 ≤ t :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast hk))
  let y (i : ℕ) := ⌈t*a i⌉₊
  have hmass : (∑ i ∈ range M, y i) ≤ M*k := by
    have H : (∑ i ∈ range M, (y i:ℝ)) ≤ M*(k:ℝ) := by
      calc
        _ ≤ ∑ i ∈ range M, (t*a i+1) := sum_le_sum fun i _ =>
          (Nat.ceil_lt_add_one (mul_nonneg ht (ha i))).le
        _ = t*(∑ i ∈ range M, a i) + M := by
          rw [sum_add_distrib,← mul_sum]; simp
        _ ≤ t*1+M := by gcongr
        _ = _ := by unfold t; ring
    exact_mod_cast H
  have hi (i : Fin M) : y i < M*k+1 := Nat.lt_succ_of_le <|
    (single_le_sum (f := y) (fun j _ => Nat.zero_le _) (mem_range.mpr i.isLt)).trans hmass
  let w (i : Fin M) : Fin (M*k+1) := ⟨y i,hi i⟩
  have he (i : ℕ) : entry w i = y i := by
    by_cases h : i < M
    · simp [entry,h,w]
    simp [entry,h,y,hz i (le_of_not_gt h)]
  refine ⟨w,by simpa only [he] using hmass,?_⟩
  intro j
  change t^2 * _ ≤ _
  rw [dotLag,intCorr,mul_sum,Nat.cast_sum]
  apply sum_le_sum
  intro i _
  rw [he,he,Nat.cast_mul,pow_two,mul_mul_mul_comm t (t) _ _]
  exact mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (mul_nonneg ht (ha _)) (by positivity)

lemma score_error (hM : 0 < M) (hl : 0 < l) (hk : 0 < k) :
    quadraticMax M l ≤ score M l (M*k) + 1/(k:ℝ) := by
  obtain ⟨v,hv⟩ := (quadratic_maximum M hl).1
  obtain ⟨hc,ha,hz,hm,hq⟩ := asArray hv
  obtain ⟨w,hw,h⟩ := round_word hk ha hz hm
  obtain ⟨j,hj,hj'⟩ := word_best (l := l) w hw
  have hb : quadraticMax M l ≤ 1/2 := by
    obtain ⟨_,H⟩ := attainable_feasible (array_attainable hl (asArray hv)) 3 (band 1)
    exact H.2.1
  have hmk : 0 < (M:ℝ)*k := by positivity
  have h0 : (1-1/(k:ℝ))^2 * quadraticMax M l ≤ score M l (M*k) := by
    unfold score
    rw [Nat.cast_mul,le_div_iff₀ (by positivity)]
    calc
      _ = ((M:ℝ)*(k-1))^2 * quadraticMax M l := by field_simp
      _ ≤ ((M:ℝ)*(k-1))^2 * (l * dotLag M (extend v) j) :=
        mul_le_mul_of_nonneg_left (hq j hj) (sq_nonneg _)
      _ = (l:ℝ) * (((M:ℝ)*(k-1))^2 * dotLag M (extend v) j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((h j).trans (by exact_mod_cast hj')) (by positivity)
  have hs : 0 ≤ (1/(k:ℝ))^2 * quadraticMax M l := mul_nonneg (sq_nonneg _) hc
  have hd := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 1/(k:ℝ))
  linarith

end BarnardSteinerberger

end

/-! ## Error bound for the rational formula -/

noncomputable section
open Filter
open scoped Topology
namespace BarnardSteinerberger
variable {p : ℕ}

/-- Rational terms, with a stated modulus of convergence. -/
def rational (p : ℕ) : ℚ :=
  let M := arraySize p
  let l := lags p
  let B := M * 2^p
  (l:ℚ) * best M l B / (B:ℚ)^2

lemma rational_eq (p : ℕ) :
    (rational p:ℝ) = score (arraySize p) (lags p) (arraySize p * 2^p) := by
  unfold rational score
  push_cast
  rfl

theorem rational_error (hp : 3 ≤ p) :
    (rational p:ℝ) ≤ value ∧ value ≤ rational p + 7/2 * (1/2:ℝ)^p := by
  rw [rational_eq]
  have hp' : 0 < p := by omega
  have hm := mesh_pos hp'
  have hM : 0 < arraySize p := by unfold arraySize; positivity
  have hl := lags_pos hp'
  obtain ⟨hlow,hhigh⟩ := fast_error hp
  unfold fast at hlow hhigh
  refine ⟨(score_le _ hl (by positivity)).trans hlow,?_⟩
  have he := score_error hM hl (show 0 < 2^p by positivity)
  rw [div_pow,one_pow] at hhigh ⊢
  rw [Nat.cast_pow,Nat.cast_ofNat] at he
  linarith

theorem rational_tendsto : Tendsto (fun p => (rational p:ℝ)) atTop (𝓝 value) := by
  have he : Tendsto (fun p : ℕ => 7/2 * (1/2:ℝ)^p) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).const_mul (7/2)
  have h : Tendsto (fun p : ℕ => value - 7/2 * (1/2:ℝ)^p) atTop (𝓝 value) := by
    simpa using he.const_sub value
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
    (eventually_atTop.mpr ⟨3, fun _ hp => sub_le_iff_le_add.mpr (rational_error hp).2⟩)
    (eventually_atTop.mpr ⟨3, fun _ hp => (rational_error hp).1⟩)

/-- The best constant is the limit of finite rational calculations. -/
theorem integer_main :
    IsLeast {C | Inequality C} series ∧
    Tendsto (fun p => (rational p:ℝ)) atTop (𝓝 series) ∧
    ∀ p : ℕ, 3 ≤ p →
      (rational p:ℝ) ≤ series ∧ series ≤ rational p + 7/2 * (1/2:ℝ)^p := by
  refine ⟨sharp_constant,?_⟩
  rw [series_eq]
  exact ⟨rational_tendsto,fun _ hp => rational_error hp⟩

end BarnardSteinerberger

end
