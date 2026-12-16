import Formal.RC163PhysicalRegret
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

set_option autoImplicit false
open scoped BigOperators ENNReal
open MeasureTheory

namespace RC168

/-- Countable trace averaging, with nonnegative trace contributions. -/
theorem countable_trace_average {S T : Type*} [MeasurableSpace S] [Countable T]
    (μ : Measure S) (a : T → S → ℝ≥0∞) (c : T → ℝ≥0∞)
    (ha : ∀ t, Measurable (a t)) :
    (∑' t, (∫⁻ s, a t s ∂μ) * c t) =
      ∫⁻ s, ∑' t, a t s * c t ∂μ := by
  rw [lintegral_tsum (fun t => ((ha t).mul measurable_const).aemeasurable)]
  apply tsum_congr
  intro t
  exact (lintegral_mul_const (c t) (ha t)).symm

/-- The expected contribution of a measurable finite representative. -/
theorem finite_pushforward {S D : Type*} [MeasurableSpace S] [MeasurableSpace D]
    [Fintype D] [MeasurableSingletonClass D] (μ : Measure S)
    (f : S → D) (hf : Measurable f) (g : D → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ s, g (f s) ∂μ) = ∑ d, g d * (Measure.map f μ) {d} := by
  rw [← lintegral_map hg hf, lintegral_fintype]

/-- Representative weights constitute a probability distribution. -/
theorem finite_pushforward_mass {S D : Type*} [MeasurableSpace S]
    [MeasurableSpace D] [Fintype D] [MeasurableSingletonClass D]
    (μ : Measure S) [IsProbabilityMeasure μ] (f : S → D) (hf : Measurable f) :
    (∑ d, (Measure.map f μ) {d}) = 1 := by
  have h := finite_pushforward μ f hf (fun _ => (1 : ℝ≥0∞)) measurable_const
  simpa using h.symm

/-- Reduction of countable trace contributions to finite weights when
    a measurable representative preserves the per-seed total almost surely. -/
theorem finite_reduction {S T D : Type*} [MeasurableSpace S] [Countable T]
    [MeasurableSpace D] [Fintype D] [MeasurableSingletonClass D]
    (μ : Measure S) (a : T → S → ℝ≥0∞) (c : T → ℝ≥0∞)
    (ha : ∀ t, Measurable (a t)) (f : S → D) (hf : Measurable f)
    (g : D → ℝ≥0∞) (hg : Measurable g)
    (he : ∀ᵐ s ∂μ, (∑' t, a t s * c t) = g (f s)) :
    (∑' t, (∫⁻ s, a t s ∂μ) * c t) =
      ∑ d, g d * (Measure.map f μ) {d} := by
  rw [countable_trace_average μ a c ha, lintegral_congr_ae he,
    finite_pushforward μ f hf g hg]

end RC168
