import IndirectMultipliers.AdaptiveContinuousRandom
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic

/-!
Finite product seed for a finite-horizon policy with an independently drawn
positive scale at each binary history. Each history is indexed by its depth
and a padded Boolean vector. The seed measure is the product of the supplied
probability measures on positive scales.
-/

open MeasureTheory
open ProbabilityTheory

namespace IndirectMultipliers.AdaptiveBinary

private theorem product_coordinate_law {ι : Type*} [Fintype ι]
    {α : Type*} [MeasurableSpace α]
    (κ : ι → Measure α) [∀ i, IsProbabilityMeasure (κ i)]
    (i : ι) :
    (Measure.pi κ).map (fun ω => ω i) = κ i := by
  classical
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply (measurable_pi_apply i) hs]
  have hset : (fun ω : ι → α => ω i) ⁻¹' s =
      Set.pi Set.univ (fun j => if j = i then s else Set.univ) := by
    ext ω
    simp [Set.mem_pi]
  rw [hset, Measure.pi_pi]
  simpa only [apply_ite, measure_univ] using
    (Fintype.prod_ite_eq' i (fun j => κ j s))

private theorem product_coordinates_independent {ι : Type*} [Fintype ι]
    {α : Type*} [MeasurableSpace α]
    (κ : ι → Measure α) [∀ i, IsProbabilityMeasure (κ i)] :
    iIndepFun (fun i (ω : ι → α) => ω i) (Measure.pi κ) := by
  apply (iIndepFun_iff_map_fun_eq_pi_map
    (μ := Measure.pi κ) (f := fun i (ω : ι → α) => ω i)
    (fun i => (measurable_pi_apply i).aemeasurable)).2
  simp only [product_coordinate_law κ]
  exact Measure.map_id

/-- All possible binary histories up to a finite horizon have a finite
index: the depth and a Boolean vector padded after the actual history. -/
abbrev ScaleNode (n : ℕ) := Fin n × (Fin n → Bool)

def historyBits (n : ℕ) (h : List Bool) : Fin n → Bool :=
  fun i => h.getD i.val false

def historyNode {n : ℕ} (h : List Bool) (hh : h.length < n) :
    ScaleNode n :=
  (⟨h.length, hh⟩, historyBits n h)

theorem historyNode_injective {n : ℕ} {h₁ h₂ : List Bool}
    (hh₁ : h₁.length < n) (hh₂ : h₂.length < n)
    (heq : historyNode h₁ hh₁ = historyNode h₂ hh₂) :
    h₁ = h₂ := by
  have hlen : h₁.length = h₂.length :=
    congrArg (fun x : ScaleNode n => x.1.val) heq
  have hbits : historyBits n h₁ = historyBits n h₂ :=
    congrArg (fun x : ScaleNode n => x.2) heq
  apply List.ext_getElem hlen
  intro i hi₁ hi₂
  have hiN : i < n := lt_trans hi₁ hh₁
  have hb := congrFun hbits ⟨i, hiN⟩
  simpa [historyBits, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] using hb

/-- A finite product of all counterfactual per-history scale draws. -/
noncomputable def scaleSeedLaw {n : ℕ}
    (κ : ScaleNode n → Measure (Set.Ioi (0 : ℝ))) :
    Measure (ScaleNode n → Set.Ioi (0 : ℝ)) := Measure.pi κ

theorem scaleSeedLaw_isProbabilityMeasure {n : ℕ}
    (κ : ScaleNode n → Measure (Set.Ioi (0 : ℝ)))
    [∀ i, IsProbabilityMeasure (κ i)] :
    IsProbabilityMeasure (scaleSeedLaw κ) := by
  unfold scaleSeedLaw
  infer_instance

theorem scaleSeedLaw_independent {n : ℕ}
    (κ : ScaleNode n → Measure (Set.Ioi (0 : ℝ)))
    [∀ i, IsProbabilityMeasure (κ i)] :
    iIndepFun (fun i (ω : ScaleNode n → Set.Ioi (0 : ℝ)) => ω i)
      (scaleSeedLaw κ) := by
  exact product_coordinates_independent κ

/-- The scale at a history is the corresponding seed coordinate. The
default is used only beyond the stated horizon. -/
noncomputable def scaleFromHistorySeed {n : ℕ}
    (ω : ScaleNode n → Set.Ioi (0 : ℝ)) (h : List Bool) : ℝ :=
  if hh : h.length < n then (ω (historyNode h hh) : ℝ) else 1

theorem scaleFromHistorySeed_pos {n : ℕ}
    (ω : ScaleNode n → Set.Ioi (0 : ℝ)) (h : List Bool) :
    0 < scaleFromHistorySeed ω h := by
  unfold scaleFromHistorySeed
  split_ifs with hh
  · exact (ω (historyNode h hh)).property
  · norm_num

theorem scaleFromHistorySeed_measurable {n : ℕ} (h : List Bool) :
    Measurable (fun ω : ScaleNode n → Set.Ioi (0 : ℝ) =>
      scaleFromHistorySeed ω h) := by
  unfold scaleFromHistorySeed
  split_ifs with hh
  · exact measurable_subtype_coe.comp (measurable_pi_apply _)
  · exact measurable_const

theorem scaleFromHistorySeed_law {n : ℕ}
    (κ : ScaleNode n → Measure (Set.Ioi (0 : ℝ)))
    [∀ i, IsProbabilityMeasure (κ i)]
    (h : List Bool) (hh : h.length < n) :
    (scaleSeedLaw κ).map
      (fun ω => ω (historyNode h hh)) = κ (historyNode h hh) := by
  exact product_coordinate_law κ (historyNode h hh)

/-- The full finite-horizon deterministic policy tree exposed by a seed
containing every history's positive scale draw. -/
noncomputable def treeFromScaleSeed {n : ℕ}
    (ω : ScaleNode n → Set.Ioi (0 : ℝ)) : PositivePolicyTree n :=
  treeFromSeed scaleFromHistorySeed scaleFromHistorySeed_pos n ω []

end IndirectMultipliers.AdaptiveBinary
