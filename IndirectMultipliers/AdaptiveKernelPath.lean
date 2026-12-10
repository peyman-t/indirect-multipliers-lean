import IndirectMultipliers.AdaptiveKernelSeed
import Mathlib.Probability.Integration

/-!
Path probabilities under independent per-history scale kernels. This module
identifies the probability of each fixed Boolean observation path after
integrating over the finite product seed with the product of the sequential
one-step kernel mixtures.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace IndirectMultipliers.AdaptiveBinary

/-- The Boolean history preceding step `i` along a fixed length-`n` path. -/
def pathPrefix {n : ℕ} (v : Fin n → Bool) (i : Fin n) : List Bool :=
  (List.ofFn v).take i.val

theorem pathPrefix_length {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    (pathPrefix v i).length = i.val := by
  simp [pathPrefix, Nat.min_eq_left (Nat.le_of_lt i.isLt)]

theorem pathPrefix_succ {n : ℕ} (v : Fin (n + 1) → Bool)
    (i : Fin n) :
    pathPrefix v i.succ = v 0 :: pathPrefix (Fin.tail v) i := by
  simp [pathPrefix, List.ofFn_succ, Fin.tail]
  rfl

/-- The scale coordinate used at step `i` of path `v`. -/
def pathNode {n : ℕ} (v : Fin n → Bool) (i : Fin n) : ScaleNode n :=
  historyNode (pathPrefix v i) (by simp [pathPrefix_length, i.isLt])

theorem pathNode_fst {n : ℕ} (v : Fin n → Bool) (i : Fin n) :
    (pathNode v i).1 = i := by
  apply Fin.ext
  simp [pathNode, historyNode, pathPrefix_length]

theorem pathNode_injective {n : ℕ} (v : Fin n → Bool) :
    Function.Injective (pathNode v) := by
  intro i j hij
  have h := congrArg Prod.fst hij
  simpa [pathNode_fst] using h

/-- Lexicographic list of all length-`n` Boolean observation paths. -/
def binaryPaths : (n : ℕ) → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
      (binaryPaths n).map (false :: ·) ++
        (binaryPaths n).map (true :: ·)

/-- The paired probability of one path in a fixed policy tree. The recursive
definition follows the same left/right order as `pairedWeights`. -/
noncomputable def pathPair : {n : ℕ} → PositivePolicyTree n →
    List Bool → ℝ → ℝ → ℝ × ℝ
  | _, .leaf, _, _, _ => (1, 1)
  | _, .node β _ zero _, false :: rest, q, δ =>
      let w := pathPair zero rest q δ
      ((1 - markProb β q) * w.1,
        (1 - markProb β (q + δ)) * w.2)
  | _, .node β _ _ one, true :: rest, q, δ =>
      let w := pathPair one rest q δ
      (markProb β q * w.1,
        markProb β (q + δ) * w.2)
  | _, .node _ _ _ _, [], _, _ => (0, 0)

theorem pairedWeights_eq_binaryPaths_map (tree : PositivePolicyTree n)
    (q δ : ℝ) :
    pairedWeights tree q δ =
      (binaryPaths n).map (fun v => pathPair tree v q δ) := by
  induction tree with
  | leaf => rfl
  | node β hβ zero one ihzero ihone =>
      simp [pairedWeights, binaryPaths, pathPair, ihzero, ihone,
        List.map_append, List.map_map, Function.comp_def]
      change
        (((binaryPaths _).map (fun v => pathPair zero v q δ)).map
          (fun w => ((1 - markProb β q) * w.1,
            (1 - markProb β (q + δ)) * w.2))) ++
        (((binaryPaths _).map (fun v => pathPair one v q δ)).map
          (fun w => (markProb β q * w.1,
            markProb β (q + δ) * w.2))) = _
      simp [List.map_map, Function.comp_def]

private noncomputable def branchReal (b : Bool) (β q : ℝ) : ℝ :=
  if b then markProb β q else 1 - markProb β q

private noncomputable def seededRealPathMassAt {N n : ℕ}
    (ω : ScaleNode N → Set.Ioi (0 : ℝ)) (h : List Bool)
    (v : Fin n → Bool) (q : ℝ) : ℝ :=
  ∏ i : Fin n,
    branchReal (v i) (scaleFromHistorySeed ω (h ++ pathPrefix v i)) q

private theorem seededRealPathMassAt_succ {N n : ℕ}
    (ω : ScaleNode N → Set.Ioi (0 : ℝ)) (h : List Bool)
    (v : Fin (n + 1) → Bool) (q : ℝ) :
    seededRealPathMassAt ω h v q =
      branchReal (v 0) (scaleFromHistorySeed ω h) q *
        seededRealPathMassAt ω (h ++ [v 0]) (Fin.tail v) q := by
  unfold seededRealPathMassAt
  rw [Fin.prod_univ_succ]
  congr 1
  · simp [pathPrefix]
  · apply Finset.prod_congr rfl
    intro i hi
    simp [pathPrefix_succ, Fin.tail, List.append_assoc]

private theorem pathPair_treeFromSeed {N : ℕ}
    (ω : ScaleNode N → Set.Ioi (0 : ℝ)) (q δ : ℝ) :
    ∀ (n : ℕ) (h : List Bool) (v : Fin n → Bool),
      (pathPair (treeFromSeed scaleFromHistorySeed
          scaleFromHistorySeed_pos n ω h) (List.ofFn v) q δ).1 =
          seededRealPathMassAt ω h v q ∧
      (pathPair (treeFromSeed scaleFromHistorySeed
          scaleFromHistorySeed_pos n ω h) (List.ofFn v) q δ).2 =
          seededRealPathMassAt ω h v (q + δ) := by
  intro n
  induction n with
  | zero =>
      intro h v
      simp [treeFromSeed, pathPair, seededRealPathMassAt]
  | succ n ih =>
      intro h v
      have htail : (fun i : Fin n => v i.succ) = Fin.tail v := by
        funext i
        rfl
      have hrecFalse := ih (h ++ [false]) (Fin.tail v)
      have hrecTrue := ih (h ++ [true]) (Fin.tail v)
      cases hv : v 0
      · constructor
        · rw [seededRealPathMassAt_succ]
          simp [treeFromSeed, pathPair, List.ofFn_succ, hv,
            branchReal, htail, hrecFalse.1]
        · rw [seededRealPathMassAt_succ]
          simp [treeFromSeed, pathPair, List.ofFn_succ, hv,
            branchReal, htail, hrecFalse.2]
      · constructor
        · rw [seededRealPathMassAt_succ]
          simp [treeFromSeed, pathPair, List.ofFn_succ, hv,
            branchReal, htail, hrecTrue.1]
        · rw [seededRealPathMassAt_succ]
          simp [treeFromSeed, pathPair, List.ofFn_succ, hv,
            branchReal, htail, hrecTrue.2]

/-- One conditional Bernoulli path factor, embedded in `ℝ≥0∞`. -/
noncomputable def branchFactor (b : Bool) (scale : Set.Ioi (0 : ℝ))
    (q : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (if b then markProb (scale : ℝ) q
    else 1 - markProb (scale : ℝ) q)

private theorem branchReal_nonneg (b : Bool)
    (scale : Set.Ioi (0 : ℝ)) (q : ℝ) (hq : 0 < q) :
    0 ≤ branchReal b (scale : ℝ) q := by
  cases b
  · unfold branchReal
    simp only [Bool.false_eq_true, ite_false]
    exact sub_nonneg.mpr (markProb_lt_one (scale : ℝ) q).le
  · unfold branchReal
    simp only [ite_true]
    exact (markProb_pos (scale : ℝ) q scale.property hq).le

theorem branchFactor_measurable (b : Bool) (q : ℝ) :
    Measurable (fun scale : Set.Ioi (0 : ℝ) =>
      branchFactor b scale q) := by
  cases b
  · change Measurable (fun scale : Set.Ioi (0 : ℝ) =>
      ENNReal.ofReal (1 - markProb (scale : ℝ) q))
    unfold markProb
    fun_prop
  · change Measurable (fun scale : Set.Ioi (0 : ℝ) =>
      ENNReal.ofReal (markProb (scale : ℝ) q))
    unfold markProb
    fun_prop

/-- Probability of a fixed path conditional on the full scale seed. -/
noncomputable def seededPathMass {n : ℕ}
    (ω : ScaleNode n → Set.Ioi (0 : ℝ))
    (v : Fin n → Bool) (q : ℝ) : ℝ≥0∞ :=
  ∏ i : Fin n, branchFactor (v i) (ω (pathNode v i)) q

/-- Probability of the same path under the sequential scale kernels. -/
noncomputable def kernelPathMass {n : ℕ}
    (κ : ScaleNode n → Measure (Set.Ioi (0 : ℝ)))
    (v : Fin n → Bool) (q : ℝ) : ℝ≥0∞ :=
  ∏ i : Fin n, ∫⁻ scale, branchFactor (v i) scale q ∂κ (pathNode v i)

private theorem seededRealPathMassAt_root {n : ℕ}
    (ω : ScaleNode n → Set.Ioi (0 : ℝ))
    (v : Fin n → Bool) (q : ℝ) :
    seededRealPathMassAt ω [] v q =
      ∏ i : Fin n, branchReal (v i) (ω (pathNode v i) : ℝ) q := by
  unfold seededRealPathMassAt
  apply Finset.prod_congr rfl
  intro i hi
  have hlen : (pathPrefix v i).length < n := by
    rw [pathPrefix_length]
    exact i.isLt
  simp [scaleFromHistorySeed, pathNode, hlen]

/-- The explicit product path weight is exactly the corresponding entry in
the finite policy tree's path-weight list, after embedding in `ℝ≥0∞`. -/
theorem pathPair_seededPathMass {n : ℕ}
    (ω : ScaleNode n → Set.Ioi (0 : ℝ))
    (v : Fin n → Bool) (q δ : ℝ)
    (hq : 0 < q) (hδ : 0 < δ) :
    ENNReal.ofReal
      ((pathPair (treeFromScaleSeed ω) (List.ofFn v) q δ).1) =
        seededPathMass ω v q ∧
    ENNReal.ofReal
      ((pathPair (treeFromScaleSeed ω) (List.ofFn v) q δ).2) =
        seededPathMass ω v (q + δ) := by
  have hpair := pathPair_treeFromSeed ω q δ n [] v
  have hq' : 0 < q + δ := add_pos hq hδ
  constructor
  · rw [show treeFromScaleSeed ω =
        treeFromSeed scaleFromHistorySeed scaleFromHistorySeed_pos n ω [] from rfl,
      hpair.1, seededRealPathMassAt_root]
    rw [ENNReal.ofReal_prod_of_nonneg]
    · rfl
    · intro i hi
      exact branchReal_nonneg (v i) (ω (pathNode v i)) q hq
  · rw [show treeFromScaleSeed ω =
        treeFromSeed scaleFromHistorySeed scaleFromHistorySeed_pos n ω [] from rfl,
      hpair.2, seededRealPathMassAt_root]
    rw [ENNReal.ofReal_prod_of_nonneg]
    · rfl
    · intro i hi
      exact branchReal_nonneg (v i) (ω (pathNode v i)) (q + δ) hq'

theorem binaryPaths_length (n : ℕ) :
    ∀ v ∈ binaryPaths n, v.length = n := by
  induction n with
  | zero => simp [binaryPaths]
  | succ n ih =>
      intro v hv
      simp only [binaryPaths, List.mem_append, List.mem_map] at hv
      rcases hv with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
      · simp [ih u hu]
      · simp [ih u hu]

private theorem measurable_pathPair_treeFromSeed {N : ℕ}
    (q δ : ℝ) :
    ∀ (n : ℕ) (h : List Bool) (v : List Bool), v.length = n →
      Measurable (fun ω : ScaleNode N → Set.Ioi (0 : ℝ) =>
        (pathPair (treeFromSeed scaleFromHistorySeed
          scaleFromHistorySeed_pos n ω h) v q δ).1) ∧
      Measurable (fun ω : ScaleNode N → Set.Ioi (0 : ℝ) =>
        (pathPair (treeFromSeed scaleFromHistorySeed
          scaleFromHistorySeed_pos n ω h) v q δ).2) := by
  intro n
  induction n with
  | zero =>
      intro h v hv
      have hv0 : v = [] := List.length_eq_zero_iff.mp hv
      subst v
      constructor <;> exact measurable_const
  | succ n ih =>
      intro h v hv
      cases v with
      | nil => simp at hv
      | cons b rest =>
          have hrest : rest.length = n := by simpa using hv
          have hscale := scaleFromHistorySeed_measurable (n := N) h
          have hp : Measurable (fun ω : ScaleNode N → Set.Ioi (0 : ℝ) =>
              markProb (scaleFromHistorySeed ω h) q) := by
            unfold markProb
            fun_prop
          have hr : Measurable (fun ω : ScaleNode N → Set.Ioi (0 : ℝ) =>
              markProb (scaleFromHistorySeed ω h) (q + δ)) := by
            unfold markProb
            fun_prop
          cases b
          · have hrec := ih (h ++ [false]) rest hrest
            constructor
            · change Measurable (fun ω =>
                (1 - markProb (scaleFromHistorySeed ω h) q) *
                  (pathPair (treeFromSeed scaleFromHistorySeed
                    scaleFromHistorySeed_pos n ω (h ++ [false]))
                    rest q δ).1)
              exact (measurable_const.sub hp).mul hrec.1
            · change Measurable (fun ω =>
                (1 - markProb (scaleFromHistorySeed ω h) (q + δ)) *
                  (pathPair (treeFromSeed scaleFromHistorySeed
                    scaleFromHistorySeed_pos n ω (h ++ [false]))
                    rest q δ).2)
              exact (measurable_const.sub hr).mul hrec.2
          · have hrec := ih (h ++ [true]) rest hrest
            constructor
            · change Measurable (fun ω =>
                markProb (scaleFromHistorySeed ω h) q *
                  (pathPair (treeFromSeed scaleFromHistorySeed
                    scaleFromHistorySeed_pos n ω (h ++ [true]))
                    rest q δ).1)
              exact hp.mul hrec.1
            · change Measurable (fun ω =>
                markProb (scaleFromHistorySeed ω h) (q + δ) *
                  (pathPair (treeFromSeed scaleFromHistorySeed
                    scaleFromHistorySeed_pos n ω (h ++ [true]))
                    rest q δ).2)
              exact hr.mul hrec.2

private theorem measurable_list_map_sum {α Ω : Type*}
    [MeasurableSpace Ω] (l : List α) (f : α → Ω → ℝ)
    (hf : ∀ a ∈ l, Measurable (f a)) :
    Measurable (fun ω => (l.map (fun a => f a ω)).sum) := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      have ha := hf a (by simp)
      have hrest := ih (fun b hb => hf b (by simp [hb]))
      simpa using ha.add hrest

/-- KL of the seeded finite experiment is automatically measurable from
the measurable positive-scale coordinates. -/
theorem history_kernel_pathKL_measurable {n : ℕ}
    (q δ : ℝ) :
    Measurable (fun ω : ScaleNode n → Set.Ioi (0 : ℝ) =>
      pathKL (pairedWeights (treeFromScaleSeed ω) q δ)) := by
  have hEq (ω : ScaleNode n → Set.Ioi (0 : ℝ)) :
      pathKL (pairedWeights (treeFromScaleSeed ω) q δ) =
        ((binaryPaths n).map (fun v =>
          let w := pathPair (treeFromScaleSeed ω) v q δ
          w.1 * Real.log (w.1 / w.2))).sum := by
    rw [pairedWeights_eq_binaryPaths_map]
    unfold pathKL
    simp only [List.map_map, Function.comp_def]
    rfl
  simp_rw [hEq]
  apply measurable_list_map_sum
  intro v hv
  have hpair := measurable_pathPair_treeFromSeed (N := n) q δ n [] v
    (binaryPaths_length n v hv)
  have h1 : Measurable (fun ω : ScaleNode n → Set.Ioi (0 : ℝ) =>
      (pathPair (treeFromScaleSeed ω) v q δ).1) := by
    simpa [treeFromScaleSeed] using hpair.1
  have h2 : Measurable (fun ω : ScaleNode n → Set.Ioi (0 : ℝ) =>
      (pathPair (treeFromScaleSeed ω) v q δ).2) := by
    simpa [treeFromScaleSeed] using hpair.2
  exact h1.mul ((h1.div h2).log)

/-- An estimator assigns an output to each finite binary observation path,
possibly using the same independent scale seed. -/
def estimatesFromPaths {n : ℕ}
    (estimate : (ScaleNode n → Set.Ioi (0 : ℝ)) → List Bool → ℝ)
    (ω : ScaleNode n → Set.Ioi (0 : ℝ)) : List ℝ :=
  (binaryPaths n).map (estimate ω)

private theorem filter_map_sum_eq {α : Type*} (l : List α)
    (p : α → Bool) (f : α → ℝ) :
    ((l.filter p).map f).sum =
      (l.map (fun x => if p x then f x else 0)).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
      by_cases ha : p a = true <;> simp [ha, ih]

private theorem accepted_mass_formula {n : ℕ}
    (tree : PositivePolicyTree n) (q δ threshold : ℝ)
    (estimate : List Bool → ℝ) :
    pmass (acceptedWeights (pairedWeights tree q δ)
      ((binaryPaths n).map estimate) threshold) =
      ((binaryPaths n).map (fun v =>
        if estimate v < threshold then (pathPair tree v q δ).1 else 0)).sum ∧
    qmass (acceptedWeights (pairedWeights tree q δ)
      ((binaryPaths n).map estimate) threshold) =
      ((binaryPaths n).map (fun v =>
        if estimate v < threshold then (pathPair tree v q δ).2 else 0)).sum := by
  rw [pairedWeights_eq_binaryPaths_map]
  constructor
  · unfold pmass acceptedWeights
    rw [List.zip_map']
    simp only [List.map_map, Function.comp_def]
    rw [filter_map_sum_eq]
    simp [List.map_map, Function.comp_def, accepts]
  · unfold qmass acceptedWeights
    rw [List.zip_map']
    simp only [List.map_map, Function.comp_def]
    rw [filter_map_sum_eq]
    simp [List.map_map, Function.comp_def, accepts]

/-- A measurable pathwise estimator gives measurable test probabilities
under the finite scale-kernel seed. -/
theorem accepted_mass_measurable {n : ℕ}
    (q δ threshold : ℝ)
    (estimate : (ScaleNode n → Set.Ioi (0 : ℝ)) → List Bool → ℝ)
    (hest : ∀ v, Measurable (fun ω => estimate ω v)) :
    Measurable (fun ω : ScaleNode n → Set.Ioi (0 : ℝ) =>
      pmass (acceptedWeights (pairedWeights (treeFromScaleSeed ω) q δ)
        (estimatesFromPaths estimate ω) threshold)) ∧
    Measurable (fun ω : ScaleNode n → Set.Ioi (0 : ℝ) =>
      qmass (acceptedWeights (pairedWeights (treeFromScaleSeed ω) q δ)
        (estimatesFromPaths estimate ω) threshold)) := by
  let P : (ScaleNode n → Set.Ioi (0 : ℝ)) → ℝ := fun ω =>
    ((binaryPaths n).map (fun v =>
      if estimate ω v < threshold then
        (pathPair (treeFromScaleSeed ω) v q δ).1 else 0)).sum
  let Q : (ScaleNode n → Set.Ioi (0 : ℝ)) → ℝ := fun ω =>
    ((binaryPaths n).map (fun v =>
      if estimate ω v < threshold then
        (pathPair (treeFromScaleSeed ω) v q δ).2 else 0)).sum
  have hP : Measurable P := by
    apply measurable_list_map_sum
    intro v hv
    have hpair := measurable_pathPair_treeFromSeed (N := n) q δ n [] v
      (binaryPaths_length n v hv)
    have hweight : Measurable (fun ω : ScaleNode n → Set.Ioi (0 : ℝ) =>
        (pathPair (treeFromScaleSeed ω) v q δ).1) := by
      simpa [treeFromScaleSeed] using hpair.1
    exact Measurable.ite (measurableSet_lt (hest v) measurable_const)
      hweight measurable_const
  have hQ : Measurable Q := by
    apply measurable_list_map_sum
    intro v hv
    have hpair := measurable_pathPair_treeFromSeed (N := n) q δ n [] v
      (binaryPaths_length n v hv)
    have hweight : Measurable (fun ω : ScaleNode n → Set.Ioi (0 : ℝ) =>
        (pathPair (treeFromScaleSeed ω) v q δ).2) := by
      simpa [treeFromScaleSeed] using hpair.2
    exact Measurable.ite (measurableSet_lt (hest v) measurable_const)
      hweight measurable_const
  constructor
  · have heq : (fun ω : ScaleNode n → Set.Ioi (0 : ℝ) =>
        pmass (acceptedWeights (pairedWeights (treeFromScaleSeed ω) q δ)
          (estimatesFromPaths estimate ω) threshold)) = P := by
      funext ω
      exact (accepted_mass_formula (treeFromScaleSeed ω) q δ threshold
        (estimate ω)).1
    rw [heq]
    exact hP
  · have heq : (fun ω : ScaleNode n → Set.Ioi (0 : ℝ) =>
        qmass (acceptedWeights (pairedWeights (treeFromScaleSeed ω) q δ)
          (estimatesFromPaths estimate ω) threshold)) = Q := by
      funext ω
      exact (accepted_mass_formula (treeFromScaleSeed ω) q δ threshold
        (estimate ω)).2
    rw [heq]
    exact hQ

private theorem good_mass_formula {n : ℕ}
    (tree : PositivePolicyTree n) (q δ ε : ℝ)
    (estimate : List Bool → ℝ) :
    goodPWeight (pairedWeights tree q δ)
      ((binaryPaths n).map estimate) q ε =
      ((binaryPaths n).map (fun v =>
        if |estimate v - q| ≤ ε then (pathPair tree v q δ).1 else 0)).sum ∧
    goodQWeight (pairedWeights tree q δ)
      ((binaryPaths n).map estimate) q δ ε =
      ((binaryPaths n).map (fun v =>
        if |estimate v - (q + δ)| ≤ ε then
          (pathPair tree v q δ).2 else 0)).sum := by
  rw [pairedWeights_eq_binaryPaths_map]
  constructor
  · unfold goodPWeight
    rw [List.zip_map']
    rw [filter_map_sum_eq]
    simp [List.map_map, Function.comp_def]
  · unfold goodQWeight
    rw [List.zip_map']
    rw [filter_map_sum_eq]
    simp [List.map_map, Function.comp_def]

/-- Success probabilities for a measurable pathwise estimator are measurable
under the product-seed realization of the scale kernels. -/
theorem good_mass_measurable {n : ℕ}
    (q δ ε : ℝ)
    (estimate : (ScaleNode n → Set.Ioi (0 : ℝ)) → List Bool → ℝ)
    (hest : ∀ v, Measurable (fun ω => estimate ω v)) :
    Measurable (fun ω : ScaleNode n → Set.Ioi (0 : ℝ) =>
      goodPWeight (pairedWeights (treeFromScaleSeed ω) q δ)
        (estimatesFromPaths estimate ω) q ε) ∧
    Measurable (fun ω : ScaleNode n → Set.Ioi (0 : ℝ) =>
      goodQWeight (pairedWeights (treeFromScaleSeed ω) q δ)
        (estimatesFromPaths estimate ω) q δ ε) := by
  let P : (ScaleNode n → Set.Ioi (0 : ℝ)) → ℝ := fun ω =>
    ((binaryPaths n).map (fun v =>
      if |estimate ω v - q| ≤ ε then
        (pathPair (treeFromScaleSeed ω) v q δ).1 else 0)).sum
  let Q : (ScaleNode n → Set.Ioi (0 : ℝ)) → ℝ := fun ω =>
    ((binaryPaths n).map (fun v =>
      if |estimate ω v - (q + δ)| ≤ ε then
        (pathPair (treeFromScaleSeed ω) v q δ).2 else 0)).sum
  have hP : Measurable P := by
    apply measurable_list_map_sum
    intro v hv
    have hpair := measurable_pathPair_treeFromSeed (N := n) q δ n [] v
      (binaryPaths_length n v hv)
    have hweight : Measurable (fun ω : ScaleNode n → Set.Ioi (0 : ℝ) =>
        (pathPair (treeFromScaleSeed ω) v q δ).1) := by
      simpa [treeFromScaleSeed] using hpair.1
    have hset : MeasurableSet
        {ω : ScaleNode n → Set.Ioi (0 : ℝ) |
          |estimate ω v - q| ≤ ε} :=
      measurableSet_le
        (continuous_abs.measurable.comp ((hest v).sub measurable_const))
        measurable_const
    exact Measurable.ite hset hweight measurable_const
  have hQ : Measurable Q := by
    apply measurable_list_map_sum
    intro v hv
    have hpair := measurable_pathPair_treeFromSeed (N := n) q δ n [] v
      (binaryPaths_length n v hv)
    have hweight : Measurable (fun ω : ScaleNode n → Set.Ioi (0 : ℝ) =>
        (pathPair (treeFromScaleSeed ω) v q δ).2) := by
      simpa [treeFromScaleSeed] using hpair.2
    have hset : MeasurableSet
        {ω : ScaleNode n → Set.Ioi (0 : ℝ) |
          |estimate ω v - (q + δ)| ≤ ε} :=
      measurableSet_le
        (continuous_abs.measurable.comp ((hest v).sub measurable_const))
        measurable_const
    exact Measurable.ite hset hweight measurable_const
  constructor
  · have heq : (fun ω : ScaleNode n → Set.Ioi (0 : ℝ) =>
        goodPWeight (pairedWeights (treeFromScaleSeed ω) q δ)
          (estimatesFromPaths estimate ω) q ε) = P := by
      funext ω
      exact (good_mass_formula (treeFromScaleSeed ω) q δ ε
        (estimate ω)).1
    rw [heq]
    exact hP
  · have heq : (fun ω : ScaleNode n → Set.Ioi (0 : ℝ) =>
        goodQWeight (pairedWeights (treeFromScaleSeed ω) q δ)
          (estimatesFromPaths estimate ω) q δ ε) = Q := by
      funext ω
      exact (good_mass_formula (treeFromScaleSeed ω) q δ ε
        (estimate ω)).2
    rw [heq]
    exact hQ
/-- The finite product common seed reproduces the sequential kernel law
for every Boolean observation path, after the channel draws are integrated
out conditional on that seed. -/
theorem seededPathMass_integral_eq_kernelPathMass {n : ℕ}
    (κ : ScaleNode n → Measure (Set.Ioi (0 : ℝ)))
    [∀ i, IsProbabilityMeasure (κ i)]
    (v : Fin n → Bool) (q : ℝ) :
    (∫⁻ ω, seededPathMass ω v q ∂scaleSeedLaw κ) =
      kernelPathMass κ v q := by
  let X : Fin n → (ScaleNode n → Set.Ioi (0 : ℝ)) → ℝ≥0∞ :=
    fun i ω => branchFactor (v i) (ω (pathNode v i)) q
  have hIndep : iIndepFun X (scaleSeedLaw κ) := by
    have hcoord := (scaleSeedLaw_independent κ).precomp (pathNode_injective v)
    have hf : ∀ i : Fin n,
        Measurable (fun scale : Set.Ioi (0 : ℝ) =>
          branchFactor (v i) scale q) :=
      fun i => branchFactor_measurable (v i) q
    exact hcoord.comp (fun i => fun scale => branchFactor (v i) scale q) hf
  have hMeas : ∀ i, Measurable (X i) := by
    intro i
    exact (branchFactor_measurable (v i) q).comp
      (measurable_pi_apply (pathNode v i))
  have hprod := lintegral_prod_eq_prod_lintegral_of_indepFun
    (Finset.univ : Finset (Fin n)) X hIndep hMeas
  have hcoord (i : Fin n) :
      (∫⁻ ω, X i ω ∂scaleSeedLaw κ) =
      ∫⁻ scale, branchFactor (v i) scale q ∂κ (pathNode v i) := by
    have hm := scaleFromHistorySeed_law κ (pathPrefix v i)
      (by simp [pathPrefix_length, i.isLt])
    change (scaleSeedLaw κ).map (fun ω => ω (pathNode v i)) =
      κ (pathNode v i) at hm
    rw [← hm]
    exact (lintegral_map (branchFactor_measurable (v i) q)
      (measurable_pi_apply (pathNode v i))).symm
  simpa [seededPathMass, kernelPathMass, X, hcoord] using hprod

/-- The adaptive lower bound stated directly for an arbitrary finite
collection of positive-scale probability kernels indexed by binary
histories. The `accept` and `reject` lists are the two test cells for each
seeded experiment; the pathwise theorem above identifies their averaged
tree weights with the sequential kernel path law. -/
theorem history_scale_kernel_test_sample_lower {n : ℕ}
    (κ : ScaleNode n → Measure (Set.Ioi (0 : ℝ)))
    [∀ i, IsProbabilityMeasure (κ i)]
    (q δ : ℝ)
    (accept reject :
      (ScaleNode n → Set.Ioi (0 : ℝ)) → List (ℝ × ℝ))
    (hq : 0 < q) (hδ : 0 < δ) (hδq : δ ≤ q / 2)
    (hperm : ∀ ω, (accept ω ++ reject ω).Perm
      (pairedWeights (treeFromScaleSeed ω) q δ))
    (hMeasP : Measurable (fun ω => pmass (accept ω)))
    (hMeasQ : Measurable (fun ω => qmass (accept ω)))
    (hP : (3 / 4 : ℝ) ≤ ∫ ω, pmass (accept ω) ∂scaleSeedLaw κ)
    (hQ : (∫ ω, qmass (accept ω) ∂scaleSeedLaw κ) ≤
      (1 / 4 : ℝ)) :
    q ^ 2 / (2 * Real.sqrt 6 * δ ^ 2) ≤ (n : ℝ) := by
  letI : IsProbabilityMeasure (scaleSeedLaw κ) :=
    scaleSeedLaw_isProbabilityMeasure κ
  exact randomized_seed_test_sample_lower_measurable
    (scaleSeedLaw κ) treeFromScaleSeed q δ accept reject
    hq hδ hδq hperm (history_kernel_pathKL_measurable q δ)
    hMeasP hMeasQ hP hQ

/-- Fully measurable fixed-budget estimator lower bound for arbitrary
independently randomized positive scales at each finite binary history.
The estimator may use the scale seed and the observed Boolean path. -/
theorem history_scale_kernel_estimator_sample_lower {n : ℕ}
    (κ : ScaleNode n → Measure (Set.Ioi (0 : ℝ)))
    [∀ i, IsProbabilityMeasure (κ i)]
    (q δ ε : ℝ)
    (estimate : (ScaleNode n → Set.Ioi (0 : ℝ)) → List Bool → ℝ)
    (hest : ∀ v, Measurable (fun ω => estimate ω v))
    (hq : 0 < q) (hδ : 0 < δ) (hδq : δ ≤ q / 2)
    (hsep : 2 * ε < δ)
    (hSuccP : (3 / 4 : ℝ) ≤ ∫ ω,
      goodPWeight (pairedWeights (treeFromScaleSeed ω) q δ)
        (estimatesFromPaths estimate ω) q ε ∂scaleSeedLaw κ)
    (hSuccQ : (3 / 4 : ℝ) ≤ ∫ ω,
      goodQWeight (pairedWeights (treeFromScaleSeed ω) q δ)
        (estimatesFromPaths estimate ω) q δ ε ∂scaleSeedLaw κ) :
    q ^ 2 / (2 * Real.sqrt 6 * δ ^ 2) ≤ (n : ℝ) := by
  letI : IsProbabilityMeasure (scaleSeedLaw κ) :=
    scaleSeedLaw_isProbabilityMeasure κ
  have hlen (ω : ScaleNode n → Set.Ioi (0 : ℝ)) :
      (pairedWeights (treeFromScaleSeed ω) q δ).length ≤
        (estimatesFromPaths estimate ω).length := by
    rw [pairedWeights_eq_binaryPaths_map]
    simp [estimatesFromPaths]
  have hMeasAccept := accepted_mass_measurable q δ (q + δ / 2)
    estimate hest
  have hMeasGood := good_mass_measurable q δ ε estimate hest
  exact randomized_seed_estimator_sample_lower_measurable
    (scaleSeedLaw κ) treeFromScaleSeed q δ ε
    (estimatesFromPaths estimate) hq hδ hδq hsep hlen
    (history_kernel_pathKL_measurable q δ)
    hMeasAccept.1 hMeasAccept.2 hMeasGood.1 hMeasGood.2
    hSuccP hSuccQ

/-- Exact fixed-confidence lower constant for a measurable pathwise
estimator under arbitrary per-history positive-scale probability kernels. -/
theorem history_scale_kernel_fixed_confidence_lower {n : ℕ}
    (κ : ScaleNode n → Measure (Set.Ioi (0 : ℝ)))
    [∀ i, IsProbabilityMeasure (κ i)]
    (Q ε : ℝ)
    (estimate : (ScaleNode n → Set.Ioi (0 : ℝ)) → List Bool → ℝ)
    (hest : ∀ v, Measurable (fun ω => estimate ω v))
    (hQ : 0 < Q) (hε : 0 < ε) (hεQ : ε ≤ Q / 12)
    (hSuccP : (3 / 4 : ℝ) ≤ ∫ ω,
      goodPWeight
        (pairedWeights (treeFromScaleSeed ω) (Q / 2) (3 * ε))
        (estimatesFromPaths estimate ω) (Q / 2) ε ∂scaleSeedLaw κ)
    (hSuccQ : (3 / 4 : ℝ) ≤ ∫ ω,
      goodQWeight
        (pairedWeights (treeFromScaleSeed ω) (Q / 2) (3 * ε))
        (estimatesFromPaths estimate ω) (Q / 2) (3 * ε) ε
          ∂scaleSeedLaw κ) :
    Q ^ 2 / (72 * Real.sqrt 6 * ε ^ 2) ≤ (n : ℝ) := by
  have hbase := history_scale_kernel_estimator_sample_lower κ
    (Q / 2) (3 * ε) ε estimate hest
    (by linarith) (by positivity) (by linarith)
    (by linarith) hSuccP hSuccQ
  have hs : Real.sqrt 6 ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  have he : ε ≠ 0 := ne_of_gt hε
  have heq : (Q / 2) ^ 2 /
      (2 * Real.sqrt 6 * (3 * ε) ^ 2) =
      Q ^ 2 / (72 * Real.sqrt 6 * ε ^ 2) := by
    field_simp
    ring
  rw [heq] at hbase
  exact hbase

end IndirectMultipliers.AdaptiveBinary
