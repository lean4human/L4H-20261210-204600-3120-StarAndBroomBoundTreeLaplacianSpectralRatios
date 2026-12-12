import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Combinatorics.SimpleGraph.Star

def wishpool_target_prop : Prop :=
  let lapEig {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (i : Fin n) : ℝ :=
    Matrix.IsHermitian.eigenvalues₀ (G.isHermitian_lapMatrix ℝ)
      (Fin.cast (Fintype.card_fin n).symm i)
  let spectralRatio {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℝ :=
    if h : 2 ≤ n then lapEig G ⟨0, by omega⟩ / lapEig G ⟨n - 2, by omega⟩ else 0
  let broom (n t : ℕ) : SimpleGraph (Fin n) :=
    SimpleGraph.fromRel fun i j : Fin n =>
      (i.val = 0 ∧ 1 ≤ j.val ∧ j.val ≤ t + 1) ∨ (t + 1 ≤ i.val ∧ i.val + 1 = j.val)
  let broomAdjDecidable (n t : ℕ) : DecidableRel (broom n t).Adj := by
    change DecidableRel (SimpleGraph.fromRel (fun i j : Fin n =>
      (i.val = 0 ∧ 1 ≤ j.val ∧ j.val ≤ t + 1) ∨ (t + 1 ≤ i.val ∧ i.val + 1 = j.val))).Adj
    infer_instance
  let conjParam (n : ℕ) : ℕ := if n % 2 = 1 then (n - 3) / 2 else (n - 4) / 2
  ∀ (n : ℕ) (hn : 8 ≤ n) (T : SimpleGraph (Fin n)) [DecidableRel T.Adj], T.IsTree →
    let center : Fin n := ⟨0, by omega⟩
    let upperBroom := broom n (conjParam n)
    let treeRatio := spectralRatio T
    let starRatio := spectralRatio (SimpleGraph.starGraph center)
    let broomRatio := @spectralRatio n upperBroom (broomAdjDecidable n (conjParam n))
    starRatio ≤ treeRatio ∧
      treeRatio ≤ broomRatio ∧
      (treeRatio = starRatio ↔ Nonempty (T ≃g SimpleGraph.starGraph center)) ∧
      (treeRatio = broomRatio ↔ Nonempty (T ≃g upperBroom))
