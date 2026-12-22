import BroomRatioSplit.High
import BroomRatioSplit.Low
import Batteries.Tactic.OpenPrivate

/-! Lin, Wang and Cai's Conjecture 5.4 fails at order 19, with the certificates checked row by row.

This restates `result` of the trureturing module `LinWangCaiBroomSpectralRatio` (5f1bb01d). The proof
repeats the trureturing proof from `certHigh_inv` to `result`. The only change is how the four
certificate identities are checked. `certHigh_inv`, `certHigh_factor`, `certLow_inv` and `certLow_factor`
are collected from the 76 row decisions of `BroomRatioSplit.High` and `BroomRatioSplit.Low`, instead of
four kernel decisions over all 361 entries. Definitions, the bounds for the broom with seven leaves and
the spectral lemmas are used from the trureturing module unchanged. -/

open Matrix
open D5.S3.Combinatorics.SpectralGraph.LinWangCaiBroomSpectralRatio
open private certHighU certHighV certHighD certHighM certHigh_positive certHigh_real
  certLowU certLowV certLowD certLowM certLow_positive certLow_real pd_of_rat_certificate
  lapEig_eq_eigenvalues eigenvalue_lt_of_posDef lap_second_gt_of_posDef lapEig_pos ratios_separated
  broom7_tree broom8_tree broom7_small_bound broom7_large_bound
  from D5.S3.Combinatorics.SpectralGraph.LinWangCaiBroomSpectralRatio

namespace BroomRatioSplit

theorem certHigh_inv : certHighU * certHighV = 1 := by
  ext i j
  have h : (certHighU * certHighV) i j - (1 : Matrix (Fin 19) (Fin 19) ℚ) i j = 0 := by
    fin_cases i
    exacts [High.inv_0 j, High.inv_1 j, High.inv_2 j, High.inv_3 j, High.inv_4 j, High.inv_5 j, High.inv_6 j,
      High.inv_7 j, High.inv_8 j, High.inv_9 j, High.inv_10 j, High.inv_11 j, High.inv_12 j,
      High.inv_13 j, High.inv_14 j, High.inv_15 j, High.inv_16 j, High.inv_17 j, High.inv_18 j]
  exact sub_eq_zero.mp h

theorem certHigh_factor : certHighM = certHighU * diagonal certHighD * certHighU.transpose := by
  have hc : ∀ i j : Fin 19, certHighM i j =
      ∑ k, certHighU i k * certHighD k * certHighU j k := by
    intro i j
    apply sub_eq_zero.mp
    fin_cases i
    exacts [High.fac_0 j, High.fac_1 j, High.fac_2 j, High.fac_3 j, High.fac_4 j, High.fac_5 j, High.fac_6 j,
      High.fac_7 j, High.fac_8 j, High.fac_9 j, High.fac_10 j, High.fac_11 j, High.fac_12 j,
      High.fac_13 j, High.fac_14 j, High.fac_15 j, High.fac_16 j, High.fac_17 j, High.fac_18 j]
  ext i j
  change certHighM i j = ∑ k, (certHighU * diagonal certHighD) i k * certHighU j k
  simp_rw [Matrix.mul_diagonal]
  exact hc i j

theorem certHigh_posDef : (certHighM.map (Rat.castHom ℝ)).PosDef :=
  pd_of_rat_certificate _ _ _ _ certHigh_inv certHigh_factor certHigh_positive

theorem certLow_inv : certLowU * certLowV = 1 := by
  ext i j
  have h : (certLowU * certLowV) i j - (1 : Matrix (Fin 19) (Fin 19) ℚ) i j = 0 := by
    fin_cases i
    exacts [Low.inv_0 j, Low.inv_1 j, Low.inv_2 j, Low.inv_3 j, Low.inv_4 j, Low.inv_5 j, Low.inv_6 j,
      Low.inv_7 j, Low.inv_8 j, Low.inv_9 j, Low.inv_10 j, Low.inv_11 j, Low.inv_12 j,
      Low.inv_13 j, Low.inv_14 j, Low.inv_15 j, Low.inv_16 j, Low.inv_17 j, Low.inv_18 j]
  exact sub_eq_zero.mp h

theorem certLow_factor : certLowM = certLowU * diagonal certLowD * certLowU.transpose := by
  have hc : ∀ i j : Fin 19, certLowM i j =
      ∑ k, certLowU i k * certLowD k * certLowU j k := by
    intro i j
    apply sub_eq_zero.mp
    fin_cases i
    exacts [Low.fac_0 j, Low.fac_1 j, Low.fac_2 j, Low.fac_3 j, Low.fac_4 j, Low.fac_5 j, Low.fac_6 j,
      Low.fac_7 j, Low.fac_8 j, Low.fac_9 j, Low.fac_10 j, Low.fac_11 j, Low.fac_12 j,
      Low.fac_13 j, Low.fac_14 j, Low.fac_15 j, Low.fac_16 j, Low.fac_17 j, Low.fac_18 j]
  ext i j
  change certLowM i j = ∑ k, (certLowU * diagonal certLowD) i k * certLowU j k
  simp_rw [Matrix.mul_diagonal]
  exact hc i j

theorem certLow_posDef : (certLowM.map (Rat.castHom ℝ)).PosDef :=
  pd_of_rat_certificate _ _ _ _ certLow_inv certLow_factor certLow_positive

theorem broom8_large_bound : lapEig (broom 19 8) 0 < 10014270/1000000 := by
  have hp := certHigh_posDef
  rw [certHigh_real] at hp
  rw [lapEig_eq_eigenvalues]
  exact eigenvalue_lt_of_posDef ((broom 19 8).isHermitian_lapMatrix ℝ) _ hp 0

theorem broom8_small_bound : 39388/1000000 < lapEig (broom 19 8) 17 := by
  have hp := certLow_posDef
  rw [certLow_real] at hp
  exact lap_second_gt_of_posDef (broom 19 8) broom8_tree.connected _ hp

theorem broom_ratio_strict : spectralRatio (broom 19 8) < spectralRatio (broom 19 7) :=
  ratios_separated (lapEig_pos _ broom7_tree.connected 17 (by decide))
    broom7_small_bound broom7_large_bound broom8_small_bound broom8_large_bound

theorem result : ¬ D5.S3.Combinatorics.SpectralGraph.LinWangCaiBroomSpectralRatio.claim := by
  intro h
  have hu := (h 19 (by decide) (broom 19 7) broom7_tree).2.1
  have hp : conjParam 19 = 8 := Nat.eight_eq_digitChar.mp rfl
  rw [hp] at hu
  exact (not_le_of_gt broom_ratio_strict) hu

end BroomRatioSplit
