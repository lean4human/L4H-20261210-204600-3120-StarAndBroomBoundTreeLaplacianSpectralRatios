import D5.S3.Combinatorics.SpectralGraph.LinWangCaiBroomSpectralRatio
import Batteries.Tactic.OpenPrivate

/-! Row checks for the rational certificate `certLow` of trureturing `LinWangCaiBroomSpectralRatio` (5f1bb01d).

Row `r` of `certLowU * certLowV = 1` and row `r` of the entrywise factorization
`certLowM i j = ∑ k, certLowU i k * certLowD k * certLowU j k` are each checked by one kernel decision,
stated as a difference equal to zero. -/

open Matrix
open D5.S3.Combinatorics.SpectralGraph.LinWangCaiBroomSpectralRatio
open private certLowU certLowV certLowD certLowM from D5.S3.Combinatorics.SpectralGraph.LinWangCaiBroomSpectralRatio

namespace BroomRatioSplit.Low

theorem inv_0 : ∀ j : Fin 19,
    (certLowU * certLowV) 0 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 0 j = 0 := by
  decide +kernel

theorem inv_1 : ∀ j : Fin 19,
    (certLowU * certLowV) 1 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 1 j = 0 := by
  decide +kernel

theorem inv_2 : ∀ j : Fin 19,
    (certLowU * certLowV) 2 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 2 j = 0 := by
  decide +kernel

theorem inv_3 : ∀ j : Fin 19,
    (certLowU * certLowV) 3 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 3 j = 0 := by
  decide +kernel

theorem inv_4 : ∀ j : Fin 19,
    (certLowU * certLowV) 4 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 4 j = 0 := by
  decide +kernel

theorem inv_5 : ∀ j : Fin 19,
    (certLowU * certLowV) 5 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 5 j = 0 := by
  decide +kernel

theorem inv_6 : ∀ j : Fin 19,
    (certLowU * certLowV) 6 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 6 j = 0 := by
  decide +kernel

theorem inv_7 : ∀ j : Fin 19,
    (certLowU * certLowV) 7 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 7 j = 0 := by
  decide +kernel

theorem inv_8 : ∀ j : Fin 19,
    (certLowU * certLowV) 8 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 8 j = 0 := by
  decide +kernel

theorem inv_9 : ∀ j : Fin 19,
    (certLowU * certLowV) 9 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 9 j = 0 := by
  decide +kernel

theorem inv_10 : ∀ j : Fin 19,
    (certLowU * certLowV) 10 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 10 j = 0 := by
  decide +kernel

theorem inv_11 : ∀ j : Fin 19,
    (certLowU * certLowV) 11 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 11 j = 0 := by
  decide +kernel

theorem inv_12 : ∀ j : Fin 19,
    (certLowU * certLowV) 12 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 12 j = 0 := by
  decide +kernel

theorem inv_13 : ∀ j : Fin 19,
    (certLowU * certLowV) 13 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 13 j = 0 := by
  decide +kernel

theorem inv_14 : ∀ j : Fin 19,
    (certLowU * certLowV) 14 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 14 j = 0 := by
  decide +kernel

theorem inv_15 : ∀ j : Fin 19,
    (certLowU * certLowV) 15 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 15 j = 0 := by
  decide +kernel

theorem inv_16 : ∀ j : Fin 19,
    (certLowU * certLowV) 16 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 16 j = 0 := by
  decide +kernel

theorem inv_17 : ∀ j : Fin 19,
    (certLowU * certLowV) 17 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 17 j = 0 := by
  decide +kernel

theorem inv_18 : ∀ j : Fin 19,
    (certLowU * certLowV) 18 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 18 j = 0 := by
  decide +kernel

theorem fac_0 : ∀ j : Fin 19,
    certLowM 0 j - ∑ k, certLowU 0 k * certLowD k * certLowU j k = 0 := by
  decide +kernel

theorem fac_1 : ∀ j : Fin 19,
    certLowM 1 j - ∑ k, certLowU 1 k * certLowD k * certLowU j k = 0 := by
  decide +kernel

theorem fac_2 : ∀ j : Fin 19,
    certLowM 2 j - ∑ k, certLowU 2 k * certLowD k * certLowU j k = 0 := by
  decide +kernel

theorem fac_3 : ∀ j : Fin 19,
    certLowM 3 j - ∑ k, certLowU 3 k * certLowD k * certLowU j k = 0 := by
  decide +kernel

theorem fac_4 : ∀ j : Fin 19,
    certLowM 4 j - ∑ k, certLowU 4 k * certLowD k * certLowU j k = 0 := by
  decide +kernel

theorem fac_5 : ∀ j : Fin 19,
    certLowM 5 j - ∑ k, certLowU 5 k * certLowD k * certLowU j k = 0 := by
  decide +kernel

theorem fac_6 : ∀ j : Fin 19,
    certLowM 6 j - ∑ k, certLowU 6 k * certLowD k * certLowU j k = 0 := by
  decide +kernel

theorem fac_7 : ∀ j : Fin 19,
    certLowM 7 j - ∑ k, certLowU 7 k * certLowD k * certLowU j k = 0 := by
  decide +kernel

theorem fac_8 : ∀ j : Fin 19,
    certLowM 8 j - ∑ k, certLowU 8 k * certLowD k * certLowU j k = 0 := by
  decide +kernel

theorem fac_9 : ∀ j : Fin 19,
    certLowM 9 j - ∑ k, certLowU 9 k * certLowD k * certLowU j k = 0 := by
  decide +kernel

theorem fac_10 : ∀ j : Fin 19,
    certLowM 10 j - ∑ k, certLowU 10 k * certLowD k * certLowU j k = 0 := by
  decide +kernel

theorem fac_11 : ∀ j : Fin 19,
    certLowM 11 j - ∑ k, certLowU 11 k * certLowD k * certLowU j k = 0 := by
  decide +kernel

theorem fac_12 : ∀ j : Fin 19,
    certLowM 12 j - ∑ k, certLowU 12 k * certLowD k * certLowU j k = 0 := by
  decide +kernel

theorem fac_13 : ∀ j : Fin 19,
    certLowM 13 j - ∑ k, certLowU 13 k * certLowD k * certLowU j k = 0 := by
  decide +kernel

theorem fac_14 : ∀ j : Fin 19,
    certLowM 14 j - ∑ k, certLowU 14 k * certLowD k * certLowU j k = 0 := by
  decide +kernel

theorem fac_15 : ∀ j : Fin 19,
    certLowM 15 j - ∑ k, certLowU 15 k * certLowD k * certLowU j k = 0 := by
  decide +kernel

theorem fac_16 : ∀ j : Fin 19,
    certLowM 16 j - ∑ k, certLowU 16 k * certLowD k * certLowU j k = 0 := by
  decide +kernel

theorem fac_17 : ∀ j : Fin 19,
    certLowM 17 j - ∑ k, certLowU 17 k * certLowD k * certLowU j k = 0 := by
  decide +kernel

theorem fac_18 : ∀ j : Fin 19,
    certLowM 18 j - ∑ k, certLowU 18 k * certLowD k * certLowU j k = 0 := by
  decide +kernel

end BroomRatioSplit.Low
