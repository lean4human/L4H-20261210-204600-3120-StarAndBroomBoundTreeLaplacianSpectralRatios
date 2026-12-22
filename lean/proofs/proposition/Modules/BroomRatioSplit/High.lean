import D5.S3.Combinatorics.SpectralGraph.LinWangCaiBroomSpectralRatio
import Batteries.Tactic.OpenPrivate

/-! Row checks for the rational certificate `certHigh` of trureturing `LinWangCaiBroomSpectralRatio` (5f1bb01d).

Row `r` of `certHighU * certHighV = 1` and row `r` of the entrywise factorization
`certHighM i j = ∑ k, certHighU i k * certHighD k * certHighU j k` are each checked by one kernel decision,
stated as a difference equal to zero. -/

open Matrix
open D5.S3.Combinatorics.SpectralGraph.LinWangCaiBroomSpectralRatio
open private certHighU certHighV certHighD certHighM from D5.S3.Combinatorics.SpectralGraph.LinWangCaiBroomSpectralRatio

namespace BroomRatioSplit.High

theorem inv_0 : ∀ j : Fin 19,
    (certHighU * certHighV) 0 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 0 j = 0 := by
  decide +kernel

theorem inv_1 : ∀ j : Fin 19,
    (certHighU * certHighV) 1 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 1 j = 0 := by
  decide +kernel

theorem inv_2 : ∀ j : Fin 19,
    (certHighU * certHighV) 2 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 2 j = 0 := by
  decide +kernel

theorem inv_3 : ∀ j : Fin 19,
    (certHighU * certHighV) 3 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 3 j = 0 := by
  decide +kernel

theorem inv_4 : ∀ j : Fin 19,
    (certHighU * certHighV) 4 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 4 j = 0 := by
  decide +kernel

theorem inv_5 : ∀ j : Fin 19,
    (certHighU * certHighV) 5 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 5 j = 0 := by
  decide +kernel

theorem inv_6 : ∀ j : Fin 19,
    (certHighU * certHighV) 6 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 6 j = 0 := by
  decide +kernel

theorem inv_7 : ∀ j : Fin 19,
    (certHighU * certHighV) 7 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 7 j = 0 := by
  decide +kernel

theorem inv_8 : ∀ j : Fin 19,
    (certHighU * certHighV) 8 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 8 j = 0 := by
  decide +kernel

theorem inv_9 : ∀ j : Fin 19,
    (certHighU * certHighV) 9 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 9 j = 0 := by
  decide +kernel

theorem inv_10 : ∀ j : Fin 19,
    (certHighU * certHighV) 10 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 10 j = 0 := by
  decide +kernel

theorem inv_11 : ∀ j : Fin 19,
    (certHighU * certHighV) 11 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 11 j = 0 := by
  decide +kernel

theorem inv_12 : ∀ j : Fin 19,
    (certHighU * certHighV) 12 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 12 j = 0 := by
  decide +kernel

theorem inv_13 : ∀ j : Fin 19,
    (certHighU * certHighV) 13 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 13 j = 0 := by
  decide +kernel

theorem inv_14 : ∀ j : Fin 19,
    (certHighU * certHighV) 14 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 14 j = 0 := by
  decide +kernel

theorem inv_15 : ∀ j : Fin 19,
    (certHighU * certHighV) 15 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 15 j = 0 := by
  decide +kernel

theorem inv_16 : ∀ j : Fin 19,
    (certHighU * certHighV) 16 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 16 j = 0 := by
  decide +kernel

theorem inv_17 : ∀ j : Fin 19,
    (certHighU * certHighV) 17 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 17 j = 0 := by
  decide +kernel

theorem inv_18 : ∀ j : Fin 19,
    (certHighU * certHighV) 18 j - (1 : Matrix (Fin 19) (Fin 19) ℚ) 18 j = 0 := by
  decide +kernel

theorem fac_0 : ∀ j : Fin 19,
    certHighM 0 j - ∑ k, certHighU 0 k * certHighD k * certHighU j k = 0 := by
  decide +kernel

theorem fac_1 : ∀ j : Fin 19,
    certHighM 1 j - ∑ k, certHighU 1 k * certHighD k * certHighU j k = 0 := by
  decide +kernel

theorem fac_2 : ∀ j : Fin 19,
    certHighM 2 j - ∑ k, certHighU 2 k * certHighD k * certHighU j k = 0 := by
  decide +kernel

theorem fac_3 : ∀ j : Fin 19,
    certHighM 3 j - ∑ k, certHighU 3 k * certHighD k * certHighU j k = 0 := by
  decide +kernel

theorem fac_4 : ∀ j : Fin 19,
    certHighM 4 j - ∑ k, certHighU 4 k * certHighD k * certHighU j k = 0 := by
  decide +kernel

theorem fac_5 : ∀ j : Fin 19,
    certHighM 5 j - ∑ k, certHighU 5 k * certHighD k * certHighU j k = 0 := by
  decide +kernel

theorem fac_6 : ∀ j : Fin 19,
    certHighM 6 j - ∑ k, certHighU 6 k * certHighD k * certHighU j k = 0 := by
  decide +kernel

theorem fac_7 : ∀ j : Fin 19,
    certHighM 7 j - ∑ k, certHighU 7 k * certHighD k * certHighU j k = 0 := by
  decide +kernel

theorem fac_8 : ∀ j : Fin 19,
    certHighM 8 j - ∑ k, certHighU 8 k * certHighD k * certHighU j k = 0 := by
  decide +kernel

theorem fac_9 : ∀ j : Fin 19,
    certHighM 9 j - ∑ k, certHighU 9 k * certHighD k * certHighU j k = 0 := by
  decide +kernel

theorem fac_10 : ∀ j : Fin 19,
    certHighM 10 j - ∑ k, certHighU 10 k * certHighD k * certHighU j k = 0 := by
  decide +kernel

theorem fac_11 : ∀ j : Fin 19,
    certHighM 11 j - ∑ k, certHighU 11 k * certHighD k * certHighU j k = 0 := by
  decide +kernel

theorem fac_12 : ∀ j : Fin 19,
    certHighM 12 j - ∑ k, certHighU 12 k * certHighD k * certHighU j k = 0 := by
  decide +kernel

theorem fac_13 : ∀ j : Fin 19,
    certHighM 13 j - ∑ k, certHighU 13 k * certHighD k * certHighU j k = 0 := by
  decide +kernel

theorem fac_14 : ∀ j : Fin 19,
    certHighM 14 j - ∑ k, certHighU 14 k * certHighD k * certHighU j k = 0 := by
  decide +kernel

theorem fac_15 : ∀ j : Fin 19,
    certHighM 15 j - ∑ k, certHighU 15 k * certHighD k * certHighU j k = 0 := by
  decide +kernel

theorem fac_16 : ∀ j : Fin 19,
    certHighM 16 j - ∑ k, certHighU 16 k * certHighD k * certHighU j k = 0 := by
  decide +kernel

theorem fac_17 : ∀ j : Fin 19,
    certHighM 17 j - ∑ k, certHighU 17 k * certHighD k * certHighU j k = 0 := by
  decide +kernel

theorem fac_18 : ∀ j : Fin 19,
    certHighM 18 j - ∑ k, certHighU 18 k * certHighD k * certHighU j k = 0 := by
  decide +kernel

end BroomRatioSplit.High
