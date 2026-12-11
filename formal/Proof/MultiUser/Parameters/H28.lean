module

public import Proof.MultiUser.Parameters.Fors17x10

@[expose] public section

/-!
# Height 28 with FORS 17 × 10: the certificates

The largest covered fraction among `2^ν` users, `coverMax`, for a key of height `h = 28` that keeps
`2^b` FORS instances and signs `r` times: `b = 20`, `r = 68500` for the standard profile and
`b = 28`, `r = 4960000` for the automated one, at `ν = 10, 20, 30, 40`. Each `Certificate` is checked
by the kernel; `Search.certificate` found the tunings.
-/

namespace leanSphincs.MultiUser.Cover.Fors

/-- The certificate that `coverMax` of the standard profile at `2^10` users is at most
`786 / 1000 / 2^156` (`coverMax_le`). -/
theorem standard_users10 :
    Certificate table_17_10 (h := 28) (b := 20) (ν := 10) (r := 68500)
      { θ := 7 / 2 ^ 133, σ := 379, L := 40 } (786 / 1000 / 2 ^ 156) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^10` users is at most
`705 / 1000 / 2^157` (`coverMax_le`). -/
theorem automated_users10 :
    Certificate table_17_10 (h := 28) (b := 28) (ν := 10) (r := 4960000)
      { θ := 7 / 2 ^ 133, σ := 420, L := 40 } (705 / 1000 / 2 ^ 157) := by decide +kernel

/-- The certificate that `coverMax` of the standard profile at `2^20` users is at most
`905 / 1000 / 2^150` (`coverMax_le`). -/
theorem standard_users20 :
    Certificate table_17_10 (h := 28) (b := 20) (ν := 20) (r := 68500)
      { θ := 3 / 2 ^ 125, σ := 880, L := 40 } (905 / 1000 / 2 ^ 150) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^20` users is at most
`533 / 1000 / 2^152` (`coverMax_le`). -/
theorem automated_users20 :
    Certificate table_17_10 (h := 28) (b := 28) (ν := 20) (r := 4960000)
      { θ := 5 / 2 ^ 128, σ := 802, L := 40 } (533 / 1000 / 2 ^ 152) := by decide +kernel

/-- The certificate that `coverMax` of the standard profile at `2^30` users is at most
`953 / 1000 / 2^146` (`coverMax_le`). -/
theorem standard_users30 :
    Certificate table_17_10 (h := 28) (b := 20) (ν := 30) (r := 68500)
      { θ := 5 / 2 ^ 121, σ := 1256, L := 40 } (953 / 1000 / 2 ^ 146) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^30` users is at most
`563 / 1000 / 2^148` (`coverMax_le`). -/
theorem automated_users30 :
    Certificate table_17_10 (h := 28) (b := 28) (ν := 30) (r := 4960000)
      { θ := 5 / 2 ^ 124, σ := 1216, L := 40 } (563 / 1000 / 2 ^ 148) := by decide +kernel

/-- The certificate that `coverMax` of the standard profile at `2^40` users is at most
`906 / 1000 / 2^142` (`coverMax_le`). -/
theorem standard_users40 :
    Certificate table_17_10 (h := 28) (b := 20) (ν := 40) (r := 68500)
      { θ := 7 / 2 ^ 118, σ := 1677, L := 40 } (906 / 1000 / 2 ^ 142) := by decide +kernel

/-- The certificate that `coverMax` of the automated profile at `2^40` users is at most
`837 / 1000 / 2^145` (`coverMax_le`). -/
theorem automated_users40 :
    Certificate table_17_10 (h := 28) (b := 28) (ν := 40) (r := 4960000)
      { θ := 3 / 2 ^ 120, σ := 1596, L := 40 } (837 / 1000 / 2 ^ 145) := by decide +kernel

end leanSphincs.MultiUser.Cover.Fors

end
