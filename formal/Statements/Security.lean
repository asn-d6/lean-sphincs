module

public import Proof.Rpm.Keys
public import Proof.Spec.Main
public import Proof.Spec.VerifyAccept
public import Proof.Transfer.OneUser
public import Proof.Transfer.Users
public import Proof.Transfer.VerifierMode
public import Proof.MultiUser.Main
public import Proof.Spec.LowerLevels

@[expose] public section

/-!
# leanSPHINCS: the strong unforgeability (SUF-CMA) theorems

The SUF-CMA game (`Model/SufCma.lean`) with up to `maxUsers` users: the game counts the work of a
run by kind, a counting mode says which kinds are charged to the adversary, and a list of bounds caps
the work in other modes. Every theorem here has one bound: on `signTarget`, the signing requests for
the user of the forgery. The first two theorems are for one user, in the mode `{direct, verifier}`:
the adversary's own calls of `π` and `π⁻¹` and the calls of `π` of the final verification are
charged; key generation and the signer are not. The next two are for up to `2^k` users, with `k` bits
less, in the mode `{direct, keygen, signer, verifier}`, which also charges key generation and the
signer. The last two are for up to `2^10`, `2^20`, `2^30` and `2^40` users, in the mode
`{direct, sign, verifier}`, which charges the adversary's own calls, its signing requests (one unit
each) and the final verification. The two after them are again for one user in the mode `{direct, verifier}`,
below 159 bits: past its limit a key keeps fewer bits, up to a larger bound on `signTarget`.
-/

namespace leanSphincs

open Model

/-- The standard profile has 159 bits of security for one user in the counting mode
`{direct, verifier}`: for every adversary and every `q ≥ 1`, the probability that the adversary forges
with at most 89,600 signing requests and with at most `q` calls of `π` and `π⁻¹`, its own and those
of the final verification, is at most `q · 2^-159`. -/
theorem unforgeabilityStandardUsers :
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1)
      (bounds := [({.signTarget}, 89_600)])
      (mode := {.direct, .verifier})
      (securityBits := 159) :=
  Transfer.stronglyUnforgeable_one _ <|
    stronglyUnforgeable_directVerifier (Spec.stronglyUnforgeable_of_rpm .standard Rpm.standardUsers)
      (Spec.verify_accept_calls .standard) le_rfl

/-- The automated profile has 159 bits of security for one user in the counting mode
`{direct, verifier}`: for every adversary and every `q ≥ 1`, the probability that the adversary forges
with at most 6,930,000 signing requests and with at most `q` calls of `π` and `π⁻¹`, its own and
those of the final verification, is at most `q · 2^-159`. -/
theorem unforgeabilityAutomatedUsers :
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1)
      (bounds := [({.signTarget}, 6_930_000)])
      (mode := {.direct, .verifier})
      (securityBits := 159) :=
  Transfer.stronglyUnforgeable_one _ <|
    stronglyUnforgeable_directVerifier (Spec.stronglyUnforgeable_of_rpm .automated Rpm.automatedUsers)
      (Spec.verify_accept_calls .automated) le_rfl

/-- The standard profile has `159 - k` bits of security for up to `2^k` users in the counting mode
`{direct, keygen, signer, verifier}`: for every number of users from 1 to `2^k`, every adversary and
every `q ≥ 1`, the probability that the adversary forges for a user to which it made at most 89,600
signing requests, with at most `q` calls of `π` and `π⁻¹` in all (its own, those of key generation,
those of the signer and those of the final verification), is at most `q · 2^-(159 - k)`. -/
theorem multiUserUnforgeabilityStandardUsers (k : ℕ) :
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ k)
      (bounds := [({.signTarget}, 89_600)])
      (mode := {.direct, .keygen, .signer, .verifier})
      (securityBits := 159 - k) :=
  Transfer.stronglyUnforgeable_users _ (by decide)
    (Transfer.SingleUser.stronglyUnforgeable_mono_mode _ (by decide) <|
      stronglyUnforgeable_directVerifier
        (Spec.stronglyUnforgeable_of_rpm .standard Rpm.standardUsers)
        (Spec.verify_accept_calls .standard) le_rfl)
    k _ le_rfl

/-- The automated profile has `159 - k` bits of security for up to `2^k` users in the counting mode
`{direct, keygen, signer, verifier}`: for every number of users from 1 to `2^k`, every adversary and
every `q ≥ 1`, the probability that the adversary forges for a user to which it made at most
6,930,000 signing requests, with at most `q` calls of `π` and `π⁻¹` in all (its own, those of key
generation, those of the signer and those of the final verification), is at most
`q · 2^-(159 - k)`. -/
theorem multiUserUnforgeabilityAutomatedUsers (k : ℕ) :
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ k)
      (bounds := [({.signTarget}, 6_930_000)])
      (mode := {.direct, .keygen, .signer, .verifier})
      (securityBits := 159 - k) :=
  Transfer.stronglyUnforgeable_users _ (by decide)
    (Transfer.SingleUser.stronglyUnforgeable_mono_mode _ (by decide) <|
      stronglyUnforgeable_directVerifier
        (Spec.stronglyUnforgeable_of_rpm .automated Rpm.automatedUsers)
        (Spec.verify_accept_calls .automated) le_rfl)
    k _ le_rfl

/-- The standard profile has 154, 149, 144 and 140 bits of security for up to `2^10`, `2^20`,
`2^30` and `2^40` users in the counting mode `{direct, sign, verifier}`: for every number of users
up to the bound, every adversary and every `q ≥ 1`, the probability that the adversary forges for a
user to which it made at most 89,600 signing requests, with its own calls of `π` and `π⁻¹`, its
signing requests (for all users) and the calls of `π` of the final verification at most `q` in all,
is at most `q · 2^-bits`. -/
theorem multiUserUnforgeabilityStandardSignMode :
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 10)
      (bounds := [({.signTarget}, 89_600)])
      (mode := {.direct, .sign, .verifier})
      (securityBits := 154) ∧
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 20)
      (bounds := [({.signTarget}, 89_600)])
      (mode := {.direct, .sign, .verifier})
      (securityBits := 149) ∧
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 30)
      (bounds := [({.signTarget}, 89_600)])
      (mode := {.direct, .sign, .verifier})
      (securityBits := 144) ∧
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 2 ^ 40)
      (bounds := [({.signTarget}, 89_600)])
      (mode := {.direct, .sign, .verifier})
      (securityBits := 140) :=
  ⟨MultiUser.stronglyUnforgeable_standard_users10, MultiUser.stronglyUnforgeable_standard_users20,
    MultiUser.stronglyUnforgeable_standard_users30, MultiUser.stronglyUnforgeable_standard_users40⟩

/-- The automated profile has 155, 151, 146 and 143 bits of security for up to `2^10`, `2^20`,
`2^30` and `2^40` users in the counting mode `{direct, sign, verifier}`: for every number of users
up to the bound, every adversary and every `q ≥ 1`, the probability that the adversary forges for a
user to which it made at most 6,930,000 signing requests, with its own calls of `π` and `π⁻¹`, its
signing requests (for all users) and the calls of `π` of the final verification at most `q` in all,
is at most `q · 2^-bits`. -/
theorem multiUserUnforgeabilityAutomatedSignMode :
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 10)
      (bounds := [({.signTarget}, 6_930_000)])
      (mode := {.direct, .sign, .verifier})
      (securityBits := 155) ∧
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 20)
      (bounds := [({.signTarget}, 6_930_000)])
      (mode := {.direct, .sign, .verifier})
      (securityBits := 151) ∧
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 30)
      (bounds := [({.signTarget}, 6_930_000)])
      (mode := {.direct, .sign, .verifier})
      (securityBits := 146) ∧
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 2 ^ 40)
      (bounds := [({.signTarget}, 6_930_000)])
      (mode := {.direct, .sign, .verifier})
      (securityBits := 143) :=
  ⟨MultiUser.stronglyUnforgeable_automated_users10, MultiUser.stronglyUnforgeable_automated_users20,
    MultiUser.stronglyUnforgeable_automated_users30, MultiUser.stronglyUnforgeable_automated_users40⟩

/-- The standard profile below 159 bits, for one user in the counting mode `{direct, verifier}`: it keeps
144 bits up to 842,300 signing requests, 128 bits up to 3,343,000 and 100 bits up to 18,860,000. For every
adversary and every `q ≥ 1`, the probability that the adversary forges with at most that many signing requests
and with at most `q` calls of `π` and `π⁻¹`, its own and those of the final verification, is at most
`q · 2^-bits`. -/
theorem unforgeabilityStandardUsersLowerBits :
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1)
      (bounds := [({.signTarget}, 842_300)])
      (mode := {.direct, .verifier})
      (securityBits := 144) ∧
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1)
      (bounds := [({.signTarget}, 3_343_000)])
      (mode := {.direct, .verifier})
      (securityBits := 128) ∧
    StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1)
      (bounds := [({.signTarget}, 18_860_000)])
      (mode := {.direct, .verifier})
      (securityBits := 100) :=
  ⟨Transfer.stronglyUnforgeable_one _ <|
      stronglyUnforgeable_directVerifier Spec.standardUsers144 (Spec.verify_accept_calls .standard) le_rfl,
    Transfer.stronglyUnforgeable_one _ <|
      stronglyUnforgeable_directVerifier Spec.standardUsers128 (Spec.verify_accept_calls .standard) le_rfl,
    Transfer.stronglyUnforgeable_one _ <|
      stronglyUnforgeable_directVerifier Spec.standardUsers100 (Spec.verify_accept_calls .standard) le_rfl⟩

/-- The automated profile below 159 bits, for one user in the counting mode `{direct, verifier}`: it keeps
144 bits up to 88,970,000 signing requests, 128 bits up to 454,300,000 and 100 bits up to 3,114,000,000, as
`unforgeabilityStandardUsersLowerBits`. -/
theorem unforgeabilityAutomatedUsersLowerBits :
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1)
      (bounds := [({.signTarget}, 88_970_000)])
      (mode := {.direct, .verifier})
      (securityBits := 144) ∧
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1)
      (bounds := [({.signTarget}, 454_300_000)])
      (mode := {.direct, .verifier})
      (securityBits := 128) ∧
    StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1)
      (bounds := [({.signTarget}, 3_114_000_000)])
      (mode := {.direct, .verifier})
      (securityBits := 100) :=
  ⟨Transfer.stronglyUnforgeable_one _ <|
      stronglyUnforgeable_directVerifier Spec.automatedUsers144 (Spec.verify_accept_calls .automated) le_rfl,
    Transfer.stronglyUnforgeable_one _ <|
      stronglyUnforgeable_directVerifier Spec.automatedUsers128 (Spec.verify_accept_calls .automated) le_rfl,
    Transfer.stronglyUnforgeable_one _ <|
      stronglyUnforgeable_directVerifier Spec.automatedUsers100 (Spec.verify_accept_calls .automated) le_rfl⟩

end leanSphincs
