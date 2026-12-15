# Security model

How the security theorems of `Statements/Security.lean` are stated: the game of `Model/SufCma.lean`, what counts
as the adversary's work, and the theorems for one and for many users.

## The game

`Model/SufCma.lean` defines strong unforgeability (SUF-CMA) with several users, without corruption. With
`numUsers` users, the game samples a seed for each user and generates that user's key pair from it. The adversary
gets every public key. It can call the random permutation (`π` and `π⁻¹`, one permutation shared by all users) and
a signing oracle that takes a user and a message and answers with a signature of the message under that user's
secret key, or with nothing if the signer gives up. At the end it outputs a user, a message and a signature. It wins
if the signature verifies under that user's public key and the signing oracle never returned this signature for this
user and message. The game counts the work of a run by kind (`QueryKind`): the signing requests (`sign`), the
signing requests for the user of the forgery (`signTarget`, written `q_Target`), the adversary's own calls of `π` and `π⁻¹`
(`direct`), the calls of `π` of key generation (`keygen`), of the signer (`signer`) and of the verification of the
forgery (`verifier`); `sign`, `keygen` and `signer` are summed over all users.

`signTarget` counts every signing request for the user of the forgery, including repeated requests and requests
that return no signature. It does not count distinct messages or returned signatures. The reference signer and
verifier do not enforce the signing limits. The theorems are for a classical adversary in the random permutation
model: they give no bound for a quantum adversary or for Keccak-f[1600] itself.

## Defining bits of security

Bit security of hash-based signatures depends on which calls count as the adversary's work. For this, see Kudinov,
Wagner and Wambsgans, [*The Exact Bit Security of Hash-Based Signatures*](https://eprint.iacr.org/2026/2626). Our
definition follows their *Definition 5*, with the bounds on the work and on the signing requests as part of the
event: it bounds, for every adversary, the probability of winning within the bounds. For an adversary that stays
within the bounds on every run, this is the probability that it wins.

Our one-user SUF-CMA theorems use their counting mode `{q_H, q_Ver}`: `q` counts the adversary's calls to the
random permutation oracle (`π` and `π⁻¹`), and also the 920 calls to `π` that are needed to verify the forgery (see
`QueryKind`). In their most conservative mode, `{q_H}`, our bound becomes `(q + 920) / 2^159`.

## The multi-user theorems

`multiUserUnforgeabilityStandardSignMode` and `multiUserUnforgeabilityAutomatedSignMode` (`Statements/Security.lean`)
are multi-user security theorems, taking into account how security degrades when the attacker has the option of attacking a big set of users (instead of just targeting a single one).

The counting mode of these theorems also counts signing requests, for all users (mode: `{direct, sign, verifier}`). We
do this to work around the following issue of the multi-user setting.

With one user, the limit bounds all signatures, so the signer's calls of `π` are bounded too. However, in the
multi-user setting the adversary can cause Alice to sign as many times as it wants, even if Alice is not the target
that gets attacked. This unlimited signing is an issue: the proof replaces the hash function with random oracles, and
this step loses `Q² / 2^509`, where `Q` is the number of `π` calls of all parties. If we did not count the signing
requests, the adversary could use them to bloat up that term and reduce security.

### One profile for all users

The multi-user game runs one `scheme`, so all users use the same profile: all users are `standard`, or all are `automated`.
The definition does not cover a mix of users of both profiles that share the same permutation (Keccak-f).

#### Why one profile suffices

Security for a mix of profiles follows from security for each profile alone by a generic reduction. Take an
adversary `A` against users of both profiles. For each profile, a reduction plays the game for that profile alone.
It forwards the public keys and signing requests of that profile's users. It simulates the users of the other
profile honestly: it generates their keys and answers their signing requests itself, with the shared random
permutation. When `A` forges for a user of the reduction's profile, the reduction outputs the same forgery and wins
with the same signing requests for that user; otherwise it outputs any forgery. Each profile keeps its own signing
limit (130,687 for `standard`, 33,981,680 for `automated`), and each reduction is held to the limit of its profile.
So the advantage of `A` is at most the sum of the two reductions' advantages. If the profiles give `k₁` and `k₂`
bits of security and each reduction does at most `q` work, the sum is at most
`q / 2^k₁ + q / 2^k₂ ≤ q / 2^(min(k₁, k₂) − 1)`. That is at least `min(k₁, k₂) − 1` bits.

This holds if the costs of the simulation, the key generation and signing for the other profile's users, are
included in the query budget, that is, if the counting mode of the mixed game counts them. Otherwise, a reduction
does more work than `A`, and these costs incur an additional security loss. For signing, this loss is bounded
only if the mode counts the signing requests or the signer's calls: otherwise `A` can make any number of signing
requests for the users of the other profile at no cost, and each of them costs the reduction the signer's calls.

So it suffices to prove multi-user security for each profile separately, and a generic composition lemma, without
complicating the underlying security proofs. This is a sketch: the composition lemma is not formalized yet.

## BUFF properties not covered
We define and prove strong unforgeability but none of the [BUFF properties](https://eprint.iacr.org/2020/1525).
We do not make any claims about security of the scheme with respect to such properties. For instance, an attacker can
use a collision search to break MBS (one of the BUFF properties) with effort significantly below `2^100`. Applications
that need such properties must get them in another way, e.g., by applying the paper's BUFF transform.


## Quantum adversaries

[`Statements/QuantumSecurity.lean`](Statements/QuantumSecurity.lean) states four strong
unforgeability theorems for [`Spec.scheme`](Scheme/Spec.lean) in the quantum random permutation
model (QRPM): two single-user theorems (`qrpmUnforgeabilityStandard`, `qrpmUnforgeabilityAutomated`)
and two multi-user theorems (`multiUserQrpmUnforgeabilityStandard`,
`multiUserQrpmUnforgeabilityAutomated`).

### How the quantum game compares to the classical model

The [quantum SUF-CMA game](Model/Quantum/SufCma.lean) mirrors the [classical game](Model/SufCma.lean)
with the following exact specifications:

- **Users and seeds**: `numUsers` users (`1 ≤ numUsers ≤ maxUsers`, with `maxUsers = 1` for
  single-user and `maxUsers = 2^40` for multi-user), all running the same profile. Each user's seed
  is sampled independently from `scheme.sampleSeed`; repeated seeds are allowed.
- **Primitive and access**: One uniform permutation `π` of the 1,600-bit Keccak state serves key
  generation, signing, verification, and the adversary. The bounds are for an ideal permutation,
  not for Keccak-f[1600] itself. In each [permutation round](Model/Quantum/RandomPermutationModel.lean),
  the adversary queries `P` slots in parallel. Each slot carries a direction bit, an input `x`, and
  a response register `y`; the oracle XORs `π(x)` into `y` for bit `false` and `π⁻¹(x)` for bit
  `true` without measuring the direction or the input. Slots may collide and may be entangled with
  one another and with an arbitrary private quantum workspace.
- **Signing oracle and limits**: Signing requests are classical and may be interleaved arbitrarily
  with quantum rounds. Every request counts, including repeated messages and requests returning
  `none`. Per-user caps are **130,687** for `standard` and **33,981,680** for `automated`. For
  multi-user security, each theorem covers both a **shared cap** across all users combined
  (`maxTotalSignings := some limit`) and an independent **per-user cap** (`maxTotalSignings := none`,
  allowing every user up to its profile limit).
- **What is counted and charged**: Depth `q` counts only the adversary's permutation rounds (each
  round supplies `P` slots, so `P · q` counts available query slots, not quantum gates). Classical
  signing requests and honest key generation, signing, and verification calls are **not** charged
  to `q`; honest calls are accounted for inside the query-independent proof floor.
- **Freshness and in-event budgets**: A forgery `(user, message, signature)` wins if it verifies
  under `publicKeys user` and the signing oracle never returned `some signature` for `(user, message)`
  on the same run. A new valid signature on a previously signed message is fresh, and a signature
  returned for a different user is not a replay. As in the classical game, all budgets are part of
  the winning event: runs exceeding any budget contribute zero, with no conditioning.

### Single-user bounds (`maxUsers = 1`)

For all `P, q : ℕ`, the single-user theorems give an exact closed-form polynomial bound and a
sharper `1/2` success guarantee at depth `q ≤ 2^40`:

| Profile | Signing cap | Polynomial upper bound | Work `P · q` at `q ≤ 2^40` for `≤ 1/2` |
|---|---:|---|---:|
| `standard` | 130,687 | `(5400 · P · q² + 3456 · P · q · 2^20) / 2^160 + 3 / 2^56` | `2^108` |
| `automated` | 33,981,680 | `(7776 · P · q² + 3456 · P · q) / 2^160 + 3 / 2^56` | `2^107` |

Both bounds derive from the un-expanded amplitude estimate with `2P` simulated direct slots:

    min(1, (c · q · √(2P) / 2^80 + 24 · √(2P · q · L) / 2^80 + 2^(-28))²),

where `(c, L)` is `(30, 2^20)` for `standard` and `(36, 1)` for `automated`. Applying
`(a + b + d)² ≤ 3(a² + b² + d²)` yields `5400 = 3·2·30²`, `7776 = 3·2·36²`, `3456 = 3·2·24²`,
and the query-independent proof floor `3 / 2^56 = 3 · (2^-28)²` (a proof artifact, not an attack).
The `1/2` guarantees come directly from the un-expanded curve. Work `P · q` counts the adversary's
logical slots, not the simulation factor of two.

### Multi-user bounds (`1 ≤ numUsers ≤ 2^40`)

For every population `1 ≤ numUsers ≤ 2^40` and all `P, q : ℕ`, the multi-user theorems give:

| Profile | Policy | Polynomial upper bound | Work `P · q` at `q ≤ 2^40` for `≤ 1/2` |
|---|---|---|---|
| `standard` | Shared (`130,687` total) | `(7,168 · P · q² + 155,526 · P · q · 2^20) / 2^160 + 1 / 2^12` | `2^107` |
| `standard` | Per user (`130,687` / key) | `(768,759,040 · P · q² + 155,526 · P · q · 2^20) / 2^160 + 1 / 2^12` | `2^91` |
| `automated` | Shared (`33,981,680` total) | `(9,873 · P · q² + 155,526 · P · q) / 2^160 + 1 / 2^12` | `2^107` |
| `automated` | Per user (`33,981,680` / key) | `(69,234,809 · P · q² + 155,526 · P · q) / 2^160 + 1 / 2^12` | `2^94` |

Here `155,526 = 3 · 2 · 161²` bounds the multi-user scan-window term, and `1 / 2^12` bounds the
query-independent proof floor `3 · numUsers / 2^54` at `numUsers = 2^40` (a proof artifact, not an
attack; for smaller population caps `2^10`, `2^20`, and `2^30`, the underlying proof floor shrinks
to `1 / 2^42`, `1 / 2^32`, and `1 / 2^22`, and per-user coherent work at `q ≤ 2^40` rises to
`2^104 / 2^98 / 2^94` for `standard` and `2^105 / 2^101 / 2^97` for `automated`).

### MAXDEPTH and coherent width limits

At each depth cap `Q`, the largest coherent width `P₀` for which the un-expanded estimate is at
most `1/2` yields a `1/2` guarantee whenever `q ≤ Q` and `P · q ≤ P₀ · Q` (even when `P > P₀`).
These thresholds are limits of the proof estimate, not attacks.

| Depth cap `Q` | Single `standard` `P₀` | Single `automated` `P₀` | Multi (`2^40`) `standard` shared `P₀` | Multi (`2^40`) `standard` per-user `P₀` | Multi (`2^40`) `automated` shared `P₀` | Multi (`2^40`) `automated` per-user `P₀` |
|---:|---:|---:|---:|---:|---:|---:|
| `2^20` | 113,959,874,981,071,944,967,486,302,127,611 | 256,076,177,645,203,611,212,525,971,173,448 | 8,497,957,219,988,174,005,850,924,874,101 | 2,465,943,469,787,067,041,792,900,219 | 195,994,102,412,647,700,290,218,156,324,225 | 28,162,810,470,279,251,973,408,010,500 |
| `2^30` | 335,157,799,423,983,074,503,352,847 | 244,521,413,505,210,782,490,453,896 | 197,705,066,566,637,016,201,689,365 | 2,416,932,660,273,122,115,132 | 188,320,684,564,994,934,670,717,982 | 26,860,557,631,721,517,175,610 |
| `2^40` | 335,288,631,002,487,088,406 | 233,202,984,114,455,105,258 | 245,197,465,217,801,672,716 | 2,306,952,012,618,223 | 179,638,750,008,028,890,964 | 25,616,295,724,825,531 |
| `2^50` | 320,240,333,201,559 | 222,399,970,417,797 | 235,903,724,360,926 | 2,200,140,092 | 171,318,118,506,611 | 24,429,605,453 |
| `2^60` | 305,419,427 | 212,097,147 | 225,037,290 | 2,098 | 163,381,726 | 23,297 |
| `2^64` | 1,193,046 | 828,504 | 879,057 | 8 | 638,209 | 91 |
| `2^72` | 18 | 12 | 13 | 0 | 9 | 0 |
