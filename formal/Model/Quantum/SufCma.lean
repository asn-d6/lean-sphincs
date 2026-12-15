module

public import Model.Quantum.RandomPermutationModel

/-!
# Strong unforgeability (SUF-CMA) against a quantum adversary

The SUF-CMA game of a signature scheme in the quantum random permutation model (QRPM), with
`numUsers` users, each with a key generated from its own seed, the seeds sampled independently;
security bounds the adversary for every number of users from `1` to `maxUsers`.

The adversary gets every public key, makes parallel coherent XOR superposition queries to the
shared random permutation `π` and its inverse `π⁻¹` (`width` slots per round, choosing direction
coherently in each slot), and makes classical signing requests for any user. It wins if it returns
a user, a message, and a verifying signature that the signing oracle never returned for that user
and message on the same run.

Depth `q` counts only the adversary's permutation rounds (each round evaluates `width` slots in
parallel). Honest key generation, signing, and verification calls are not charged to `q`.

## External dependencies

Beyond `Model/Quantum/RandomPermutationModel.lean`, this module depends on:
- **VCVio**: `QuantumOracleSpec`, `Pr{...}[...]`.
- **Mathlib**: `MeasureTheory.Measure`, `Measure.map`, `Equiv.Perm`, `Fintype.card`, `ENNReal`.
-/

@[expose] public section

open _root_.Quantum (QuantumOracleSpec)
open OracleComp MeasureTheory
open scoped ENNReal

namespace leanSphincs.Model.Quantum

variable {Seed PublicKey SecretKey Message Signature : Type}

/-- The signing oracle of the game: a user and a message, answered classically by a signature
under the key of that user, or by `none` if the signer gives up. -/
abbrev SigningOracle (numUsers : ℕ) (Message Signature : Type) : QuantumOracleSpec.{0, 0} :=
  classicalOracle (Fin numUsers × Message) (Option Signature)

/-- An adversary against `numUsers` users: from their public keys, a quantum computation that
queries `π` and `π⁻¹` (`width` slots in parallel per round, choosing forward or inverse coherently)
and the classical signing oracle, and returns a user, a message, and a signature. -/
abbrev Adversary (numUsers width : ℕ) (PublicKey Message Signature : Type) :=
  (Fin numUsers → PublicKey) →
    QuantumComp (QuantumPermutationOracles width + SigningOracle numUsers Message Signature)
      (Fin numUsers × Message × Signature)

/-- What a run of the game returns. -/
structure GameResult (numUsers : ℕ) where
  /-- Whether the forgery verifies under the chosen user's public key and is fresh. -/
  won : Bool
  /-- The adversary's permutation rounds, not the number of slots or honest calls. -/
  directCalls : ℕ
  /-- Every signing request to each user, including repeats and requests returning `none`. -/
  signCalls : Fin numUsers → ℕ

/-- Generate a key pair for each user from its seed, run the adversary on all public keys, and
verify the returned forgery under the chosen user's public key, all at the same permutation `σ`.
A new signature on a previously signed message still counts as a forgery. -/
noncomputable def forgeryGame [DecidableEq Message] [DecidableEq Signature] {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (width : ℕ) (σ : Equiv.Perm KeccakState) (seeds : Fin numUsers → Seed)
    (adversary : Adversary numUsers width PublicKey Message Signature) :
    @Measure (GameResult numUsers) ⊤ :=
  -- Generate each user's key pair from its seed at the shared permutation `σ`.
  let keys := fun user ↦ deterministic σ (scheme.generateKeys (seeds user))
  let publicKeys := fun user ↦ (keys user).1
  let sign := fun req : Fin numUsers × Message ↦ deterministic σ (scheme.sign (keys req.1).2 req.2)
  -- Start with an empty signing transcript and zero permutation rounds.
  let runs := runWithCounts width σ sign (adversary publicKeys)
  -- Check the forgery against the signing transcript of the very same run.
  @Measure.map _ _ ⊤ ⊤ (fun run ↦
    let output := run.1
    let forgery := output.1
    let user := forgery.1
    let message := forgery.2.1
    let signature := forgery.2.2
    let transcript := output.2
    let verified := deterministic σ (scheme.verify (publicKeys user) message signature)
    { won := verified && decide (((user, message), some signature) ∉ transcript)
      directCalls := run.2
      signCalls := fun u ↦ transcript.countP fun entry ↦ decide (entry.1.1 = u) }) runs

/-- The probability of winning within `q` permutation rounds, at most `maxSignings` signing
requests per user, and (when `maxTotalSignings = some limit`) at most `limit` signing requests
across all users, averaged over a uniform permutation and independent seeds sampled from
`scheme.sampleSeed`. -/
noncomputable def advantage [DecidableEq Message] [DecidableEq Signature] {numUsers : ℕ}
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (width maxSignings : ℕ) (maxTotalSignings : Option ℕ) (q : ℕ)
    (adversary : Adversary numUsers width PublicKey Message Signature) : ℝ≥0∞ :=
  (Fintype.card (Equiv.Perm KeccakState) : ℝ≥0∞)⁻¹ *
    ∑ σ : Equiv.Perm KeccakState, ∑' seeds : Fin numUsers → Seed,
      (∏ user : Fin numUsers, Pr{let sampled ← scheme.sampleSeed}[sampled = seeds user]) *
        forgeryGame scheme width σ seeds adversary
          {r | r.won = true ∧ r.directCalls ≤ q ∧
            (∀ user, r.signCalls user ≤ maxSignings) ∧
            ∀ limit, maxTotalSignings = some limit → ∑ user, r.signCalls user ≤ limit}

/-- Strong unforgeability for up to `maxUsers` users: for every `1 ≤ numUsers ≤ maxUsers` and
every adversary making `width` parallel coherent permutation queries per round, the probability of
winning within `q` rounds, `maxSignings` signing requests per user, and any optional total signing
cap `maxTotalSignings` is at most `bound`. The adversary may exceed any budget on other runs. With
`maxUsers = 0` there is no number of users to bound, and every scheme satisfies the definition. -/
def StronglyUnforgeable [DecidableEq Message] [DecidableEq Signature]
    (scheme : SignatureScheme Seed PublicKey SecretKey Message Signature)
    (maxUsers width maxSignings : ℕ) (maxTotalSignings : Option ℕ)
    (q : ℕ) (bound : ℝ≥0∞) : Prop :=
  ∀ numUsers : ℕ, 1 ≤ numUsers → numUsers ≤ maxUsers →
  ∀ adversary : Adversary numUsers width PublicKey Message Signature,
    advantage scheme width maxSignings maxTotalSignings q adversary ≤ bound

end leanSphincs.Model.Quantum
