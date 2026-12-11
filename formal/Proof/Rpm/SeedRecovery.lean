module

public import Proof.Transfer.SeedRecovery
public import Proof.Rpm.Bridge
public import Proof.Rpm.Cost
public import Proof.SeedGame.Bound

@[expose] public section

/-!
# Seed-recovery resistance of the proofs' scheme in the random-permutation model

Instantiates `SchemeWithTwoHashes` for the seed-recovery game (`seedRecoveryScheme`), equates its
ROM experiment to `SeedGame.experiment` (`romExperiment_seedRecovery_eq`), and transfers the ROM
bound (`SeedGame.seedAdvantage_le_seedFree`, `SeedGame.probEvent_seedFree_le`) to the random-
permutation model via `Transfer.rpm_bound` (`plainSeedRecoveryGame_rpm_le`).
-/

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.Transfer

namespace leanSphincs.Rpm

variable [Params]

/-! ## The seed-recovery scheme with two hashes -/

/-- leanSPHINCS in the seed-recovery game with the two hash oracles: the verifier re-derives the
public key from the candidate seed and compares it with `pk`; any signing transcript wins. -/
noncomputable def seedRecoveryScheme :
    SchemeWithTwoHashes HashOutput ShakeOutput ShakeRead MasterSeed PublicKey Seeded.SecretKey
      Message (Option Signature) MasterSeed where
  sample := sampleMasterSeed
  keygen seed := (Seeded.keygenFromSeed seed : OracleComp SchemeHashSpec _)
  sign sk message := (Seeded.sign sk message : OracleComp SchemeHashSpec _)
  verify pk candidate := do
    let (derivedKey, _) ← (Seeded.keygenFromSeed candidate : OracleComp SchemeHashSpec _)
    return decide (derivedKey = pk)
  win _ _ := true

/-- `seedRecoveryScheme` with its two hashes computed over `π`. -/
noncomputable abbrev seedRecoverySchemeOverPermutation :
    SchemeWithWin MasterSeed PublicKey Seeded.SecretKey Message (Option Signature) MasterSeed :=
  seedRecoveryScheme.overPermutation keccakReading ShakeRead.bytes (fun _ ↦ shakeReading)

/-- `rpmScheme.seedRecoveryWithWin` is `seedRecoveryScheme` with its two hashes over `π`. -/
theorem rpmScheme_seedRecoveryWithWin :
    rpmScheme.seedRecoveryWithWin = seedRecoverySchemeOverPermutation := by
  unfold SignatureScheme.seedRecoveryWithWin seedRecoverySchemeOverPermutation
    SchemeWithTwoHashes.overPermutation seedRecoveryScheme
  congr 1
  · funext seed
    exact rpmScheme_generateKeys seed
  · funext secretKey message
    exact rpmScheme_sign secretKey message
  · funext pk candidate
    simp only [simulateQ_bind, simulateQ_pure]
    rw [rpmScheme_generateKeys candidate]
    rfl

/-! ## Equivalence of the ROM game with `SeedGame` -/

/-- Dropping the unused signing log from the ROM phase of `seedRecoveryScheme` yields
`SeedGame.oracles`. -/
theorem fst_map_seedRecovery_romPhase (sk : Seeded.SecretKey) {α : Type}
    (oa : OracleComp (HashWorld + SigningSpec) α) :
    Prod.fst <$> (simulateQ (QueryImpl.ofLift HashWorld
        (WriterT (QueryLog SigningSpec) (OracleComp HashWorld)) +
        Transfer.signingOracle shakePrefix seedRecoveryScheme sk) oa).run =
      simulateQ (SeedGame.oracles sk) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    rcases t with t | m
    · have hlift : (liftM (HashWorld.query t) :
          WriterT (QueryLog SigningSpec) (OracleComp HashWorld) _).run =
          (fun u ↦ (u, [])) <$> (liftM (HashWorld.query t) : OracleComp HashWorld _) := rfl
      have hrhs : simulateQ (SeedGame.oracles sk)
            (liftM ((HashWorld + SigningSpec).query (.inl t)) >>= k) =
          liftM (HashWorld.query t) >>= fun u ↦ simulateQ (SeedGame.oracles sk) (k u) := by
        rw [simulateQ_bind, simulateQ_spec_query]
        rfl
      rw [hrhs]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, QueryImpl.add_apply_inl, QueryImpl.ofLift_apply, WriterT.run_bind', hlift,
        bind_map_left, map_bind]
      refine bind_congr fun u ↦ ?_
      simpa [Functor.map_map] using ih u
    · have hsign : (Transfer.signingOracle shakePrefix seedRecoveryScheme sk m).run =
          (fun u ↦ (u, [(⟨m, u⟩ : (_ : Message) × Option Signature)])) <$>
            (liftM (Seeded.sign sk m : OracleComp HashesSpec (Option Signature)) :
              OracleComp HashWorld (Option Signature)) := by
        simp [Transfer.signingOracle, seedRecoveryScheme, simulateQ_hashW_sign]
      have hrhs : simulateQ (SeedGame.oracles sk)
            (liftM ((HashWorld + SigningSpec).query (.inr m)) >>= k) =
          (liftM (Seeded.sign sk m : OracleComp HashesSpec (Option Signature)) :
              OracleComp HashWorld (Option Signature)) >>= fun u ↦
            simulateQ (SeedGame.oracles sk) (k u) := by
        rw [simulateQ_bind, simulateQ_spec_query]
        rfl
      rw [hrhs]
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, QueryImpl.add_apply_inr, WriterT.run_bind', hsign, bind_map_left, map_bind]
      refine bind_congr fun u ↦ ?_
      simpa [Functor.map_map] using ih u

/-- The transfer's ROM game for `seedRecoveryScheme` is `SeedGame.game`. -/
theorem romGame_seedRecovery_eq
    (main : PublicKey → OracleComp (HashWorld + SigningSpec) MasterSeed) :
    romGame shakePrefix seedRecoveryScheme main = SeedGame.game ⟨main⟩ := by
  unfold romGame SeedGame.game
  simp only [seedRecoveryScheme, simulateQ_hashW_keygen, simulateQ_bind, simulateQ_pure,
    Bool.true_and, bind_assoc]
  refine bind_congr fun seed ↦ bind_congr fun keys ↦ ?_
  obtain ⟨pk, sk⟩ := keys
  rw [← fst_map_seedRecovery_romPhase sk (main pk), bind_map_left]
  rfl

/-- The transfer's ROM experiment for `seedRecoveryScheme` is `SeedGame.experiment`. -/
theorem romExperiment_seedRecovery_eq
    (main : PublicKey → OracleComp (HashWorld + SigningSpec) MasterSeed) :
    romExperiment shakePrefix seedRecoveryScheme main = SeedGame.experiment ⟨main⟩ := by
  unfold romExperiment SeedGame.experiment
  rw [← countedOracle_eq, romGame_seedRecovery_eq]

/-! ## Tight ROM bound for 160-bit digests and transfer to the RPM -/

/-- In the ROM, for 160-bit digests (`maxLayerHeight = 18`, `chainLength = 16`), any adversary
whose experiment makes at most `Q` hash calls wins with probability at most
`(2 · 2^64 + 35) · Q / 2^320`. -/
theorem seedGame_advantage_160 (hD : digestBits = 160) (hH : maxLayerHeight = 18)
    (hW : chainLength = 16) (Q : ℕ) (adv : SeedGame.Adversary)
    (hbound : SeedGame.QueryBound adv Q) :
    SeedGame.advantage adv ≤ ((2 * 2 ^ 64 + 35 : ℕ) : ℝ≥0∞) * Q / 2 ^ 320 := by
  have heps : SeedGame.Collision.eps * SeedGame.Collision.eps = ((2 : ℝ≥0∞) ^ 320)⁻¹ := by
    rw [SeedGame.Collision.eps, hD, ENNReal.inv_pow, ENNReal.inv_pow, ← pow_add, ← ENNReal.inv_pow]
  have hcount : ((maxLayerHeight + chainLength + 1 : ℕ) : ℝ≥0∞) = 35 := by
    rw [hH, hW]
    norm_num
  have hfree := (SeedGame.probEvent_seedFree_le adv Q).trans (le_of_eq (show
      (Q : ℝ≥0∞) * SeedGame.Collision.eps *
          (((maxLayerHeight + chainLength + 1 : ℕ) : ℝ≥0∞) * SeedGame.Collision.eps) =
        (35 : ℝ≥0∞) * Q / 2 ^ 320 by
    rw [hcount, div_eq_mul_inv, ← heps]
    ring))
  have h256 : (2 : ℝ≥0∞) * ((Q : ℝ≥0∞) / 2 ^ 256) = ((2 * 2 ^ 64 : ℕ) : ℝ≥0∞) * Q / 2 ^ 320 := by
    have hcancel : (2 : ℝ≥0∞) ^ 64 * (2 : ℝ≥0∞)⁻¹ ^ 64 = 1 := by
      rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
    simp only [div_eq_mul_inv, ENNReal.inv_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [show (320 : ℕ) = 64 + 256 from rfl, pow_add]
    calc (2 : ℝ≥0∞) * ((Q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256)
        = (2 : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ 64 * (2 : ℝ≥0∞)⁻¹ ^ 64) *
            (Q : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ 256 := by rw [hcancel, mul_one]; ring
      _ = 2 * 2 ^ 64 * (Q : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹ ^ 64 * (2 : ℝ≥0∞)⁻¹ ^ 256) := by ring
  refine (SeedGame.seedAdvantage_le_seedFree adv Q hbound).trans ?_
  refine (add_le_add hfree (le_of_eq h256)).trans (le_of_eq ?_)
  simp only [div_eq_mul_inv, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

private theorem queryCostAtMost_one_of_perm {α : Type} {oa : OracleComp TwoHash α} {C : ℕ}
    (h : QueryCostAtMost oa (hashPermutationCost ShakeRead.bytes) C) :
    QueryCostAtMost oa (fun _ ↦ 1) C := by
  induction oa using OracleComp.inductionOn generalizing C with
  | pure _ => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h ⊢
    have h1 : 1 ≤ hashPermutationCost ShakeRead.bytes t := by
      rcases t with x | ⟨x, r⟩
      · simp [hashPermutationCost]
      · simp [hashPermutationCost]; omega
    refine ⟨by omega, fun u ↦ (ih u (h.2 u)).mono (by omega)⟩

private theorem hashW_cost {α : Type} {oa : OracleComp TwoHash α} {C : ℕ}
    (h : QueryCostAtMost oa (fun _ ↦ 1) C) :
    QueryCostAtMost (simulateQ (hashW shakePrefix) oa) hashCalls C := by
  refine isWeightBound_simulateQ _ _ _ (fun t ↦ ?_) h
  rcases t with x | ⟨x, r⟩
  · exact isWeightBound_query hashCalls (.inr (.inl x))
  · exact isWeightBound_map _ (isWeightBound_query hashCalls (.inr (.inr x)))

private theorem signDigestLoop_hashCost (sk : Seeded.SecretKey) (m : Message) :
    ∀ attempts r,
      QueryCostAtMost (Seeded.signDigestLoop sk m attempts r :
        OracleComp TwoHash (Option (Randomness × Index))) (fun _ ↦ 1) attempts
  | 0, _ => trivial
  | attempts + 1, r => by
    rw [Seeded.signDigestLoop]
    have hattempt : QueryCostAtMost (Seeded.signAttempt sk m r :
        OracleComp TwoHash (Option Index)) (fun _ ↦ 1) 1 := by
      unfold Seeded.signAttempt Concrete.messageDigestCall
      refine (isWeightBound_query (spec := TwoHash) (fun _ ↦ 1)
        (Sum.inl (messageDigestInput sk.parameter sk.root m r))).bind (b := 0) fun _ ↦ ?_
      split <;> trivial
    refine (hattempt.bind (b := attempts) fun res ↦ ?_).mono (by omega)
    rcases res with _ | idx
    · exact signDigestLoop_hashCost sk m attempts _
    · exact isWeightBound_pure _ _ attempts

/-- The number of ROM hash calls of `Seeded.sign` is at most `Cost.signCost - digestAttemptLimit`
when `digestCallCost = 2`. -/
private theorem sign_hashCost (hdc : Cost.digestCallCost = 2) (sk : Seeded.SecretKey) (m : Message) :
    QueryCostAtMost (Seeded.sign sk m : OracleComp TwoHash (Option Signature))
      (fun _ ↦ 1) (Cost.signCost - digestAttemptLimit) := by
  have hbase : QueryCostAtMost (leanSphincs.deriveRandomizer sk.prf sk.parameter m :
      OracleComp TwoHash Randomness) (fun _ ↦ 1) Cost.randomizerCost :=
    queryCostAtMost_one_of_perm (by
      unfold leanSphincs.deriveRandomizer
      refine (Cost.CostAtMost.oracleHash _).bind (fun _ ↦ Cost.CostAtMost.pure _ 0) ?_
      rw [Security.randomizerHashInput_length]
      simp [Cost.randomizerCost])
  unfold Seeded.sign Concrete.sequenceLayers
  let tailCost := digestCalls * Cost.digestCallCost +
    (forsTrees * Cost.treeOpenCost + ∑ lay : Layer, Cost.signLayerCost lay)
  refine (hbase.bind (b := digestAttemptLimit + tailCost) fun base ↦
    (signDigestLoop_hashCost sk m digestAttemptLimit base).bind (b := tailCost) fun found ↦ ?_).mono ?_
  · rcases found with _ | ⟨r, _⟩
    · exact isWeightBound_pure _ _ tailCost
    · exact queryCostAtMost_one_of_perm
        ((Cost.CostAtMost.messageDigest _ _ _ _).bind
          (b := forsTrees * Cost.treeOpenCost + ∑ lay : Layer, Cost.signLayerCost lay) (fun _ ↦
          (Cost.CostAtMost.forsOpen _ _ _ _).bind
            (b := ∑ lay : Layer, Cost.signLayerCost lay) (fun _ ↦
            (Cost.CostAtMost.sequenceDep _ Cost.signLayerCost fun lay ↦
              Cost.CostAtMost.signLayer _ _ _).bind
              (b := 0) (fun layers ↦ by rcases layers with _ | layers <;> exact Cost.CostAtMost.pure _ _)
              (Nat.add_zero _).le) le_rfl) le_rfl)
  · dsimp only [tailCost]
    unfold Cost.signCost
    rw [hdc]
    omega

private theorem romGame_seedRecovery_hashCalls (hdc : Cost.digestCallCost = 2)
    (main : PublicKey → OracleComp (HashWorld + SigningSpec) MasterSeed) (b₁ b₂ : ℕ)
    (h1 : ∀ pk, QueryCostAtMost (main pk) advHashCalls b₁)
    (h2 : ∀ pk, QueryCostAtMost (main pk) requestCalls b₂) :
    QueryCostAtMost (romGame shakePrefix seedRecoveryScheme main) hashCalls
      (Cost.keygenCost + (b₁ + (Cost.signCost - digestAttemptLimit) * b₂) + Cost.keygenCost) := by
  unfold romGame
  set s := Cost.signCost - digestAttemptLimit
  have hK : ∀ seed, QueryCostAtMost (simulateQ (hashW shakePrefix)
      (seedRecoveryScheme.keygen seed)) hashCalls Cost.keygenCost := fun seed ↦
    hashW_cost (queryCostAtMost_one_of_perm (Cost.CostAtMost.keygenFromSeed seed))
  have hs : ∀ sk m, QueryCostAtMost (simulateQ (hashW shakePrefix)
      (seedRecoveryScheme.sign sk m)) hashCalls s := fun sk m ↦
    hashW_cost (sign_hashCost hdc sk m)
  have hV : ∀ pk cand, QueryCostAtMost (simulateQ (hashW shakePrefix)
      (seedRecoveryScheme.verify pk cand)) hashCalls Cost.keygenCost := fun pk cand ↦ by
    simp only [seedRecoveryScheme, simulateQ_bind, simulateQ_pure]
    exact ((hK cand).bind (b := 0) fun _ ↦ isWeightBound_pure _ _ 0).mono (Nat.add_zero _).le
  have h0 := isWeightBound_liftM_probComp (hs := RoSpec HashOutput ShakeOutput) hashCalls
    (fun _ ↦ rfl) seedRecoveryScheme.sample
  have hrest : ∀ keys : PublicKey × Seeded.SecretKey, QueryCostAtMost (do
      let ((forgery, log) : MasterSeed × QueryLog SigningSpec) ←
        (simulateQ (QueryImpl.ofLift HashWorld
          (WriterT (QueryLog SigningSpec) (OracleComp HashWorld)) +
          Transfer.signingOracle shakePrefix seedRecoveryScheme keys.2) (main keys.1)).run
      let verified ← simulateQ (hashW shakePrefix) (seedRecoveryScheme.verify keys.1 forgery)
      pure (seedRecoveryScheme.win log forgery && verified)) hashCalls
        ((b₁ + s * b₂) + Cost.keygenCost) := by
    rintro ⟨pk, sk⟩
    have hw : QueryCostAtMost (main pk) (fun t ↦ advHashCalls t + s * requestCalls t) (b₁ + s * b₂) :=
      (h1 pk).add_weight ((h2 pk).mul_weight s)
    have hphase := isWeightBound_run_simulateQ_writer
      (QueryImpl.ofLift HashWorld (WriterT (QueryLog SigningSpec) (OracleComp HashWorld)) +
        Transfer.signingOracle shakePrefix seedRecoveryScheme sk)
      (fun t ↦ advHashCalls t + s * requestCalls t) hashCalls
      (fun t ↦ by
        rcases t with t | r
        · show QueryCostAtMost ((fun u ↦ (u, (∅ : QueryLog SigningSpec))) <$>
            (liftM (HashWorld.query t) : OracleComp HashWorld _)) _ _
          exact isWeightBound_map _ ((isWeightBound_query hashCalls t).mono (by
            rcases t with _ | _ <;> simp [advHashCalls, requestCalls, hashCalls]))
        · have h := isWeightBound_map (fun u ↦ (u, [(⟨r, u⟩ : (_ : Message) × Option Signature)]))
            (hs sk r)
          simpa [Transfer.signingOracle, advHashCalls, requestCalls] using h) hw
    exact hphase.bind (b := Cost.keygenCost) fun z ↦
      ((hV pk z.1).bind (b := 0) fun _ ↦ isWeightBound_pure _ _ 0).mono (Nat.add_zero _).le
  exact (h0.bind (b := Cost.keygenCost + ((b₁ + s * b₂) + Cost.keygenCost)) fun seed ↦
    (hK seed).bind (b := (b₁ + s * b₂) + Cost.keygenCost) hrest).mono (by omega)

/-- In the RPM, an adversary in `plainSeedRecoveryGame rpmScheme` making at most `b₁` direct
permutation calls and `b₂` signing requests on every path wins with probability at most
`(2 · 2^64 + 35) · Q_hash / 2^320 + Q_perm² / 2^509`, where
`Q_perm = 2 · keygenCost + b₁ + signCost · b₂` and
`Q_hash = 2 · keygenCost + b₁ + (signCost - 2^32) · b₂`. -/
theorem plainSeedRecoveryGame_rpm_le (hD : digestBits = 160) (hH : maxLayerHeight = 18)
    (hW : chainLength = 16)
    (main : PublicKey → OracleComp (RandomPermutationOracles + SigningSpec) MasterSeed)
    (b₁ b₂ : ℕ)
    (h1 : ∀ pk, QueryCostAtMost (main pk) ownCalls b₁)
    (h2 : ∀ pk, QueryCostAtMost (main pk) signingRequests b₂) :
    Pr{let b ← runWithRandomPermutation (plainSeedRecoveryGame rpmScheme main)}[b = true] ≤
      ((2 * 2 ^ 64 + 35 : ℕ) : ℝ≥0∞) *
          (Cost.keygenCost + (b₁ + (Cost.signCost - digestAttemptLimit) * b₂) + Cost.keygenCost : ℕ) /
          2 ^ 320 +
        ((Cost.keygenCost + (b₁ + Cost.signCost * b₂) + Cost.keygenCost : ℕ) : ℝ≥0∞) ^ 2 / 2 ^ 509 := by
  have hdc : Cost.digestCallCost = 2 := by
    unfold Cost.digestCallCost leanSphincs.Cost.callCost
    rw [hashBytes_eq]
  rw [plainSeedRecoveryGame_eq_withWin, rpmScheme_seedRecoveryWithWin]
  have hK : ∀ seed, QueryCostAtMost (seedRecoverySchemeOverPermutation.generateKeys seed)
      permutationCallCost Cost.keygenCost := fun seed ↦ by
    change QueryCostAtMost (schemeOverPermutation.generateKeys seed)
      permutationCallCost Cost.keygenCost
    rw [← rpmScheme_generateKeys]
    exact Cost.rpm_keygen_cost seed
  have hs : ∀ sk m, QueryCostAtMost (seedRecoverySchemeOverPermutation.sign sk m)
      permutationCallCost Cost.signCost := fun sk m ↦ by
    change QueryCostAtMost (schemeOverPermutation.sign sk m)
      permutationCallCost Cost.signCost
    rw [← rpmScheme_sign]
    exact Cost.rpm_sign_cost sk m
  have hV : ∀ pk cand, QueryCostAtMost (seedRecoverySchemeOverPermutation.verify pk cand)
      permutationCallCost Cost.keygenCost := fun pk cand ↦ by
    show QueryCostAtMost (simulateQ (twoHashOverPermutation keccakReading ShakeRead.bytes
        (fun _ ↦ shakeReading)) (seedRecoveryScheme.verify pk cand))
      permutationCallCost Cost.keygenCost
    simp only [seedRecoveryScheme, simulateQ_bind, simulateQ_pure]
    have hk : QueryCostAtMost (simulateQ (twoHashOverPermutation keccakReading ShakeRead.bytes
        (fun _ ↦ shakeReading)) (Seeded.keygenFromSeed cand : OracleComp SchemeHashSpec _))
        permutationCallCost Cost.keygenCost := hK cand
    exact (hk.bind fun _ ↦ isWeightBound_pure _ _ 0).mono (Nat.add_zero _).le
  have hQ := forgeryGameWithWin_cost seedRecoverySchemeOverPermutation main hK hs hV h1 h2
  obtain ⟨hstep, -⟩ := forgeryGame_le_rom keccakReading shakeXofReading seedRecoveryScheme main _ hQ
  refine hstep.trans (add_le_add ?_ le_rfl)
  have hhash := romGame_seedRecovery_hashCalls hdc (romAdvOf keccakReading shakeXofReading main) b₁ b₂
    (fun pk ↦ romAdvOf_advHashCalls keccakReading shakeXofReading main b₁ pk (h1 pk))
    (fun pk ↦ romAdvOf_requestCalls keccakReading shakeXofReading main b₂ pk (h2 pk))
  have hbound : SeedGame.QueryBound ⟨romAdvOf keccakReading shakeXofReading main⟩
      (Cost.keygenCost + (b₁ + (Cost.signCost - digestAttemptLimit) * b₂) + Cost.keygenCost) := by
    intro r hr
    rw [← romExperiment_seedRecovery_eq] at hr
    unfold romExperiment at hr
    rw [StateT.run'_eq] at hr
    erw [support_map] at hr
    obtain ⟨z, hz, rfl⟩ := hr
    exact count_le_of_isWeightBound hhash ∅ z hz
  have hres := seedGame_advantage_160 hD hH hW _ ⟨romAdvOf keccakReading shakeXofReading main⟩ hbound
  rw [SeedGame.advantage, ← romExperiment_seedRecovery_eq] at hres
  exact hres

end leanSphincs.Rpm

end
