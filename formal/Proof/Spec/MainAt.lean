module

public import Proof.Spec.Main

@[expose] public section

/-! The scheme of `Scheme/Spec.lean` does not depend on the limit of the proofs' key: it is the proofs' scheme
`Rpm.rpmScheme` in the byte encoding for every limit `N` (`encodingAt`), so security at a level whose limit is
not the profile's carries over too (`stronglyUnforgeable_of_rpm_at`). `Proof/Spec/Main.lean` is the case of the
profile's limit. -/

open OracleComp OracleSpec
open scoped ENNReal

namespace leanSphincs.Spec

open Model Rpm

/-- The kept height of a profile, with the limit `N`. -/
@[reducible] def Profile.parAt (p : Profile) (N : ℕ) : Par := ⟨p.b, N, by cases p <;> decide⟩

/-- The proofs' parameters of a profile whose key signs at most `N` messages: `Profile.params` is the case of
the profile's limit. -/
abbrev Profile.paramsAt : Profile → ℕ → Params
  | .standard, N => .hyper18 (H := 28) (lay := 3) (low := 5) (b := 10) (k := 17) (a := 10) (N := N)
  | .automated, N => .hyper18 (H := 28) (lay := 3) (low := 5) (b := 18) (k := 17) (a := 10) (N := N)

/-- The shape of the parameters of a profile, whatever the limit. -/
theorem Profile.shapeAt (p : Profile) (N : ℕ) : @Shape (p.paramsAt N) := by
  cases p <;> exact @Shape.mk (Profile.paramsAt _ N) rfl rfl rfl rfl rfl

/-- The bytes of the key tag of any parameters: its value at 20 bytes, a number that only the kept height
enters. -/
theorem bytesLE_keyTag [Params] :
    bytesLE hashBytes keyTag =
      bytesLE 20 (BitVec.ofNat (8 * 20) (0x53434e494850536e61656c + 2 ^ 152 * keptHeight topLayer)) := by
  have h : ∀ (n : ℕ) (hn : n = 20) (v : BitVec (8 * n)), bytesLE n v = bytesLE 20 (v.cast (by rw [hn])) := by
    intro n hn v
    subst hn
    rfl
  rw [h hashBytes hashBytes_eq keyTag]
  congr 1
  unfold keyTag
  exact BitVec.cast_ofNat _ _

theorem hashesAgree_at (p : Profile) (N : ℕ) (σ : Equiv.Perm KeccakState) :
    @HashesAgree (p.paramsAt N) (hashesOf σ) (@keccakOf (p.paramsAt N) σ) (@shakeOf (p.paramsAt N) σ) :=
  @hashesAgree_of' (p.paramsAt N) σ

theorem keygen_bridge_at (p : Profile) (N : ℕ) (H : Hashes Id) (f : QueryImpl HashSpec Id)
    (T : @HashInput → @ShakeOutput (p.paramsAt N)) (hH : @HashesAgree (p.paramsAt N) H f T) (seed : MasterSeed) :
    Gen.keygen H (encSeed seed) p.b =
      (@encPublicKey (p.paramsAt N) (@Seeded.keygenFromSeed (p.paramsAt N) Id _ (idHash f)
          (@idShake (p.paramsAt N) T) seed).1,
        @encSecretKey (p.paramsAt N) p.b (@Seeded.keygenFromSeed (p.paramsAt N) Id _ (idHash f)
          (@idShake (p.paramsAt N) T) seed).2) :=
  @keygen_value (p.paramsAt N) H f T hH seed p.b (by cases p <;> rfl) (by cases p <;> rfl)
    (by cases p <;> rfl) (by cases p <;> rfl)
    (by
      rw [@bytesLE_keyTag (p.paramsAt N),
        show @keptHeight (p.paramsAt N) (@topLayer (p.paramsAt N)) = p.b by cases p <;> rfl]
      cases p <;> decide +kernel)

set_option maxRecDepth 100000 in
theorem sign_bridge_at (p : Profile) (N : ℕ) (H : Hashes Id) (f : QueryImpl HashSpec Id)
    (T : @HashInput → @ShakeOutput (p.paramsAt N)) (hH : @HashesAgree (p.paramsAt N) H f T) (seed : MasterSeed)
    (m : Message) :
    Gen.sign H (@encSecretKey (p.paramsAt N) p.b (@Seeded.keygenFromSeed (p.paramsAt N) Id _ (idHash f)
        (@idShake (p.paramsAt N) T) seed).2) (encMessage m) =
      (@Seeded.sign (p.paramsAt N) Id _ (idHash f) (@idShake (p.paramsAt N) T)
        (@Seeded.keygenFromSeed (p.paramsAt N) Id _ (idHash f) (@idShake (p.paramsAt N) T) seed).2 m).map
        (@encSignature (p.paramsAt N)) := by
  cases p
  · have hA : @Agree (Profile.parAt .standard N) (idHash f) (@idShake (Profile.paramsAt .standard N) T) H T :=
      @Agree.mk (Profile.parAt .standard N) (idHash f) (@idShake (Profile.paramsAt .standard N) T) H T
        hH.1 (fun x length hl ↦ hH.2 x length hl) (fun _ ↦ rfl)
    exact @sign_bridge_par (Profile.parAt .standard N) (idHash f)
      (@idShake (Profile.paramsAt .standard N) T) H T hA
      (@Seeded.keygenFromSeed (Profile.paramsAt .standard N) Id _ (idHash f)
        (@idShake (Profile.paramsAt .standard N) T) seed).2 m
  · have hA : @Agree (Profile.parAt .automated N) (idHash f) (@idShake (Profile.paramsAt .automated N) T) H T :=
      @Agree.mk (Profile.parAt .automated N) (idHash f) (@idShake (Profile.paramsAt .automated N) T) H T
        hH.1 (fun x length hl ↦ hH.2 x length hl) (fun _ ↦ rfl)
    exact @sign_bridge_par (Profile.parAt .automated N) (idHash f)
      (@idShake (Profile.paramsAt .automated N) T) H T hA
      (@Seeded.keygenFromSeed (Profile.paramsAt .automated N) Id _ (idHash f)
        (@idShake (Profile.paramsAt .automated N) T) seed).2 m

theorem verify_bridge_at (p : Profile) (N : ℕ) (H : Hashes Id) (f : QueryImpl HashSpec Id)
    (T : @HashInput → @ShakeOutput (p.paramsAt N)) (hH : @HashesAgree (p.paramsAt N) H f T)
    (pk : @PublicKey (p.paramsAt N)) (m : Message) (σ : @Signature (p.paramsAt N)) :
    Gen.verify H (@encPublicKey (p.paramsAt N) pk) (encMessage m) (@encSignature (p.paramsAt N) σ) =
      @Concrete.verify (p.paramsAt N) Id _ (idHash f) pk m σ :=
  @verify_bridge_of_shape (p.paramsAt N) H f T hH (p.shapeAt N) pk m σ

/-- A signature of the spec as a signature of the proofs. -/
def decSignatureAt (p : Profile) (N : ℕ) (sig : Bytes) : @Signature (p.paramsAt N) :=
  @deserializeSignature (p.paramsAt N) sig

theorem encSignature_decSignatureAt (p : Profile) (N : ℕ) (sig : Bytes) (h : sig.length = SIG) :
    @encSignature (p.paramsAt N) (decSignatureAt p N sig) = sig := by
  have hs := p.shapeAt N
  refine @serializeSignature_deserializeSignature (p.paramsAt N) sig (h.trans ?_)
  rw [@hashBytes_eq (p.paramsAt N), @numChains_eq (p.paramsAt N), @Shape.numLayers_eq (p.paramsAt N) hs,
    @Shape.totalHeight_eq (p.paramsAt N) hs, @Shape.forsTrees_eq (p.paramsAt N) hs,
    @Shape.forsHeight_eq (p.paramsAt N) hs]
  decide

/-- Under a fixed permutation, the public key of a seed is the encoding of the proofs' public key. -/
theorem keys_fst_at (p : Profile) (N : ℕ) (σ : Equiv.Perm KeccakState) (s : Vector UInt8 32) :
    (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).1 =
      @encPublicKey (p.paramsAt N) (@Seeded.keygenFromSeed (p.paramsAt N) Id _ (idHash (@keccakOf (p.paramsAt N) σ))
        (@idShake (p.paramsAt N) (@shakeOf (p.paramsAt N) σ)) (decSeed s)).1 := by
  have h := keygen_bridge_at p N (hashesOf σ) (@keccakOf (p.paramsAt N) σ) (@shakeOf (p.paramsAt N) σ) (hashesAgree_at p N σ) (decSeed s)
  rw [encSeed_decSeed] at h
  exact congrArg Prod.fst h

/-- Under a fixed permutation, what the signer returns under the key of a seed is the encoding of
what the proofs' signer returns. -/
theorem sign_value_at (p : Profile) (N : ℕ) (σ : Equiv.Perm KeccakState) (s : Vector UInt8 32)
    (m : Vector UInt8 MSG_LEN) :
    Id.run (Gen.sign (hashesOf σ) (Id.run (Gen.keygen (hashesOf σ) s.toList p.b)).2 m.toList) =
      Option.map (@encSignature (p.paramsAt N)) (@Seeded.sign (p.paramsAt N) Id _ (idHash (@keccakOf (p.paramsAt N) σ))
        (@idShake (p.paramsAt N) (@shakeOf (p.paramsAt N) σ))
        (@Seeded.keygenFromSeed (p.paramsAt N) Id _ (idHash (@keccakOf (p.paramsAt N) σ))
          (@idShake (p.paramsAt N) (@shakeOf (p.paramsAt N) σ)) (decSeed s)).2 (decMessage m)) := by
  have hk := keygen_bridge_at p N (hashesOf σ) (@keccakOf (p.paramsAt N) σ) (@shakeOf (p.paramsAt N) σ) (hashesAgree_at p N σ) (decSeed s)
  rw [encSeed_decSeed] at hk
  have hs := sign_bridge_at p N (hashesOf σ) (@keccakOf (p.paramsAt N) σ) (@shakeOf (p.paramsAt N) σ) (hashesAgree_at p N σ) (decSeed s)
    (decMessage m)
  rw [encMessage_decMessage] at hs
  rw [← hs]
  simp only [Id.run]
  rw [hk]

/-- The scheme of a profile as the byte encoding of the proofs' scheme, whatever the limit `N` of its key. -/
noncomputable def encodingAt (p : Profile) (N : ℕ) : Model.Encoding (@rpmScheme (p.paramsAt N)) (scheme p) where
  seed := decSeed
  publicKey := @encPublicKey (p.paramsAt N)
  request := decMessage
  response := Option.map (@encSignature (p.paramsAt N))
  forgery := fun f ↦ (decMessage f.1, decSignatureAt p N f.2)
  seed_uniform := decSeed_uniform
  keysOld := fun σ s ↦ @Seeded.keygenFromSeed (p.paramsAt N) Id _ (idHash (@keccakOf (p.paramsAt N) σ))
    (@idShake (p.paramsAt N) (@shakeOf (p.paramsAt N) σ)) s
  signOld := fun σ sk m ↦ @Seeded.sign (p.paramsAt N) Id _ (idHash (@keccakOf (p.paramsAt N) σ))
    (@idShake (p.paramsAt N) (@shakeOf (p.paramsAt N) σ)) sk m
  verifyOld := fun σ pk m signature ↦
    @Concrete.verify (p.paramsAt N) Id _ (idHash (@keccakOf (p.paramsAt N) σ)) pk m signature
  keysNew := fun σ s ↦ Id.run (Gen.keygen (hashesOf σ) s.toList p.b)
  signNew := fun σ sk m ↦ Id.run (Gen.sign (hashesOf σ) sk m.toList)
  verifyNew := fun σ pk m signature ↦ Id.run (Gen.verify (hashesOf σ) pk m.toList signature)
  keysOld_eq := @simulateQ_rpm_keygen (p.paramsAt N)
  signOld_eq := @simulateQ_rpm_sign (p.paramsAt N)
  verifyOld_eq := @simulateQ_rpm_verify (p.paramsAt N)
  keysNew_eq := fun σ s ↦ simulateQ_keygen σ s.toList p.b
  signNew_eq := fun σ sk m ↦ simulateQ_sign σ sk m.toList
  verifyNew_eq := fun σ pk m signature ↦ simulateQ_verify σ pk m.toList signature
  publicKey_eq := keys_fst_at p N
  sign_eq := sign_value_at p N

/-- Security of the proofs' scheme, whatever the limit `N` of its key, is security of the scheme of
`Scheme/Spec.lean` up to `N` signing requests. -/
theorem stronglyUnforgeable_of_rpm_at (p : Profile) {N slack securityBits : ℕ}
    (h : StronglyUnforgeableOnPaths (@rpmScheme (p.paramsAt N)) N slack securityBits) :
    StronglyUnforgeableOnPaths (scheme p) N slack securityBits := by
  refine (encodingAt p N).stronglyUnforgeable (fun σ pk f L hv hw ↦ ?_) h
  dsimp only [encodingAt] at hv hw ⊢
  obtain ⟨-, hsig⟩ := verify_lengths _ _ _ _ hv
  have hv' : Id.run (Gen.verify (hashesOf σ) (@encPublicKey (p.paramsAt N) pk)
      (encMessage (decMessage f.1))
      (@encSignature (p.paramsAt N) (decSignatureAt p N f.2))) = true := by
    rw [encMessage_decMessage, encSignature_decSignatureAt p N _ hsig]
    exact hv
  rw [verify_bridge_at p N (hashesOf σ) (@keccakOf (p.paramsAt N) σ) (@shakeOf (p.paramsAt N) σ)
    (hashesAgree_at p N σ)] at hv'
  refine ⟨hv', ?_⟩
  rintro ⟨entry, hentry, h1, h2⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hentry
  refine hw ⟨_, List.mem_map.mpr ⟨x, hx, rfl⟩, ?_, ?_⟩
  · have := congrArg encMessage h1
    rw [encMessage_decMessage, encMessage_decMessage] at this
    exact Vector.toList_inj.mp this
  · show Option.map (@encSignature (p.paramsAt N)) x.2 = some f.2
    rw [show x.2 = some (decSignatureAt p N f.2) from h2, Option.map_some,
      encSignature_decSignatureAt p N _ hsig]

end leanSphincs.Spec
