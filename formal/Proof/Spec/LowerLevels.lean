module

public import Proof.LifetimesH28Bits
public import Proof.Rpm.Headline
public import Proof.Spec.MainAt

@[expose] public section

/-! The two profiles below 159 bits. A key that signs more than the profile's limit keeps fewer bits: the
lifetimes of `Proof/LifetimesH28Bits.lean`, at the adversary's own count, carried to the scheme of
`Scheme/Spec.lean` over the permutation (`stronglyUnforgeable_of_ownBits`), as `Proof/Rom/Security.lean`,
`Proof/Rpm/Keys.lean` and `Proof/Spec/Main.lean` carry the lifetimes at 159 bits. -/

namespace leanSphincs.Spec

open Model

open Rpm.Cost in
/-- `bits` bits at the adversary's own count, for the key of a profile with the limit `N`, are `bits` bits of
the scheme of `Scheme/Spec.lean` up to `N` signing requests, with the slack 918 of a verification, when the
honest parties make at most `2^70` permutation calls. -/
theorem stronglyUnforgeable_of_ownBits (p : Profile) {N bits : ℕ} (h : SecurityBits (p.paramsAt N) bits 900)
    (hlow : 70 ≤ bits) (hhigh : 3 * bits + 2 ≤ 509)
    (hhonest : letI := p.paramsAt N; keygenCost + N * signCost + verifierCost ≤ 2 ^ 70) :
    StronglyUnforgeableOnPaths (scheme p) N 918 bits := by
  have hN : @signatureLimit (p.paramsAt N) = N := by cases p <;> rfl
  have h1 := @Rpm.stronglyUnforgeable_of_ownBits (p.paramsAt N) bits 900 h hlow hhigh (by rw [hN]; exact hhonest)
  rw [hN] at h1
  let _ := p.paramsAt N
  exact stronglyUnforgeable_of_rpm_at p (Rpm.stronglyUnforgeable_mono_slack h1 (by norm_num))

/-- The standard profile keeps 144 bits up to 842,300 signing requests. -/
theorem standardUsers144 : StronglyUnforgeableOnPaths (scheme .standard) 842_300 918 144 :=
  stronglyUnforgeable_of_ownBits .standard
    (LifetimesH28.kept20_bits144 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (@Security.verifierHashCalls_h28 (Profile.paramsAt .standard 842_300) rfl rfl rfl rfl) (by decide))
    (by norm_num) (by norm_num) (by decide +kernel)

/-- The standard profile keeps 128 bits up to 3,343,000 signing requests. -/
theorem standardUsers128 : StronglyUnforgeableOnPaths (scheme .standard) 3_343_000 918 128 :=
  stronglyUnforgeable_of_ownBits .standard
    (LifetimesH28.kept20_bits128 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (@Security.verifierHashCalls_h28 (Profile.paramsAt .standard 3_343_000) rfl rfl rfl rfl) (by decide))
    (by norm_num) (by norm_num) (by decide +kernel)

/-- The standard profile keeps 100 bits up to 18,860,000 signing requests. -/
theorem standardUsers100 : StronglyUnforgeableOnPaths (scheme .standard) 18_860_000 918 100 :=
  stronglyUnforgeable_of_ownBits .standard
    (LifetimesH28.kept20_bits100 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (@Security.verifierHashCalls_h28 (Profile.paramsAt .standard 18_860_000) rfl rfl rfl rfl) (by decide))
    (by norm_num) (by norm_num) (by decide +kernel)

/-- The automated profile keeps 144 bits up to 88,970,000 signing requests. -/
theorem automatedUsers144 : StronglyUnforgeableOnPaths (scheme .automated) 88_970_000 918 144 :=
  stronglyUnforgeable_of_ownBits .automated
    (LifetimesH28.kept28_bits144 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (@Security.verifierHashCalls_h28 (Profile.paramsAt .automated 88_970_000) rfl rfl rfl rfl) (by decide))
    (by norm_num) (by norm_num) (by decide +kernel)

/-- The automated profile keeps 128 bits up to 454,300,000 signing requests. -/
theorem automatedUsers128 : StronglyUnforgeableOnPaths (scheme .automated) 454_300_000 918 128 :=
  stronglyUnforgeable_of_ownBits .automated
    (LifetimesH28.kept28_bits128 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (@Security.verifierHashCalls_h28 (Profile.paramsAt .automated 454_300_000) rfl rfl rfl rfl) (by decide))
    (by norm_num) (by norm_num) (by decide +kernel)

/-- The automated profile keeps 100 bits up to 3,114,000,000 signing requests. -/
theorem automatedUsers100 : StronglyUnforgeableOnPaths (scheme .automated) 3_114_000_000 918 100 :=
  stronglyUnforgeable_of_ownBits .automated
    (LifetimesH28.kept28_bits100 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide)
      (@Security.verifierHashCalls_h28 (Profile.paramsAt .automated 3_114_000_000) rfl rfl rfl rfl) (by decide))
    (by norm_num) (by norm_num) (by decide +kernel)

end leanSphincs.Spec
