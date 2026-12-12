module

public import Proof.Own.Closing
public import Proof.Certificates.H28Bits

@[expose] public section

/-! Proofs of the lifetimes below 159 bits of the key of height 28, at the adversary's own count: an adversary
that itself makes at most `q` hash calls forges with probability at most `(q + 900) / 2^bits`, where 900 is the
898 hash calls of one verification and 2 (`SecurityBits`, `Rom/Game.lean`). Each theorem holds for every
`Params` with the key's fields and applies the closing theorem of a level below `D - 1` bits
(`det_bitsUnifiedAt`, `Own/Closing.lean`) to a certificate of `Certificates/H28Bits.lean`. -/

namespace leanSphincs.LifetimesH28

open Security ForsPotential

/-- Every instance kept, 144 bits: 88,970,000 signatures. -/
theorem kept28_bits144 (P : Params) (hb0 : 0 < keptHeight topLayer) (hD : digestBits = 160)
    (hv : numChains ≤ 40) (hnb : EncodingCode.neighborBound + 1 = 1561)
    (hH : totalHeight = 28) (hb : subtreeHeight = 28) (hk : forsTrees = 17) (ha : forsHeight = 10)
    (hV : verifierHashCalls = 898) (hN : signatureLimit = 88970000) :
    SecurityBits P 144 900 := by
  have h := @det_bitsUnifiedAt P hb0 160 144 40 28 28 17 10 88970000 hD (by decide) hv (by decide) hnb hH hb hk ha
    hN (by omega) Unified.cert_h28_b28_bits144 Unified.cert_h28_b28_bits144_ok (by decide)
  rwa [hV] at h

/-- Every instance kept, 128 bits: 454,300,000 signatures. -/
theorem kept28_bits128 (P : Params) (hb0 : 0 < keptHeight topLayer) (hD : digestBits = 160)
    (hv : numChains ≤ 40) (hnb : EncodingCode.neighborBound + 1 = 1561)
    (hH : totalHeight = 28) (hb : subtreeHeight = 28) (hk : forsTrees = 17) (ha : forsHeight = 10)
    (hV : verifierHashCalls = 898) (hN : signatureLimit = 454300000) :
    SecurityBits P 128 900 := by
  have h := @det_bitsUnifiedAt P hb0 160 128 40 28 28 17 10 454300000 hD (by decide) hv (by decide) hnb hH hb hk ha
    hN (by omega) Unified.cert_h28_b28_bits128 Unified.cert_h28_b28_bits128_ok (by decide)
  rwa [hV] at h

/-- Every instance kept, 100 bits: 1,044,000,000 signatures. -/
theorem kept28_bits100 (P : Params) (hb0 : 0 < keptHeight topLayer) (hD : digestBits = 160)
    (hv : numChains ≤ 40) (hnb : EncodingCode.neighborBound + 1 = 1561)
    (hH : totalHeight = 28) (hb : subtreeHeight = 28) (hk : forsTrees = 17) (ha : forsHeight = 10)
    (hV : verifierHashCalls = 898) (hN : signatureLimit = 1044000000) :
    SecurityBits P 100 900 := by
  have h := @det_bitsUnifiedAt P hb0 160 100 40 28 28 17 10 1044000000 hD (by decide) hv (by decide) hnb hH hb hk ha
    hN (by omega) Unified.cert_h28_b28_bits100 Unified.cert_h28_b28_bits100_ok (by decide)
  rwa [hV] at h

/-- The instances below 2^20 (2^10 of the 2^18 leaves of the top layer), 144 bits: 842,300 signatures. -/
theorem kept20_bits144 (P : Params) (hb0 : 0 < keptHeight topLayer) (hD : digestBits = 160)
    (hv : numChains ≤ 40) (hnb : EncodingCode.neighborBound + 1 = 1561)
    (hH : totalHeight = 28) (hb : subtreeHeight = 20) (hk : forsTrees = 17) (ha : forsHeight = 10)
    (hV : verifierHashCalls = 898) (hN : signatureLimit = 842300) :
    SecurityBits P 144 900 := by
  have h := @det_bitsUnifiedAt P hb0 160 144 40 28 20 17 10 842300 hD (by decide) hv (by decide) hnb hH hb hk ha
    hN (by omega) Unified.cert_h28_b20_bits144 Unified.cert_h28_b20_bits144_ok (by decide)
  rwa [hV] at h

/-- The instances below 2^20 (2^10 of the 2^18 leaves of the top layer), 128 bits: 2,880,000 signatures. -/
theorem kept20_bits128 (P : Params) (hb0 : 0 < keptHeight topLayer) (hD : digestBits = 160)
    (hv : numChains ≤ 40) (hnb : EncodingCode.neighborBound + 1 = 1561)
    (hH : totalHeight = 28) (hb : subtreeHeight = 20) (hk : forsTrees = 17) (ha : forsHeight = 10)
    (hV : verifierHashCalls = 898) (hN : signatureLimit = 2880000) :
    SecurityBits P 128 900 := by
  have h := @det_bitsUnifiedAt P hb0 160 128 40 28 20 17 10 2880000 hD (by decide) hv (by decide) hnb hH hb hk ha
    hN (by omega) Unified.cert_h28_b20_bits128 Unified.cert_h28_b20_bits128_ok (by decide)
  rwa [hV] at h

/-- The instances below 2^20 (2^10 of the 2^18 leaves of the top layer), 100 bits: 4,684,000 signatures. -/
theorem kept20_bits100 (P : Params) (hb0 : 0 < keptHeight topLayer) (hD : digestBits = 160)
    (hv : numChains ≤ 40) (hnb : EncodingCode.neighborBound + 1 = 1561)
    (hH : totalHeight = 28) (hb : subtreeHeight = 20) (hk : forsTrees = 17) (ha : forsHeight = 10)
    (hV : verifierHashCalls = 898) (hN : signatureLimit = 4684000) :
    SecurityBits P 100 900 := by
  have h := @det_bitsUnifiedAt P hb0 160 100 40 28 20 17 10 4684000 hD (by decide) hv (by decide) hnb hH hb hk ha
    hN (by omega) Unified.cert_h28_b20_bits100 Unified.cert_h28_b20_bits100_ok (by decide)
  rwa [hV] at h

end leanSphincs.LifetimesH28
