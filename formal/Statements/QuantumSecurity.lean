module

public import Model.Quantum.SufCma
public import Scheme.Spec
import Proof.Quantum.Main

/-!
# leanSPHINCS: quantum strong unforgeability (SUF-CMA) theorems

The SUF-CMA game (`Model/Quantum/SufCma.lean`) in the quantum random permutation model (QRPM) with
one uniform permutation `π` of the 1,600-bit Keccak state shared by key generation, signing,
verification, and the adversary:

- In each of `q` rounds the adversary queries `P` slots in parallel, choosing forward (`π`) or
  inverse (`π⁻¹`) coherently in superposition with XOR response registers (`(x, y) ↦ (x, y ⊕ π±¹ x)`).
- Signing requests are classical; every request counts (including repeats and requests returning `none`).
- Honest key generation, signing, and verification calls are not charged to `q` (their contribution
  is absorbed into the query-independent proof floor).
- Only runs staying within all budgets count toward the winning probability (in-event budgets, not
  conditioned).

The first two theorems bound single-user security (`maxUsers := 1`); the last two bound multi-user
security for up to `2^40` users under both a shared signing cap across all users and an independent
per-user signing cap. Each theorem gives an exact closed-form bound for all `(P, q)` together with a
sharper `1/2` success guarantee at depth `q ≤ 2^40`. See `SECURITYMODEL.md` for bit-security
interpretation, depth/width tradeoffs (`MAXDEPTH`), and the underlying un-expanded amplitude curves.
-/

@[expose] public section

namespace leanSphincs

open scoped ENNReal

/-- Single-user QRPM strong unforgeability for the `standard` profile (`maxUsers := 1`, at most
130,687 classical signing requests, `q` rounds of `P` parallel coherent `π`/`π⁻¹` slots, honest
calls uncharged to `q`).

Closed-form constants come from applying Cauchy–Schwarz `(a + b + d)² ≤ 3(a² + b² + d²)` to the
un-expanded amplitude bound with `2P` simulated direct slots:
- `5400 = 3 · 2 · 30²` (per-round depth coefficient `30` from the `standard` FORS/chain price);
- `3456 = 3 · 2 · 24²` and `2^20` (scan-window coefficient `24` and `standard` search window `2^20`);
- `2^160 = (2^80)²` (20-byte hash output width);
- `3 / 2^56 = 3 · (2^-28)²` (query-independent proof floor from sponge/transcript collision terms,
  not an attack).

The second conjunct uses the sharper un-expanded amplitude curve: at depth `q ≤ 2^40` and total
work `P · q ≤ 2^108` query slots, the forging probability is at most `1/2`. See `SECURITYMODEL.md`. -/
theorem qrpmUnforgeabilityStandard (P q : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
      (maxUsers := 1) (width := P) (maxSignings := 130_687) (maxTotalSignings := none) (q := q)
      (((5400 * P * q ^ 2 + 3456 * P * q * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 56) ∧
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 108 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 1) (width := P) (maxSignings := 130_687) (maxTotalSignings := none) (q := q)
        (1 / 2)) :=
  Proof.Quantum.qrpmUnforgeabilityStandard_proof P q

/-- Single-user QRPM strong unforgeability for the `automated` profile (`maxUsers := 1`, at most
33,981,680 classical signing requests, `q` rounds of `P` parallel coherent `π`/`π⁻¹` slots, honest
calls uncharged to `q`).

Closed-form constants come from Cauchy–Schwarz on the un-expanded amplitude bound with `2P`
simulated direct slots:
- `7776 = 3 · 2 · 36²` (per-round depth coefficient `36` from the `automated` FORS/chain price);
- `3456 = 3 · 2 · 24²` (scan-window coefficient `24`, with `automated` window factor `1`);
- `2^160 = (2^80)²` (20-byte hash output width);
- `3 / 2^56 = 3 · (2^-28)²` (query-independent proof floor, not an attack).

The second conjunct uses the sharper un-expanded amplitude curve: at depth `q ≤ 2^40` and total
work `P · q ≤ 2^107` query slots, the forging probability is at most `1/2`. See `SECURITYMODEL.md`. -/
theorem qrpmUnforgeabilityAutomated (P q : ℕ) :
    Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
      (maxUsers := 1) (width := P) (maxSignings := 33_981_680) (maxTotalSignings := none) (q := q)
      (((7776 * P * q ^ 2 + 3456 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 3 / 2 ^ 56) ∧
    (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 107 →
      Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 1) (width := P) (maxSignings := 33_981_680) (maxTotalSignings := none) (q := q)
        (1 / 2)) :=
  Proof.Quantum.qrpmUnforgeabilityAutomated_proof P q

/-- Multi-user QRPM strong unforgeability for the `standard` profile (`1 ≤ numUsers ≤ 2^40`, at
most 130,687 classical signing requests per user, `q` rounds of `P` parallel coherent `π`/`π⁻¹`
slots, honest calls uncharged to `q`), under two signing policies:

1. **Shared signing cap** (`maxTotalSignings := some 130_687`, at most 130,687 signing requests
   across all users combined): closed-form coefficient `7_168` (`⌈3 · 2 · a²⌉` at the shared
   multi-user FORS/chain price) and `1/2` bound at `q ≤ 2^40`, `P · q ≤ 2^107`.
2. **Per-user signing cap** (`maxTotalSignings := none`, up to 130,687 signing requests for each
   of the up to `2^40` users independently): closed-form coefficient `768_759_040` and `1/2` bound
   at `q ≤ 2^40`, `P · q ≤ 2^91`.

In both policies, `155_526 = 3 · 2 · 161²` with window `2^20` bounds the multi-user scan-window
term, `2^160` is the squared 20-byte hash width, and `1 / 2^12` is the query-independent proof
floor at `2^40` users (`3 · 2^40 / 2^54 < 1 / 2^12`, a proof artifact rather than an attack; it
shrinks by `2^10` per `2^10`-factor drop in population). See `SECURITYMODEL.md`. -/
theorem multiUserQrpmUnforgeabilityStandard (P q : ℕ) :
    (Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 2 ^ 40) (width := P) (maxSignings := 130_687)
        (maxTotalSignings := some 130_687) (q := q)
        (((7_168 * P * q ^ 2 + 155_526 * P * q * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12) ∧
      (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 107 →
        Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
          (maxUsers := 2 ^ 40) (width := P) (maxSignings := 130_687)
          (maxTotalSignings := some 130_687) (q := q) (1 / 2))) ∧
    (Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
        (maxUsers := 2 ^ 40) (width := P) (maxSignings := 130_687)
        (maxTotalSignings := none) (q := q)
        (((768_759_040 * P * q ^ 2 + 155_526 * P * q * 2 ^ 20 : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12) ∧
      (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 91 →
        Model.Quantum.StronglyUnforgeable (Spec.scheme .standard)
          (maxUsers := 2 ^ 40) (width := P) (maxSignings := 130_687)
          (maxTotalSignings := none) (q := q) (1 / 2))) :=
  Proof.Quantum.multiUserQrpmUnforgeabilityStandard_proof P q

/-- Multi-user QRPM strong unforgeability for the `automated` profile (`1 ≤ numUsers ≤ 2^40`, at
most 33,981,680 classical signing requests per user, `q` rounds of `P` parallel coherent `π`/`π⁻¹`
slots, honest calls uncharged to `q`), under two signing policies:

1. **Shared signing cap** (`maxTotalSignings := some 33_981_680`, at most 33,981,680 signing
   requests across all users combined): closed-form coefficient `9_873` and `1/2` bound at
   `q ≤ 2^40`, `P · q ≤ 2^107`.
2. **Per-user signing cap** (`maxTotalSignings := none`, up to 33,981,680 signing requests for each
   of the up to `2^40` users independently): closed-form coefficient `69_234_809` and `1/2` bound
   at `q ≤ 2^40`, `P · q ≤ 2^94`.

In both policies, `155_526 = 3 · 2 · 161²` (with `automated` window factor `1`) bounds the
multi-user scan-window term, `2^160` is the squared 20-byte hash width, and `1 / 2^12` is the
query-independent proof floor at `2^40` users (`3 · 2^40 / 2^54 < 1 / 2^12`, a proof artifact
rather than an attack). See `SECURITYMODEL.md`. -/
theorem multiUserQrpmUnforgeabilityAutomated (P q : ℕ) :
    (Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 2 ^ 40) (width := P) (maxSignings := 33_981_680)
        (maxTotalSignings := some 33_981_680) (q := q)
        (((9_873 * P * q ^ 2 + 155_526 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12) ∧
      (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 107 →
        Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
          (maxUsers := 2 ^ 40) (width := P) (maxSignings := 33_981_680)
          (maxTotalSignings := some 33_981_680) (q := q) (1 / 2))) ∧
    (Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
        (maxUsers := 2 ^ 40) (width := P) (maxSignings := 33_981_680)
        (maxTotalSignings := none) (q := q)
        (((69_234_809 * P * q ^ 2 + 155_526 * P * q : ℕ) : ℝ≥0∞) / 2 ^ 160 + 1 / 2 ^ 12) ∧
      (q ≤ 2 ^ 40 → P * q ≤ 2 ^ 94 →
        Model.Quantum.StronglyUnforgeable (Spec.scheme .automated)
          (maxUsers := 2 ^ 40) (width := P) (maxSignings := 33_981_680)
          (maxTotalSignings := none) (q := q) (1 / 2))) :=
  Proof.Quantum.multiUserQrpmUnforgeabilityAutomated_proof P q

end leanSphincs
