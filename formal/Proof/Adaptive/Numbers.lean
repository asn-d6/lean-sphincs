module

public import Proof.Adaptive.Interface

@[expose] public section

/-! The numbers of the adaptive signing bound: a certificate for each key, over `limit + 1`
signatures (`CertificateN`). Each `T` is the least for which such numbers exist: the main inequality
asks `(T + 1) log z ≥ log ((N + 1) Mg z Mc³) + 144 log 2` (up to the room `2^-200`), whose right
side over `log z` is at least 218,175.75 for the standard users and 225,929.84 for the automated
users. -/

open ENNReal

namespace leanSphincs.Signing

/-- The main inequality of `CertificateN` over the reals, from bounds on its powers. -/
theorem real_mainN {rg rc z Mg Mc L : ℝ} {n N : ℕ} (hrg : 0 ≤ rg) (hrc : 0 ≤ rc) (hz : 1 ≤ z)
    (hMg : 0 ≤ Mg) (hMc : 0 ≤ Mc) (hL : 0 < L) (hlow : L ≤ z ^ n) (hup : z ^ n ≤ 2 ^ 250)
    (hg : (rg * z ^ 2) ^ 2 ^ 32 ≤ (1 / 2) ^ 400) (hc : (rc * z) ^ 2 ^ 32 ≤ (1 / 2) ^ 400)
    (h : ((N + 1 : ℕ) : ℝ) * ((Mg + 2 ^ 250 * (1 / 2) ^ 400) * z ^ 2 *
        (Mc + 2 ^ 250 * (1 / 2) ^ 400) ^ 3 / L) + 2⁻¹ ^ 180 ≤ 2⁻¹ ^ 160) :
    ((N + 1 : ℕ) : ℝ) * ((Mg + z ^ n * (rg * z ^ 2) ^ 2 ^ 32) * z ^ 2 *
        (Mc + z ^ n * (rc * z) ^ 2 ^ 32) ^ 3 / z ^ n) + 2⁻¹ ^ 180 ≤ 2⁻¹ ^ 160 := by
  have hz0 : 0 ≤ z := by linarith
  have h1 : z ^ n * (rg * z ^ 2) ^ 2 ^ 32 ≤ 2 ^ 250 * (1 / 2) ^ 400 :=
    mul_le_mul hup hg (by positivity) (by positivity)
  have h2 : z ^ n * (rc * z) ^ 2 ^ 32 ≤ 2 ^ 250 * (1 / 2) ^ 400 :=
    mul_le_mul hup hc (by positivity) (by positivity)
  refine le_trans ?_ h
  gcongr

/-- A certificate over the reals is a certificate. -/
theorem certificateN_of_real {rg rc z Mg Mc : ℝ} {T N : ℕ} (hrg0 : 0 ≤ rg) (hrg1 : rg ≤ 1)
    (hrc0 : 0 ≤ rc) (hrc1 : rc ≤ 1) (hz : 1 ≤ z)
    (hMg : (1 - rg) * z ^ 2 + rg * z ^ 2 * Mg ≤ Mg) (hzMg : z ^ 2 ≤ Mg)
    (hMc : (1 - rc) * z + rc * z * Mc ≤ Mc) (hzMc : z ≤ Mc)
    (h : ((N + 1 : ℕ) : ℝ) * ((Mg + z ^ (T + 1) * (rg * z ^ 2) ^ 2 ^ 32) * z ^ 2 *
        (Mc + z ^ (T + 1) * (rc * z) ^ 2 ^ 32) ^ 3 / z ^ (T + 1)) + 2⁻¹ ^ 180 ≤ 2⁻¹ ^ 160) :
    CertificateN (ENNReal.ofReal rg) (ENNReal.ofReal rc) T N := by
  have hz0 : 0 < z := by linarith
  have hMg0 : 0 ≤ Mg := by nlinarith
  have hMc0 : 0 ≤ Mc := by linarith
  have fix : ∀ (w r M : ℝ), 0 ≤ w → 0 ≤ r → r ≤ 1 → 0 ≤ M → (1 - r) * w + r * w * M ≤ M →
      (1 - ENNReal.ofReal r) * ENNReal.ofReal w +
        ENNReal.ofReal r * ENNReal.ofReal w * ENNReal.ofReal M ≤ ENNReal.ofReal M := by
    intro w r M hw0 hr0 hr1 hM0 hle
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hr0, ← ENNReal.ofReal_mul (sub_nonneg.2 hr1),
      ← ENNReal.ofReal_mul hr0, ← ENNReal.ofReal_mul (mul_nonneg hr0 hw0),
      ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 hr1) hw0)
        (mul_nonneg (mul_nonneg hr0 hw0) hM0)]
    exact ENNReal.ofReal_le_ofReal hle
  have hz2 : ENNReal.ofReal (z ^ 2) = ENNReal.ofReal z ^ 2 := ENNReal.ofReal_pow hz0.le 2
  refine ⟨ENNReal.ofReal z, ENNReal.ofReal Mg, ENNReal.ofReal Mc, ?_, ENNReal.ofReal_ne_top,
    hz2 ▸ fix (z ^ 2) rg Mg (by positivity) hrg0 hrg1 hMg0 hMg,
    hz2 ▸ ENNReal.ofReal_le_ofReal hzMg,
    fix z rc Mc hz0.le hrc0 hrc1 hMc0 hMc, ENNReal.ofReal_le_ofReal hzMc, ?_⟩
  · rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hz
  · have key := ENNReal.ofReal_le_ofReal h
    simp (disch := positivity) only [ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_pow,
      ENNReal.ofReal_div_of_pos, ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_natCast,
      ENNReal.ofReal_ofNat] at key
    exact key

set_option exponentiation.threshold 600 in
/-- The standard users: 275,891 search queries over 68,501 signatures, at `z = 2063 / 2062`. -/
theorem certificateN_standard :
    CertificateN (1 - ((2 : ℝ≥0∞) ^ 8)⁻¹) rejectShare 275_891 68_500 := by
  have hg : (1 - ((2 : ℝ≥0∞) ^ 8)⁻¹) = ENNReal.ofReal (1 - (2 ^ 8)⁻¹) := by
    simp (disch := positivity) only [ENNReal.ofReal_sub, ENNReal.ofReal_one,
      ENNReal.ofReal_inv_of_pos, ENNReal.ofReal_pow, ENNReal.ofReal_ofNat]
  rw [hg, rejectShare_eq]
  refine certificateN_of_real (z := 2063 / 2062) (Mg := 4255969 / 3199969)
    (Mc := 11675586646231701179153967513693732153916741355 /
      257605104584022130687679758097771062854768363)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  refine real_mainN (L := 12409183040874679415503967021579907570303166098781544923539)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ (by norm_num)
  · exact le_pow_of_nat (a := 2062) (b := 2063)
      (c := 12409183040874679415503967021579907570303166098781544923539) (by norm_num) (by norm_num)
      (by norm_num) (by decide +kernel)
  · exact pow_le_of_nat (a := 2062) (b := 2063) (by norm_num) (by norm_num) (by decide +kernel)
  · exact pow_le_tiny (c := 1085272095) (d := 1088472064) 8 24 (by norm_num) (by norm_num) rfl
      (by norm_num) (by decide +kernel)
  · exact pow_le_tiny (c := 23543620333772930175806797672280773998706933541141)
      (d := 23543877938877514197937485352038871769769788309504) 16 16 (by norm_num) (by norm_num) rfl
      (by norm_num) (by decide +kernel)

set_option exponentiation.threshold 600 in
/-- The automated users: 284,134 search queries over 4,960,001 signatures, at `z = 4123 / 4121`. -/
theorem certificateN_automated :
    CertificateN (1 - ((2 : ℝ≥0∞) ^ 0)⁻¹) rejectShare 284_134 4_960_000 := by
  have hg : (1 - ((2 : ℝ≥0∞) ^ 0)⁻¹) = ENNReal.ofReal 0 := by simp
  rw [hg, rejectShare_eq]
  refine certificateN_of_real (z := 4123 / 4121) (Mg := 16999129 / 16982641)
    (Mc := 23334194736991422182090066921453833092873836455 /
      498231653696064085157491410261910910749890471)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ?_
  refine real_mainN (L := 746120327818647282617704063885772476589082560740947444499812)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ?_ ?_ ?_ ?_ (by norm_num)
  · exact le_pow_of_nat (a := 4121) (b := 4123)
      (c := 746120327818647282617704063885772476589082560740947444499812) (by norm_num)
      (by norm_num) (by norm_num) (by decide +kernel)
  · exact pow_le_of_nat (a := 4121) (b := 4123) (by norm_num) (by norm_num) (by decide +kernel)
  · rw [zero_mul, zero_pow (by norm_num)]
    positivity
  · exact pow_le_tiny (c := 47053003701476389294644414349400693745355640809561)
      (d := 47053501933130085358729571840810955656266390700032) 16 16 (by norm_num) (by norm_num) rfl
      (by norm_num) (by decide +kernel)

end leanSphincs.Signing

end
