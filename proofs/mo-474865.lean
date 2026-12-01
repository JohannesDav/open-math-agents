import OMAStatements.S_mo_474865

namespace Mo474865

open PowerSeries Finset BigOperators

private def signedStirling (j i : ℕ) : ℤ :=
  (-1 : ℤ) ^ (j - i) * (Nat.stirlingFirst j i : ℤ)

private def satisfiesRecurrence (q : ℕ) (b : ℕ → ℤ) : Prop :=
  b 0 = 1 ∧ ∀ m n k : ℕ,
    b (2 ^ m * (2 ^ n * (2 * k + 1) - 1)) =
      ∑ i ∈ Finset.Icc 1 (m + 1), b (2 ^ i * k) * (-(q : ℤ)) ^ (m + 1 - i) *
        ∑ j ∈ Finset.Icc i (m + 1),
          (j : ℤ) ^ n * signedStirling j i * (Nat.stirlingSecond (m + 1) j : ℤ)

private def partialSumEGF (b : ℕ → ℤ) : PowerSeries ℚ :=
  PowerSeries.mk fun
    | 0 => 1
    | n + 1 => (↑((∑ k ∈ Finset.range (2 ^ n), b k) : ℤ) : ℚ) /
        ((n + 1).factorial : ℚ)

private def exponent (q : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun
    | 0 => 0
    | n + 1 => (∑ k ∈ Finset.range (n + 1),
        (k.factorial : ℚ) * (Nat.stirlingSecond n k : ℚ) * ((q : ℚ) - 1) ^ (n - k)) /
        ((n + 1).factorial : ℚ)

/-! ### Part 1: Falling factorials and Stirling inversion -/

def descFact {R : Type*} [Ring R] (x : R) : ℕ → R
  | 0 => 1
  | n + 1 => descFact x n * (x - n)

lemma signedStirling_zero_zero : signedStirling 0 0 = 1 := by
  simp [signedStirling]

lemma signedStirling_succ_zero (n : ℕ) : signedStirling (n + 1) 0 = 0 := by
  simp [signedStirling]

lemma signedStirling_of_lt {j i : ℕ} (h : j < i) : signedStirling j i = 0 := by
  simp [signedStirling, Nat.stirlingFirst_eq_zero_of_lt h]

lemma signedStirling_succ_succ (n i : ℕ) :
    signedStirling (n + 1) (i + 1) =
      signedStirling n i - (n : ℤ) * signedStirling n (i + 1) := by
  by_cases h : i ≤ n
  · by_cases h' : i + 1 ≤ n
    · simp only [signedStirling, Nat.stirlingFirst_succ_succ, Nat.cast_add, Nat.cast_mul]
      have h1 : n + 1 - (i + 1) = n - i := by omega
      have h2 : n - i = (n - (i + 1)) + 1 := by omega
      rw [h1, mul_add]
      have hterm : (-1 : ℤ) ^ (n - i) * ((n : ℤ) * (Nat.stirlingFirst n (i + 1) : ℤ)) =
          -((n : ℤ) * ((-1 : ℤ) ^ (n - (i + 1)) * (Nat.stirlingFirst n (i + 1) : ℤ))) := by
        rw [h2, pow_succ]; ring
      rw [hterm]; ring
    · have hi : i = n := by omega
      subst hi
      simp [signedStirling, Nat.stirlingFirst_succ_succ, Nat.stirlingFirst_eq_zero_of_lt]
  · have h1 : n + 1 < i + 1 := by omega
    have h2 : n < i := by omega
    have h3 : n < i + 1 := by omega
    simp [signedStirling_of_lt h1, signedStirling_of_lt h2, signedStirling_of_lt h3]

lemma sum_signedStirling_mul_pow {R : Type*} [CommRing R] (n : ℕ) (x : R) :
    ∑ i ∈ range (n + 1), (signedStirling n i : R) * x ^ i = descFact x n := by
  induction n with
  | zero => simp [descFact, signedStirling_zero_zero]
  | succ n ih =>
    rw [descFact, ← ih]
    rw [sum_range_succ', signedStirling_succ_zero, Int.cast_zero, zero_mul, add_zero]
    simp_rw [signedStirling_succ_succ, Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_mul]
    rw [sum_sub_distrib]
    have hA : ∑ i ∈ range (n + 1), (signedStirling n i : R) * x ^ (i + 1) =
        (∑ i ∈ range (n + 1), (signedStirling n i : R) * x ^ i) * x := by
      rw [sum_mul]; refine sum_congr rfl fun i _ => ?_; rw [pow_succ]; ring
    have hB : ∑ i ∈ range (n + 1), (n : R) * (signedStirling n (i + 1) : R) * x ^ (i + 1) =
        (∑ i ∈ range (n + 1), (signedStirling n i : R) * x ^ i) * (n : R) := by
      rw [sum_mul]
      have h0 : ∑ i ∈ range (n + 1), (signedStirling n i : R) * x ^ i * (n : R) =
          ∑ i ∈ range n, (signedStirling n (i + 1) : R) * x ^ (i + 1) * (n : R) := by
        cases n with
        | zero => simp
        | succ m =>
          rw [sum_range_succ', signedStirling_succ_zero, Int.cast_zero, zero_mul, zero_mul, add_zero]
      rw [h0, sum_range_succ, signedStirling_of_lt (Nat.lt_succ_self n), Int.cast_zero,
        mul_zero, zero_mul, add_zero]
      refine sum_congr rfl fun i _ => by ring
    rw [hA, hB, mul_sub]

lemma sum_stirlingSecond_mul_descFact {R : Type*} [CommRing R] (m : ℕ) (x : R) :
    ∑ j ∈ range (m + 1), (Nat.stirlingSecond m j : R) * descFact x j = x ^ m := by
  induction m with
  | zero => simp [descFact]
  | succ m ih =>
    rw [pow_succ, ← ih, sum_mul]
    rw [sum_range_succ', Nat.stirlingSecond_succ_zero, Nat.cast_zero, zero_mul, add_zero]
    simp_rw [Nat.stirlingSecond_succ_succ, Nat.cast_add, Nat.cast_mul, add_mul]
    rw [sum_add_distrib]
    have h1 : ∑ j ∈ range (m + 1), (Nat.stirlingSecond m j : R) * descFact x (j + 1) =
        ∑ j ∈ range (m + 1), (Nat.stirlingSecond m j : R) * (descFact x j * x - descFact x j * (j : R)) := by
      refine sum_congr rfl fun j _ => ?_; rw [descFact]; ring
    rw [h1]
    simp_rw [mul_sub, sum_sub_distrib]
    have h2 : ∑ j ∈ range (m + 1), ((j + 1 : ℕ) : R) * (Nat.stirlingSecond m (j + 1) : R) * descFact x (j + 1) =
        ∑ j ∈ range (m + 1), (Nat.stirlingSecond m j : R) * (descFact x j * (j : R)) := by
      rw [sum_range_succ, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self m),
        Nat.cast_zero, mul_zero, zero_mul, add_zero]
      rw [sum_range_succ']
      simp only [Nat.cast_zero, mul_zero, add_zero]
      refine sum_congr rfl fun j _ => by push_cast; ring
    rw [h2]
    have h3 : ∑ j ∈ range (m + 1), (Nat.stirlingSecond m j : R) * (descFact x j * x) =
        ∑ j ∈ range (m + 1), (Nat.stirlingSecond m j : R) * descFact x j * x := by
      refine sum_congr rfl fun j _ => by ring
    rw [h3]; abel

lemma stirling_inv (m i : ℕ) (hi : i ≤ m) :
    ∑ j ∈ Icc i m, signedStirling j i * (Nat.stirlingSecond m j : ℤ) =
      if i = m then 1 else 0 := by
  have hpoly : (∑ j ∈ range (m + 1),
      (Nat.stirlingSecond m j : Polynomial ℚ) *
        (∑ k ∈ range (j + 1), (signedStirling j k : Polynomial ℚ) * Polynomial.X ^ k)) =
      Polynomial.X ^ m := by
    simp_rw [sum_signedStirling_mul_pow]
    exact sum_stirlingSecond_mul_descFact m Polynomial.X
  have hswap : (∑ j ∈ range (m + 1),
      (Nat.stirlingSecond m j : Polynomial ℚ) *
        (∑ k ∈ range (j + 1), (signedStirling j k : Polynomial ℚ) * Polynomial.X ^ k)) =
      ∑ k ∈ range (m + 1),
        (∑ j ∈ Icc k m, (signedStirling j k : Polynomial ℚ) * (Nat.stirlingSecond m j : Polynomial ℚ)) *
          Polynomial.X ^ k := by
    simp_rw [mul_sum]
    have h1 : ∀ j ∈ range (m + 1),
        ∑ k ∈ range (j + 1), (Nat.stirlingSecond m j : Polynomial ℚ) *
          ((signedStirling j k : Polynomial ℚ) * Polynomial.X ^ k) =
        ∑ k ∈ range (m + 1), if k ≤ j then
          (signedStirling j k : Polynomial ℚ) * (Nat.stirlingSecond m j : Polynomial ℚ) * Polynomial.X ^ k
          else 0 := by
      intro j hj
      rw [← sum_filter]
      refine sum_congr ?_ fun k _ => by ring
      ext k; simp only [mem_range, mem_filter]; have := mem_range.mp hj; omega
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun k hk => ?_
    rw [sum_mul, ← sum_filter]
    refine sum_congr ?_ fun j _ => rfl
    ext j; simp only [mem_range, mem_filter, mem_Icc]; omega
  rw [hswap] at hpoly
  have hcoeff := congrArg (fun p => Polynomial.coeff p i) hpoly
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow] at hcoeff
  have hcast : ∀ k ∈ range (m + 1),
      Polynomial.coeff
        ((∑ j ∈ Icc k m, (signedStirling j k : Polynomial ℚ) * (Nat.stirlingSecond m j : Polynomial ℚ)) *
          Polynomial.X ^ k) i =
      if k = i then
        ((∑ j ∈ Icc k m, signedStirling j k * (Nat.stirlingSecond m j : ℤ) : ℤ) : ℚ)
      else 0 := by
    intro k _
    have hC : (∑ j ∈ Icc k m, (signedStirling j k : Polynomial ℚ) * (Nat.stirlingSecond m j : Polynomial ℚ)) =
        Polynomial.C ((∑ j ∈ Icc k m, signedStirling j k * (Nat.stirlingSecond m j : ℤ) : ℤ) : ℚ) := by
      simp [Int.cast_sum]
    rw [hC, Polynomial.coeff_C_mul_X_pow]
    by_cases hki : i = k
    · subst hki; simp
    · simp [hki, Ne.symm hki]
  rw [sum_congr rfl hcast] at hcoeff
  rw [sum_ite_eq' (range (m + 1)) i] at hcoeff
  rw [if_pos (mem_range.mpr (Nat.lt_succ_of_le hi))] at hcoeff
  exact_mod_cast hcoeff

/-! ### Part 2: Binary decomposition and existence/uniqueness of `b` -/

def v2 (x : ℕ) : ℕ :=
  if h : x = 0 then 0
  else if x % 2 = 0 then v2 (x / 2) + 1
  else 0
termination_by x

lemma v2_zero : v2 0 = 0 := by rw [v2]; simp

lemma v2_mul_two {x : ℕ} (hx : x ≠ 0) : v2 (2 * x) = v2 x + 1 := by
  rw [v2]
  have h1 : 2 * x ≠ 0 := by omega
  have h2 : (2 * x) % 2 = 0 := by omega
  simp [h1, h2]

lemma v2_odd {x : ℕ} (hx : x % 2 = 1) : v2 x = 0 := by
  rw [v2]
  have h1 : x ≠ 0 := by omega
  have h2 : x % 2 ≠ 0 := by omega
  simp [h1, h2]

lemma pow_two_v2_dvd (x : ℕ) : 2 ^ v2 x ∣ x := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases hx : x = 0
    · subst hx; simp
    · by_cases he : x % 2 = 0
      · have hpos : x / 2 < x := by omega
        have hne : x / 2 ≠ 0 := by omega
        have hv : v2 x = v2 (x / 2) + 1 := by
          conv_lhs => rw [v2]; simp [hx, he]
        rw [hv, pow_succ]
        obtain ⟨c, hc⟩ := ih (x / 2) hpos
        have hx2 : x = 2 * (x / 2) := by omega
        refine ⟨c, ?_⟩
        conv_lhs => rw [hx2, hc]
        ring
      · have hv : v2 x = 0 := v2_odd (by omega)
        rw [hv]; simp

lemma odd_div_pow_two_v2 {x : ℕ} (hx : x ≠ 0) : (x / 2 ^ v2 x) % 2 = 1 := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases he : x % 2 = 0
    · have hpos : x / 2 < x := by omega
      have hne : x / 2 ≠ 0 := by omega
      have hv : v2 x = v2 (x / 2) + 1 := by
        conv_lhs => rw [v2]; simp [hx, he]
      rw [hv, pow_succ', ← Nat.div_div_eq_div_mul]
      exact ih (x / 2) hpos hne
    · have hv : v2 x = 0 := v2_odd (by omega)
      rw [hv]; simp; omega

lemma v2_pow_two_mul_odd (m y : ℕ) (hy : y % 2 = 1) : v2 (2 ^ m * y) = m := by
  induction m with
  | zero => simpa using v2_odd hy
  | succ m ih =>
    rw [pow_succ', mul_assoc, v2_mul_two]
    · rw [ih]
    · have h1 : 0 < 2 ^ m := pow_pos (by norm_num) m
      exact Nat.mul_ne_zero (by omega) (by omega)

lemma v2_pos_of_even {x : ℕ} (hx : x ≠ 0) (he : x % 2 = 0) : 1 ≤ v2 x := by
  rw [v2]; simp [hx, he]

/-- Unique binary decomposition parameters `(m, n, k)` for `x ≥ 1` with `n ≥ 1`. -/
def binDecomp (x : ℕ) : ℕ × ℕ × ℕ :=
  let m := v2 x
  let y := x / 2 ^ m
  let n := v2 (y + 1)
  let k := ((y + 1) / 2 ^ n - 1) / 2
  (m, n, k)

lemma binDecomp_spec {x : ℕ} (hx : x ≠ 0) :
    let (m, n, k) := binDecomp x
    1 ≤ n ∧ 2 ^ m * (2 ^ n * (2 * k + 1) - 1) = x := by
  simp only [binDecomp]
  have hy_odd : (x / 2 ^ v2 x) % 2 = 1 := odd_div_pow_two_v2 hx
  have hy_eq : 2 ^ v2 x * (x / 2 ^ v2 x) = x := Nat.mul_div_cancel' (pow_two_v2_dvd x)
  have hy1_ne : x / 2 ^ v2 x + 1 ≠ 0 := Nat.succ_ne_zero _
  have hy1_even : (x / 2 ^ v2 x + 1) % 2 = 0 := by omega
  have hn : 1 ≤ v2 (x / 2 ^ v2 x + 1) := v2_pos_of_even hy1_ne hy1_even
  have hz_odd : ((x / 2 ^ v2 x + 1) / 2 ^ v2 (x / 2 ^ v2 x + 1)) % 2 = 1 :=
    odd_div_pow_two_v2 hy1_ne
  have hz_eq : 2 ^ v2 (x / 2 ^ v2 x + 1) * ((x / 2 ^ v2 x + 1) / 2 ^ v2 (x / 2 ^ v2 x + 1)) =
      x / 2 ^ v2 x + 1 :=
    Nat.mul_div_cancel' (pow_two_v2_dvd (x / 2 ^ v2 x + 1))
  have hk_eq : 2 * (((x / 2 ^ v2 x + 1) / 2 ^ v2 (x / 2 ^ v2 x + 1) - 1) / 2) + 1 =
      (x / 2 ^ v2 x + 1) / 2 ^ v2 (x / 2 ^ v2 x + 1) := by
    generalize (x / 2 ^ v2 x + 1) / 2 ^ v2 (x / 2 ^ v2 x + 1) = z at hz_odd ⊢
    omega
  refine ⟨hn, ?_⟩
  rw [hk_eq, hz_eq]
  simpa using hy_eq

lemma binDecomp_unique {m n k : ℕ} (hn : 1 ≤ n) :
    binDecomp (2 ^ m * (2 ^ n * (2 * k + 1) - 1)) = (m, n, k) := by
  set y := 2 ^ n * (2 * k + 1) - 1
  have h2n : 2 ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    simpa using this
  have hy_odd : y % 2 = 1 := by
    have h1 : 2 ∣ 2 ^ n * (2 * k + 1) := dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _
    obtain ⟨c, hc⟩ := h1
    have hpos : 1 ≤ 2 ^ n * (2 * k + 1) := by nlinarith
    omega
  have hm : v2 (2 ^ m * y) = m := v2_pow_two_mul_odd m y hy_odd
  have hdiv : 2 ^ m * y / 2 ^ m = y := Nat.mul_div_cancel_left y (pow_pos (by norm_num) m)
  have hy1 : y + 1 = 2 ^ n * (2 * k + 1) := by
    have : 1 ≤ 2 ^ n * (2 * k + 1) := by nlinarith
    omega
  have hn_eq : v2 (y + 1) = n := by
    rw [hy1]; exact v2_pow_two_mul_odd n (2 * k + 1) (by omega)
  have hdiv2 : (y + 1) / 2 ^ n = 2 * k + 1 := by
    rw [hy1]; exact Nat.mul_div_cancel_left (2 * k + 1) (pow_pos (by norm_num) n)
  simp only [binDecomp, hm, hdiv, hn_eq, hdiv2]
  congr 2; omega

lemma binDecomp_lt {x : ℕ} (hx : x ≠ 0) {i : ℕ} (hi : i ≤ (binDecomp x).1 + 1) :
    2 ^ i * (binDecomp x).2.2 < x := by
  have ⟨hn, heq⟩ := binDecomp_spec hx
  set m := (binDecomp x).1
  set n := (binDecomp x).2.1
  set k := (binDecomp x).2.2
  rw [← heq]
  have h2i : 2 ^ i ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) hi
  have h2n : 2 ≤ 2 ^ n := by
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    simpa using this
  have h1 : 2 ^ i * k ≤ 2 ^ (m + 1) * k := Nat.mul_le_mul_right k h2i
  have h2 : 2 ^ (m + 1) * k = 2 ^ m * (2 * k) := by rw [pow_succ]; ring
  have h3 : 2 * k < 2 ^ n * (2 * k + 1) - 1 := by
    have : 2 * (2 * k + 1) ≤ 2 ^ n * (2 * k + 1) := Nat.mul_le_mul_right _ h2n
    omega
  have h4 : 2 ^ m * (2 * k) < 2 ^ m * (2 ^ n * (2 * k + 1) - 1) :=
    Nat.mul_lt_mul_of_pos_left h3 (pow_pos (by norm_num) m)
  exact lt_of_le_of_lt (le_trans h1 (le_of_eq h2)) h4

/-- Canonical sequence `b` satisfying the recurrence for parameter `q`. -/
def bRec (q : ℕ) (x : ℕ) : ℤ :=
  if hx : x = 0 then 1
  else
    let m := (binDecomp x).1
    let n := (binDecomp x).2.1
    let k := (binDecomp x).2.2
    ∑ i ∈ Finset.Icc 1 (m + 1),
      (if hi : i ≤ m + 1 then bRec q (2 ^ i * k) else 0) *
        (-(q : ℤ)) ^ (m + 1 - i) *
        ∑ j ∈ Finset.Icc i (m + 1),
          (j : ℤ) ^ n * signedStirling j i * (Nat.stirlingSecond (m + 1) j : ℤ)
termination_by x
decreasing_by
  exact binDecomp_lt hx hi

lemma bRec_zero (q : ℕ) : bRec q 0 = 1 := by
  rw [bRec]; simp

lemma bRec_satisfies (q : ℕ) : satisfiesRecurrence q (bRec q) := by
  refine ⟨bRec_zero q, fun m n k => ?_⟩
  by_cases hn : n = 0
  · subst hn
    simp only [pow_zero, one_mul]
    have hidx : 2 ^ m * (2 * k + 1 - 1) = 2 ^ (m + 1) * k := by
      have : 2 * k + 1 - 1 = 2 * k := by omega
      rw [this, pow_succ]; ring
    rw [hidx]
    rw [Finset.sum_congr rfl fun i hi => by
      rw [stirling_inv (m + 1) i (Finset.mem_Icc.mp hi).2]]
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' (Finset.Icc 1 (m + 1)) (m + 1)]
    simp [Finset.mem_Icc]
  · have hn1 : 1 ≤ n := by omega
    set x := 2 ^ m * (2 ^ n * (2 * k + 1) - 1)
    have hx : x ≠ 0 := by
      have h2m : 0 < 2 ^ m := pow_pos (by norm_num) m
      have h2n : 2 ≤ 2 ^ n := by
        have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn1
        simpa using this
      have hprod : 2 ≤ 2 ^ n * (2 * k + 1) := by nlinarith
      exact Nat.mul_ne_zero (by omega) (by omega)
    conv_lhs => rw [bRec]
    rw [dif_neg hx]
    have hbd : binDecomp x = (m, n, k) := binDecomp_unique hn1
    simp only [hbd]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [dif_pos (Finset.mem_Icc.mp hi).2]

lemma satisfiesRecurrence_unique {q : ℕ} {b : ℕ → ℤ} (hb : satisfiesRecurrence q b) :
    b = bRec q := by
  funext x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    by_cases hx : x = 0
    · subst hx; rw [hb.1, bRec_zero]
    · have ⟨hn, heq⟩ := binDecomp_spec hx
      set m := (binDecomp x).1
      set n := (binDecomp x).2.1
      set k := (binDecomp x).2.2
      have heq' : 2 ^ m * (2 ^ n * (2 * k + 1) - 1) = x := heq
      rw [← heq', hb.2 m n k, (bRec_satisfies q).2 m n k]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hlt : 2 ^ i * k < x := binDecomp_lt hx (Finset.mem_Icc.mp hi).2
      rw [ih (2 ^ i * k) hlt]

/-! ### Part 3: Difference operator `Lq` and adjoint telescoping for `C` -/

def Lq (q : ℚ) (h : ℕ → ℚ) (k : ℕ) : ℚ :=
  (((k : ℚ) * q + 1) / q) * (h (k + 1) - h k)

lemma descFact_sub_shift {R : Type*} [CommRing R] (x : R) (j : ℕ) :
    descFact x (j + 1) - descFact (x - 1) (j + 1) = (j + 1 : R) * descFact (x - 1) j := by
  induction j with
  | zero => simp [descFact]
  | succ j ih =>
    change descFact x (j + 1) * (x - ((j + 1 : ℕ) : R)) -
      descFact (x - 1) (j + 1) * (x - 1 - ((j + 1 : ℕ) : R)) = _
    have h2 : descFact x (j + 1) * (x - ((j + 1 : ℕ) : R)) -
        descFact (x - 1) (j + 1) * (x - 1 - ((j + 1 : ℕ) : R)) =
        (descFact x (j + 1) - descFact (x - 1) (j + 1)) * (x - ((j + 1 : ℕ) : R)) +
        descFact (x - 1) (j + 1) := by ring
    rw [h2, ih]
    change ((j : R) + 1) * descFact (x - 1) j * (x - ((j + 1 : ℕ) : R)) +
      descFact (x - 1) j * (x - 1 - (j : R)) =
      (((j + 1 : ℕ) : R) + 1) * (descFact (x - 1) j * (x - 1 - (j : R)))
    push_cast
    ring

lemma mul_descFact_shift {R : Type*} [CommRing R] (x : R) (j : ℕ) :
    x * descFact (x - 1) j = descFact x (j + 1) := by
  induction j with
  | zero => simp [descFact]
  | succ j ih =>
    change x * (descFact (x - 1) j * (x - 1 - (j : R))) =
      descFact x (j + 1) * (x - ((j + 1 : ℕ) : R))
    rw [← mul_assoc, ih]
    push_cast; ring

lemma Lq_eigen (q : ℚ) (hq : q ≠ 0) (j k : ℕ) :
    Lq q (fun t => (-q) ^ j * descFact (-(t : ℚ) - 1 / q) j) k =
      (j : ℚ) * ((-q) ^ j * descFact (-(k : ℚ) - 1 / q) j) := by
  cases j with
  | zero => simp [Lq, descFact]
  | succ j =>
    simp only [Lq]
    have harg : -((k + 1 : ℕ) : ℚ) - 1 / q = (-(k : ℚ) - 1 / q) - 1 := by push_cast; ring
    rw [harg, ← mul_sub]
    have hneg : descFact (-(k : ℚ) - 1 / q - 1) (j + 1) - descFact (-(k : ℚ) - 1 / q) (j + 1) =
        -((j + 1 : ℚ) * descFact (-(k : ℚ) - 1 / q - 1) j) := by
      have := descFact_sub_shift (-(k : ℚ) - 1 / q) j
      linarith
    rw [hneg]
    have hcoeff : ((k : ℚ) * q + 1) / q = -(-(k : ℚ) - 1 / q) := by field_simp; ring
    rw [hcoeff]
    have hm := mul_descFact_shift (-(k : ℚ) - 1 / q) j
    push_cast
    calc -(-(k : ℚ) - 1 / q) * ((-q) ^ (j + 1) * -(((j : ℚ) + 1) * descFact (-(k : ℚ) - 1 / q - 1) j))
        = ((j : ℚ) + 1) * ((-q) ^ (j + 1) * ((-(k : ℚ) - 1 / q) * descFact (-(k : ℚ) - 1 / q - 1) j)) := by ring
      _ = ((j : ℚ) + 1) * ((-q) ^ (j + 1) * descFact (-(k : ℚ) - 1 / q) (j + 1)) := by rw [hm]

lemma Lq_add (q : ℚ) (f g : ℕ → ℚ) : Lq q (fun k => f k + g k) = fun k => Lq q f k + Lq q g k := by
  funext k; simp [Lq]; ring

lemma Lq_smul (q : ℚ) (c : ℚ) (f : ℕ → ℚ) : Lq q (fun k => c * f k) = fun k => c * Lq q f k := by
  funext k; simp [Lq]; ring

lemma Lq_sum {ι : Type*} (q : ℚ) (s : Finset ι) (f : ι → ℕ → ℚ) :
    Lq q (fun k => ∑ i ∈ s, f i k) = fun k => ∑ i ∈ s, Lq q (f i) k := by
  classical
  induction s using Finset.induction with
  | empty => funext k; simp [Lq]
  | insert a s ha ih =>
    funext k
    simp only [Finset.sum_insert ha]
    have h := congrFun (Lq_add q (f a) (fun k => ∑ i ∈ s, f i k)) k
    rw [h, congrFun ih k]

lemma Lq_iter_sum {ι : Type*} (q : ℚ) (n : ℕ) (s : Finset ι) (f : ι → ℕ → ℚ) :
    (Lq q)^[n] (fun k => ∑ i ∈ s, f i k) = fun k => ∑ i ∈ s, (Lq q)^[n] (f i) k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Lq_sum]
    funext k
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Function.iterate_succ_apply']

lemma Lq_iter_smul (q : ℚ) (n : ℕ) (c : ℚ) (f : ℕ → ℚ) :
    (Lq q)^[n] (fun k => c * f k) = fun k => c * (Lq q)^[n] f k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Lq_smul]
    funext k; rw [Function.iterate_succ_apply']

lemma Lq_iter_eigen (q : ℚ) (hq : q ≠ 0) (n j : ℕ) :
    (Lq q)^[n] (fun (t : ℕ) => (-q) ^ j * descFact (-(t : ℚ) - 1 / q) j) =
      fun (t : ℕ) => (j : ℚ) ^ n * ((-q) ^ j * descFact (-(t : ℚ) - 1 / q) j) := by
  induction n with
  | zero => funext t; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Lq_smul]
    funext t
    rw [Lq_eigen q hq j t, pow_succ']
    ring

/-- Key Lemma 2A: the double Stirling sum applied to `(k*q + 1)^s` equals `Lq^n (t ↦ (t*q+1)^m) k`. -/
lemma double_stirling_eq_Lq_iter (q : ℚ) (hq : q ≠ 0) (m n k : ℕ) (hm : 1 ≤ m) :
    (∑ s ∈ Finset.Icc 1 m,
      ((k : ℚ) * q + 1) ^ s * (-q) ^ (m - s) *
        ∑ j ∈ Finset.Icc s m,
          (j : ℚ) ^ n * (signedStirling j s : ℚ) * (Nat.stirlingSecond m j : ℚ)) =
      (Lq q)^[n] (fun (t : ℕ) => ((t : ℚ) * q + 1) ^ m) k := by
  have hpow : (fun (t : ℕ) => ((t : ℚ) * q + 1) ^ m) =
      fun (t : ℕ) => ∑ j ∈ Finset.Icc 1 m,
        ((-q) ^ (m - j) * (Nat.stirlingSecond m j : ℚ)) *
          ((-q) ^ j * descFact (-(t : ℚ) - 1 / q) j) := by
    funext t
    have h1 := sum_stirlingSecond_mul_descFact m (-(t : ℚ) - 1 / q)
    have h2 : ((t : ℚ) * q + 1) ^ m = (-q) ^ m * (-(t : ℚ) - 1 / q) ^ m := by
      rw [← mul_pow]; congr 1; field_simp; ring
    rw [h2, ← h1, mul_sum]
    have hzero : Nat.stirlingSecond m 0 = 0 := by
      cases m with
      | zero => omega
      | succ m' => exact Nat.stirlingSecond_succ_zero m'
    rw [Finset.sum_range_succ', hzero, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    have hIcc : Finset.Icc 1 m = (Finset.range m).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [hIcc, Finset.sum_map]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
    have hjm : j + 1 ≤ m := by have := Finset.mem_range.mp hj; omega
    have hsplit : (-q) ^ m = (-q) ^ (m - (j + 1)) * (-q) ^ (j + 1) := by
      rw [← pow_add, Nat.sub_add_cancel hjm]
    rw [hsplit]; ring
  rw [hpow, Lq_iter_sum]
  dsimp only
  have hrhs : ∀ j ∈ Finset.Icc 1 m,
      (Lq q)^[n] (fun t => ((-q) ^ (m - j) * (Nat.stirlingSecond m j : ℚ)) *
        ((-q) ^ j * descFact (-(t : ℚ) - 1 / q) j)) k =
      ((-q) ^ (m - j) * (Nat.stirlingSecond m j : ℚ)) *
        ((j : ℚ) ^ n * ((-q) ^ j * descFact (-(k : ℚ) - 1 / q) j)) := by
    intro j _
    rw [Lq_iter_smul, Lq_iter_eigen q hq n j]
  rw [Finset.sum_congr rfl hrhs]
  -- Now expand descFact via sum_signedStirling_mul_pow and swap sums!
  have hexp : ∀ j ∈ Finset.Icc 1 m,
      ((-q) ^ (m - j) * (Nat.stirlingSecond m j : ℚ)) *
        ((j : ℚ) ^ n * ((-q) ^ j * descFact (-(k : ℚ) - 1 / q) j)) =
      ∑ s ∈ Finset.Icc 1 m, if s ≤ j then
        ((k : ℚ) * q + 1) ^ s * (-q) ^ (m - s) *
          ((j : ℚ) ^ n * (signedStirling j s : ℚ) * (Nat.stirlingSecond m j : ℚ))
      else 0 := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hjm : j ≤ m := (Finset.mem_Icc.mp hj).2
    rw [← sum_signedStirling_mul_pow j (-(k : ℚ) - 1 / q)]
    have hzero : signedStirling j 0 = 0 := by
      cases j with
      | zero => omega
      | succ j' => exact signedStirling_succ_zero j'
    rw [Finset.sum_range_succ', hzero, Int.cast_zero, zero_mul, add_zero]
    simp_rw [mul_sum]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 m).filter (fun s => s ≤ j) =
        (Finset.range j).map ⟨Nat.succ, Nat.succ_injective⟩ := by
      ext s; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
        Function.Embedding.coeFn_mk]
      constructor
      · intro ⟨⟨hs1, _⟩, hsj⟩; exact ⟨s - 1, by omega, by omega⟩
      · rintro ⟨a, ha, rfl⟩; omega
    rw [hfilt, Finset.sum_map]
    refine Finset.sum_congr rfl fun s hs => ?_
    simp only [Function.Embedding.coeFn_mk]
    have hsj : s + 1 ≤ j := by have := Finset.mem_range.mp hs; omega
    have hsm : s + 1 ≤ m := le_trans hsj hjm
    have h1 : ((k : ℚ) * q + 1) ^ (s + 1) = (-q) ^ (s + 1) * (-(k : ℚ) - 1 / q) ^ (s + 1) := by
      rw [← mul_pow]; congr 1; field_simp; ring
    have h2 : (-q) ^ (m - j) * (-q) ^ j = (-q) ^ (s + 1) * (-q) ^ (m - (s + 1)) := by
      rw [← pow_add, ← pow_add, Nat.sub_add_cancel hjm, add_comm, Nat.sub_add_cancel hsm]
    rw [h1]
    calc (-q) ^ (m - j) * (Nat.stirlingSecond m j : ℚ) *
          ((j : ℚ) ^ n * ((-q) ^ j * ((signedStirling j (s + 1) : ℚ) * (-(k : ℚ) - 1 / q) ^ (s + 1))))
        = ((-q) ^ (m - j) * (-q) ^ j) * (-(k : ℚ) - 1 / q) ^ (s + 1) *
          ((j : ℚ) ^ n * (signedStirling j (s + 1) : ℚ) * (Nat.stirlingSecond m j : ℚ)) := by ring
      _ = ((-q) ^ (s + 1) * (-q) ^ (m - (s + 1))) * (-(k : ℚ) - 1 / q) ^ (s + 1) *
          ((j : ℚ) ^ n * (signedStirling j (s + 1) : ℚ) * (Nat.stirlingSecond m j : ℚ)) := by rw [h2]
      _ = (-q) ^ (s + 1) * (-(k : ℚ) - 1 / q) ^ (s + 1) * (-q) ^ (m - (s + 1)) *
          ((j : ℚ) ^ n * (signedStirling j (s + 1) : ℚ) * (Nat.stirlingSecond m j : ℚ)) := by ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [mul_sum, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun j _ => rfl
  ext j; simp only [Finset.mem_filter, Finset.mem_Icc]
  have := Finset.mem_Icc.mp hs; omega

/-- Adjoint of `Lq` on finitely-supported sequences `c : ℕ → ℚ`. -/
def LqAdj (q : ℚ) (c : ℕ → ℚ) : ℕ → ℚ
  | 0 => -(1 / q) * c 0
  | k + 1 => (((k : ℚ) * q + 1) / q) * c k - ((((k + 1 : ℕ) : ℚ) * q + 1) / q) * c (k + 1)

lemma LqAdj_zero_of_gt (q : ℚ) {c : ℕ → ℚ} {N : ℕ} (hc : ∀ k, N < k → c k = 0)
    {k : ℕ} (hk : N + 1 < k) : LqAdj q c k = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    simp only [LqAdj, hc k (by omega), hc (k + 1) (by omega), mul_zero, sub_self]

lemma LqAdj_pairing (q : ℚ) (c h : ℕ → ℚ) (N : ℕ) (hc : ∀ k, N < k → c k = 0) :
    ∑ k ∈ Finset.range (N + 1), c k * Lq q h k =
      ∑ k ∈ Finset.range (N + 2), LqAdj q c k * h k := by
  simp only [Lq, mul_sub]
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ k ∈ Finset.range (N + 1), c k * ((((k : ℚ) * q + 1) / q) * h (k + 1)) =
      ∑ k ∈ Finset.range (N + 2),
        (match k with | 0 => 0 | k' + 1 => (((k' : ℚ) * q + 1) / q) * c k') * h k := by
    symm
    rw [Finset.sum_range_succ']
    simp only [zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => by ring
  have h2 : ∑ k ∈ Finset.range (N + 1), c k * ((((k : ℚ) * q + 1) / q) * h k) =
      ∑ k ∈ Finset.range (N + 2), ((((k : ℚ) * q + 1) / q) * c k) * h k := by
    symm
    rw [Finset.sum_range_succ, hc (N + 1) (by omega), mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  cases k with
  | zero => simp [LqAdj]
  | succ k => simp [LqAdj]; ring

/-- The triangular array `C q r k` of coefficients in `U(r, i) = ∑_k C(r, k) (k*q + 1)^i`. -/
def C (q : ℚ) : ℕ → ℕ → ℚ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | r + 1, 0 => ((q - 1) / q) * C q r 0
  | r + 1, k + 1 => ((((k + 1 : ℕ) : ℚ) * q + 1) / q) * ((q - 1) * C q r (k + 1) + C q r k)

lemma C_eq_zero_of_gt (q : ℚ) : ∀ r k, r < k → C q r k = 0 := by
  intro r
  induction r with
  | zero => intro k hk; cases k with | zero => omega | succ k => rfl
  | succ r ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      simp only [C, ih (k + 1) (by omega), ih k (by omega), mul_zero, add_zero]

/-- Normalized coefficients `R q r k = C q r k / (k * q + 1)`. -/
def R (q : ℚ) (r k : ℕ) : ℚ := C q r k / ((k : ℚ) * q + 1)

lemma R_eq_zero_of_gt (q : ℚ) {r k : ℕ} (hk : r < k) : R q r k = 0 := by
  simp [R, C_eq_zero_of_gt q r k hk]

lemma R_zero (q : ℚ) (k : ℕ) : R q 0 k = C q 0 k := by
  cases k with
  | zero => simp [R, C]
  | succ k => simp [R, C]

lemma R_step (q : ℚ) (hq : 0 < q) (r k : ℕ) :
    R q (r + 1) k = C q r k + LqAdj q (R q r) k := by
  have hq0 : q ≠ 0 := ne_of_gt hq
  have hpos : ∀ t : ℕ, (t : ℚ) * q + 1 ≠ 0 := fun t => by positivity
  cases k with
  | zero =>
    simp only [R, C, LqAdj, Nat.cast_zero, zero_mul, zero_add, div_one]
    field_simp [hq0]; ring
  | succ k =>
    simp only [R, C, LqAdj]
    have h1 := hpos (k + 1)
    have h2 := hpos k
    field_simp [hq0, h1, h2]
    ring

lemma R_pairing (q : ℚ) (hq : 0 < q) (r : ℕ) (h : ℕ → ℚ) :
    ∑ k ∈ Finset.range (r + 1), R q r k * h k =
      if r = 0 then h 0
      else
        ∑ k ∈ Finset.range r, C q (r - 1) k * h k +
        (Lq q)^[r] h 0 +
        ∑ n ∈ Finset.Icc 1 (r - 1),
          ∑ k ∈ Finset.range (r - n), C q (r - 1 - n) k * (Lq q)^[n] h k := by
  induction r generalizing h with
  | zero => simp [R, C]
  | succ r ih =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    -- Use R_step: ∑_{k=0}^{r+1} R(r+1, k) h(k) = ∑_{k=0}^r C(r, k) h(k) + ∑_{k=0}^{r+1} LqAdj(R(r))(k) h(k)
    have hstep : ∑ k ∈ Finset.range (r + 2), R q (r + 1) k * h k =
        ∑ k ∈ Finset.range (r + 1), C q r k * h k +
        ∑ k ∈ Finset.range (r + 2), LqAdj q (R q r) k * h k := by
      simp_rw [R_step q hq r, add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_range_succ, C_eq_zero_of_gt q r (r + 1) (by omega), zero_mul, add_zero]
    rw [hstep, ← LqAdj_pairing q (R q r) h r (fun k hk => R_eq_zero_of_gt q hk)]
    rw [ih (Lq q h)]
    cases r with
    | zero =>
      simp only [↓reduceIte, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty, add_zero]
      simp
    | succ r' =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hiter : (Lq q)^[r' + 1] (Lq q h) 0 = (Lq q)^[r' + 2] h 0 := by
        rw [← Function.iterate_succ_apply]
      rw [hiter]
      -- Reindex the sum over n ∈ Icc 1 (r' + 1)
      have hIcc : Finset.Icc 1 (r' + 1) = insert 1 ((Finset.Icc 1 r').map ⟨Nat.succ, Nat.succ_injective⟩) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro ⟨h1, h2⟩
          by_cases hn : n = 1
          · exact Or.inl hn
          · exact Or.inr ⟨n - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨a, ⟨ha1, ha2⟩, rfl⟩) <;> omega
      have h1not : (1 : ℕ) ∉ (Finset.Icc 1 r').map ⟨Nat.succ, Nat.succ_injective⟩ := by
        simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro a ⟨ha1, _⟩; omega
      rw [hIcc, Finset.sum_insert h1not, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, Nat.add_sub_cancel, Function.iterate_one]
      have hcongr : ∀ n ∈ Finset.Icc 1 r',
          ∑ k ∈ Finset.range (r' + 1 - n), C q (r' - n) k * (Lq q)^[n] (Lq q h) k =
          ∑ k ∈ Finset.range (r' + 2 - (n + 1)), C q (r' + 1 - (n + 1)) k * (Lq q)^[n + 1] h k := by
        intro n _
        have h1 : r' + 2 - (n + 1) = r' + 1 - n := by omega
        have h2 : r' + 1 - (n + 1) = r' - n := by omega
        rw [h1, h2]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Function.iterate_succ_apply]
      rw [Finset.sum_congr rfl hcongr]
      ring

/-! ### Part 4: Partial sums `U(r, i) = ∑_{k < 2^r} b(2^i * k)` -/

def U (b : ℕ → ℤ) (r i : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (2 ^ r), b (2 ^ i * k)

/-- Partition of `Finset.range (2 ^ (r + 1))` into evens and odds grouped by `v2 (x + 1)`. -/
lemma sum_range_pow_two_split {M : Type*} [AddCommMonoid M] (f : ℕ → M) (r : ℕ) :
    ∑ x ∈ Finset.range (2 ^ (r + 1)), f x =
      (∑ k ∈ Finset.range (2 ^ r), f (2 * k)) +
      f (2 ^ (r + 1) - 1) +
      ∑ n ∈ Finset.Icc 1 r, ∑ u ∈ Finset.range (2 ^ (r - n)), f (2 ^ n * (2 * u + 1) - 1) := by
  -- First split range (2^(r+1)) into evens 2k and odds 2k+1
  have heven_odd : ∑ x ∈ Finset.range (2 ^ (r + 1)), f x =
      (∑ k ∈ Finset.range (2 ^ r), f (2 * k)) +
      (∑ k ∈ Finset.range (2 ^ r), f (2 * k + 1)) := by
    rw [pow_succ']
    induction (2 ^ r) with
    | zero => simp
    | succ m ih =>
      have : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [this, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, Finset.sum_range_succ]
      abel
  rw [heven_odd, add_assoc]
  congr 1
  -- Now partition odds {2k+1 : k < 2^r} by n = v2(2k+2) ∈ {1, ..., r+1}
  -- Equivalently, shift by +1: {2k+2 : k < 2^r} = {2m : 1 ≤ m ≤ 2^r}
  have hpart : ∀ (r : ℕ) (g : ℕ → M),
      ∑ k ∈ Finset.range (2 ^ r), g (2 * k + 1) =
        g (2 ^ (r + 1) - 1) +
        ∑ n ∈ Finset.Icc 1 r, ∑ u ∈ Finset.range (2 ^ (r - n)), g (2 ^ n * (2 * u + 1) - 1) := by
    intro r
    induction r with
    | zero => intro g; simp
    | succ r ih =>
      intro g
      -- Split k < 2^(r+1) into even k = 2u (giving 4u+1 = 2^1*(2u+1)-1) and odd k = 2j+1 (giving 4j+3)
      have h1 : ∑ k ∈ Finset.range (2 ^ (r + 1)), g (2 * k + 1) =
          (∑ u ∈ Finset.range (2 ^ r), g (2 * (2 * u) + 1)) +
          (∑ j ∈ Finset.range (2 ^ r), g (2 * (2 * j + 1) + 1)) := by
        rw [pow_succ']
        induction (2 ^ r) with
        | zero => simp
        | succ m ihm =>
          have : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
          rw [this, Finset.sum_range_succ, Finset.sum_range_succ, ihm,
            Finset.sum_range_succ, Finset.sum_range_succ]
          abel
      rw [h1]
      -- The second sum is ih applied to g'(x) = g(2*x + 1)
      have h2 : ∑ j ∈ Finset.range (2 ^ r), g (2 * (2 * j + 1) + 1) =
          g (2 ^ (r + 2) - 1) +
          ∑ n ∈ Finset.Icc 1 r, ∑ u ∈ Finset.range (2 ^ (r - n)),
            g (2 ^ (n + 1) * (2 * u + 1) - 1) := by
        have := ih (fun x => g (2 * x + 1))
        refine this.trans ?_
        congr 1
        · congr 1
          have hpow : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by norm_num)
          rw [pow_succ', pow_succ']; omega
        · refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun u _ => ?_
          congr 1
          have hpow : 1 ≤ 2 ^ n * (2 * u + 1) := by
            have := Nat.one_le_pow n 2 (by norm_num); nlinarith
          rw [pow_succ', mul_assoc]; omega
      rw [h2]
      -- Combine the first sum (n = 1) with the Icc 1 r sum (n' = n + 1 ∈ Icc 2 (r+1))
      have hIcc : Finset.Icc 1 (r + 1) = insert 1 ((Finset.Icc 1 r).map ⟨Nat.succ, Nat.succ_injective⟩) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk]
        constructor
        · intro ⟨ha, hb⟩
          by_cases hn : n = 1
          · exact Or.inl hn
          · exact Or.inr ⟨n - 1, ⟨by omega, by omega⟩, by omega⟩
        · rintro (rfl | ⟨a, ⟨ha1, ha2⟩, rfl⟩) <;> omega
      have h1not : (1 : ℕ) ∉ (Finset.Icc 1 r).map ⟨Nat.succ, Nat.succ_injective⟩ := by
        simp only [Finset.mem_map, Finset.mem_Icc, Function.Embedding.coeFn_mk, not_exists, not_and]
        intro a ⟨ha1, _⟩; omega
      rw [hIcc, Finset.sum_insert h1not, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, Nat.add_sub_cancel]
      have hfirst : ∑ u ∈ Finset.range (2 ^ r), g (2 * (2 * u) + 1) =
          ∑ u ∈ Finset.range (2 ^ r), g (2 ^ 1 * (2 * u + 1) - 1) := by
        refine Finset.sum_congr rfl fun u _ => by congr 1
      have hrest : ∑ x ∈ Finset.Icc 1 r, ∑ u ∈ Finset.range (2 ^ (r + 1 - (x + 1))),
            g (2 ^ (x + 1) * (2 * u + 1) - 1) =
          ∑ x ∈ Finset.Icc 1 r, ∑ u ∈ Finset.range (2 ^ (r - x)),
            g (2 ^ (x + 1) * (2 * u + 1) - 1) := by
        refine Finset.sum_congr rfl fun x _ => by
          have : r + 1 - (x + 1) = r - x := by omega
          rw [this]
      rw [hfirst, hrest]
      abel
  exact hpart r f

/-- Key Lemma 2C: `U b r i = ∑_{k=0}^r C(q, r, k) * (k * q + 1)^i`. -/
lemma U_eq_sum_C {q : ℕ} (hq : 0 < q) {b : ℕ → ℤ} (hb : satisfiesRecurrence q b) :
    ∀ r i : ℕ, (U b r i : ℚ) = ∑ k ∈ Finset.range (r + 1), C (q : ℚ) r k * ((k : ℚ) * q + 1) ^ i := by
  have hqpos : (0 : ℚ) < (q : ℚ) := Nat.cast_pos.mpr hq
  have hq0 : (q : ℚ) ≠ 0 := ne_of_gt hqpos
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro i
    cases r with
    | zero =>
      simp [U, C, hb.1]
    | succ r =>
      -- Split U b (r+1) i via sum_range_pow_two_split
      have hsplit := sum_range_pow_two_split (fun x => b (2 ^ i * x)) r
      simp only [U] at hsplit ⊢
      rw [hsplit]
      push_cast
      -- Term 1: even part = U b r (i + 1)
      have h1 : (∑ k ∈ Finset.range (2 ^ r), (b (2 ^ i * (2 * k)) : ℚ)) =
          ∑ k ∈ Finset.range (r + 1), C (q : ℚ) r k * ((k : ℚ) * q + 1) ^ (i + 1) := by
        have heq : (∑ k ∈ Finset.range (2 ^ r), (b (2 ^ i * (2 * k)) : ℚ)) = (U b r (i + 1) : ℚ) := by
          simp only [U, Int.cast_sum]
          refine Finset.sum_congr rfl fun k _ => by
            congr 2; rw [pow_succ]; ring
        rw [heq, ih r (by omega) (i + 1)]
      -- Term 2: x = 2^(r+1) - 1 = 2^(r+1)*(2*0 + 1) - 1
      have h2 : (b (2 ^ i * (2 ^ (r + 1) - 1)) : ℚ) =
          (Lq (q : ℚ))^[r + 1] (fun t => ((t : ℚ) * q + 1) ^ (i + 1)) 0 := by
        have hrec := hb.2 i (r + 1) 0
        simp only [mul_zero, zero_add, mul_one] at hrec
        rw [hrec]
        push_cast
        have h0 : ∀ s ∈ Finset.Icc 1 (i + 1), (b 0 : ℚ) = ((0 : ℚ) * q + 1) ^ s := by
          intro s _; simp [hb.1]
        simp_rw [hb.1, Int.cast_one, one_mul]
        have := double_stirling_eq_Lq_iter (q : ℚ) hq0 (i + 1) (r + 1) 0 (by omega)
        simp only [Nat.cast_zero, zero_mul, zero_add, one_pow, one_mul] at this
        exact this
      -- Term 3: sum over n ∈ Icc 1 r, u < 2^(r - n)
      have h3 : (∑ n ∈ Finset.Icc 1 r, ∑ u ∈ Finset.range (2 ^ (r - n)),
            (b (2 ^ i * (2 ^ n * (2 * u + 1) - 1)) : ℚ)) =
          ∑ n ∈ Finset.Icc 1 r, ∑ k ∈ Finset.range (r + 1 - n),
            C (q : ℚ) (r - n) k * (Lq (q : ℚ))^[n] (fun t => ((t : ℚ) * q + 1) ^ (i + 1)) k := by
        refine Finset.sum_congr rfl fun n hn => ?_
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hnr : n ≤ r := (Finset.mem_Icc.mp hn).2
        simp_rw [hb.2 i n]
        push_cast
        rw [Finset.sum_comm]
        have hU : ∀ s ∈ Finset.Icc 1 (i + 1),
            ∑ u ∈ Finset.range (2 ^ (r - n)),
              (b (2 ^ s * u) : ℚ) * (-(q : ℚ)) ^ (i + 1 - s) *
                ∑ j ∈ Finset.Icc s (i + 1),
                  (j : ℚ) ^ n * (signedStirling j s : ℚ) * (Nat.stirlingSecond (i + 1) j : ℚ) =
            (∑ k ∈ Finset.range (r - n + 1), C (q : ℚ) (r - n) k * ((k : ℚ) * q + 1) ^ s) *
              (-(q : ℚ)) ^ (i + 1 - s) *
                ∑ j ∈ Finset.Icc s (i + 1),
                  (j : ℚ) ^ n * (signedStirling j s : ℚ) * (Nat.stirlingSecond (i + 1) j : ℚ) := by
          intro s _
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          congr 2
          have : (∑ u ∈ Finset.range (2 ^ (r - n)), (b (2 ^ s * u) : ℚ)) = (U b (r - n) s : ℚ) := by
            simp [U]
          rw [this, ih (r - n) (by omega) s]
        rw [Finset.sum_congr rfl hU]
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        have hrange : r + 1 - n = r - n + 1 := by omega
        rw [hrange]
        refine Finset.sum_congr rfl fun k _ => ?_
        have := double_stirling_eq_Lq_iter (q : ℚ) hq0 (i + 1) n k (by omega)
        rw [← this, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [h1, h2, h3]
      have hpair := R_pairing (q : ℚ) hqpos (r + 1) (fun t => ((t : ℚ) * q + 1) ^ (i + 1))
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hpair
      rw [← hpair]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hpos : (k : ℚ) * q + 1 ≠ 0 := by positivity
      simp only [R, pow_succ]
      field_simp [hpos]

/-! ### Part 5: Closed form for `C` and formal power series proof -/

def riseProd (q : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => riseProd q k * (((k + 1 : ℕ) : ℚ) * q + 1) / q

lemma C_closed_form (q : ℚ) (hq : q ≠ 0) : ∀ r k : ℕ,
    C q r k = riseProd q k *
      ∑ n ∈ Finset.range (r + 1),
        (Nat.choose r n : ℚ) * ((q - 1) / q) ^ (r - n) * (q - 1) ^ (n - k) * (Nat.stirlingSecond n k : ℚ) := by
  intro r
  induction r with
  | zero =>
    intro k
    cases k with
    | zero => simp [C, riseProd]
    | succ k => simp [C]
  | succ r ih =>
    intro k
    cases k with
    | zero =>
      simp only [C, riseProd, one_mul, ih 0]
      simp only [Finset.sum_range_succ']
      -- Only n = 0 contributes since stirlingSecond (n + 1) 0 = 0
      have hzero : ∀ n : ℕ, (Nat.stirlingSecond (n + 1) 0 : ℚ) = 0 := fun n => by
        simp [Nat.stirlingSecond_succ_zero]
      have h00 : Nat.stirlingSecond 0 0 = 1 := rfl
      simp only [hzero, mul_zero, Finset.sum_const_zero, zero_add, Nat.choose_zero_right,
        Nat.cast_one, one_mul, Nat.sub_zero, h00, mul_one, pow_zero]
      rw [pow_succ']
    | succ k =>
      simp only [C, ih (k + 1), ih k]
      -- Use riseProd q (k + 1) = riseProd q k * (((k+1)*q + 1)/q)
      have hrise : riseProd q (k + 1) = ((((k + 1 : ℕ) : ℚ) * q + 1) / q) * riseProd q k := by
        simp only [riseProd]; ring
      -- Split LHS sum using Pascal's identity choose (r+1) n = choose r n + choose r (n-1)
      have hRHS :
          ∑ n ∈ Finset.range (r + 2),
            (Nat.choose (r + 1) n : ℚ) * ((q - 1) / q) ^ (r + 1 - n) *
              (q - 1) ^ (n - (k + 1)) * (Nat.stirlingSecond n (k + 1) : ℚ) =
          (q - 1) * (∑ n ∈ Finset.range (r + 1),
            (Nat.choose r n : ℚ) * ((q - 1) / q) ^ (r - n) *
              (q - 1) ^ (n - (k + 1)) * (Nat.stirlingSecond n (k + 1) : ℚ)) * (1 / q) +
          (∑ n ∈ Finset.range (r + 1),
            (Nat.choose r n : ℚ) * ((q - 1) / q) ^ (r - n) *
              (q - 1) ^ (n - k) * (Nat.stirlingSecond n k : ℚ)) +
          ((k + 1 : ℚ) * (q - 1)) * (∑ n ∈ Finset.range (r + 1),
            (Nat.choose r n : ℚ) * ((q - 1) / q) ^ (r - n) *
              (q - 1) ^ (n - (k + 1)) * (Nat.stirlingSecond n (k + 1) : ℚ)) := by
        -- Rewrite LHS by splitting n = 0 (gives 0 since stirlingSecond 0 (k+1) = 0) and n = m + 1
        rw [Finset.sum_range_succ']
        simp only [Nat.stirlingSecond_zero_succ, Nat.cast_zero, mul_zero, add_zero]
        -- For n = m + 1, choose (r+1) (m+1) = choose r m + choose r (m+1)
        have hterm : ∀ m ∈ Finset.range (r + 1),
            (Nat.choose (r + 1) (m + 1) : ℚ) * ((q - 1) / q) ^ (r + 1 - (m + 1)) *
              (q - 1) ^ (m + 1 - (k + 1)) * (Nat.stirlingSecond (m + 1) (k + 1) : ℚ) =
            (Nat.choose r m : ℚ) * ((q - 1) / q) ^ (r - m) *
              (q - 1) ^ (m - k) * (Nat.stirlingSecond m k : ℚ) +
            ((k + 1 : ℚ) * (q - 1)) * ((Nat.choose r m : ℚ) * ((q - 1) / q) ^ (r - m) *
              (q - 1) ^ (m - (k + 1)) * (Nat.stirlingSecond m (k + 1) : ℚ)) +
            (Nat.choose r (m + 1) : ℚ) * ((q - 1) / q) ^ (r - m) *
              (q - 1) ^ (m + 1 - (k + 1)) * (Nat.stirlingSecond (m + 1) (k + 1) : ℚ) := by
          intro m hm
          have hmr : m ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
          rw [Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
          have hmk1 : m + 1 - (k + 1) = m - k := by omega
          rw [hmk1]
          have hS : (Nat.stirlingSecond (m + 1) (k + 1) : ℚ) =
              ((k + 1 : ℚ)) * (Nat.stirlingSecond m (k + 1) : ℚ) + (Nat.stirlingSecond m k : ℚ) := by
            rw [Nat.stirlingSecond_succ_succ]; push_cast; ring
          have hpow_k : (q - 1) ^ (m - k) * (Nat.stirlingSecond m (k + 1) : ℚ) =
              (q - 1) * (q - 1) ^ (m - (k + 1)) * (Nat.stirlingSecond m (k + 1) : ℚ) := by
            by_cases hmk : k + 1 ≤ m
            · have : m - k = (m - (k + 1)) + 1 := by omega
              rw [this, pow_succ']
            · have hlt : m < k + 1 := by omega
              simp [Nat.stirlingSecond_eq_zero_of_lt hlt]
          have hsplit : ((Nat.choose r m : ℚ) + (Nat.choose r (m + 1) : ℚ)) *
              ((q - 1) / q) ^ (r - m) * (q - 1) ^ (m - k) * (Nat.stirlingSecond (m + 1) (k + 1) : ℚ) =
              (Nat.choose r m : ℚ) * ((q - 1) / q) ^ (r - m) *
                ((q - 1) ^ (m - k) * (Nat.stirlingSecond (m + 1) (k + 1) : ℚ)) +
              (Nat.choose r (m + 1) : ℚ) * ((q - 1) / q) ^ (r - m) *
                (q - 1) ^ (m - k) * (Nat.stirlingSecond (m + 1) (k + 1) : ℚ) := by ring
          have hmsucc : m.succ = m + 1 := rfl
          rw [hmsucc, hsplit]
          have hA : (q - 1) ^ (m - k) * (Nat.stirlingSecond (m + 1) (k + 1) : ℚ) =
              (k + 1 : ℚ) * ((q - 1) * (q - 1) ^ (m - (k + 1)) * (Nat.stirlingSecond m (k + 1) : ℚ)) +
              (q - 1) ^ (m - k) * (Nat.stirlingSecond m k : ℚ) := by
            rw [hS, mul_add, ← mul_assoc, mul_comm ((q - 1) ^ (m - k)) ((k + 1 : ℚ)), mul_assoc, hpow_k]
          rw [hA]; ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
        rw [← Finset.mul_sum]
        -- Now match the 3rd sum (choose r (m+1)) with the 1st term on RHS!
        have h3 : ∑ m ∈ Finset.range (r + 1),
            (Nat.choose r (m + 1) : ℚ) * ((q - 1) / q) ^ (r - m) *
              (q - 1) ^ (m + 1 - (k + 1)) * (Nat.stirlingSecond (m + 1) (k + 1) : ℚ) =
            (q - 1) * (∑ n ∈ Finset.range (r + 1),
              (Nat.choose r n : ℚ) * ((q - 1) / q) ^ (r - n) *
                (q - 1) ^ (n - (k + 1)) * (Nat.stirlingSecond n (k + 1) : ℚ)) * (1 / q) := by
          rw [Finset.sum_range_succ]
          simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r), Nat.cast_zero, zero_mul, add_zero]
          conv_rhs => rw [Finset.sum_range_succ']
          simp only [Nat.stirlingSecond_zero_succ, Nat.cast_zero, mul_zero, add_zero]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun m hm => ?_
          have hmr : m + 1 ≤ r := by have := Finset.mem_range.mp hm; omega
          have hsub : r - m = (r - (m + 1)) + 1 := by omega
          rw [hsub, pow_succ']; ring
        rw [h3]; ring
      rw [hRHS, hrise]
      have hfactor : (q - 1) * (1 / q) + ((k + 1 : ℚ) * (q - 1)) =
          (q - 1) * ((((k + 1 : ℕ) : ℚ) * q + 1) / q) := by
        push_cast; field_simp [hq]; ring
      set S1 := ∑ n ∈ Finset.range (r + 1),
        (Nat.choose r n : ℚ) * ((q - 1) / q) ^ (r - n) *
          (q - 1) ^ (n - (k + 1)) * (Nat.stirlingSecond n (k + 1) : ℚ)
      set S0 := ∑ n ∈ Finset.range (r + 1),
        (Nat.choose r n : ℚ) * ((q - 1) / q) ^ (r - n) *
          (q - 1) ^ (n - k) * (Nat.stirlingSecond n k : ℚ)
      calc ((((k + 1 : ℕ) : ℚ) * q + 1) / q) *
            ((q - 1) * (((((k + 1 : ℕ) : ℚ) * q + 1) / q) * riseProd q k * S1) + riseProd q k * S0)
          = ((((k + 1 : ℕ) : ℚ) * q + 1) / q) * riseProd q k *
            ((q - 1) * ((((k + 1 : ℕ) : ℚ) * q + 1) / q) * S1 + S0) := by ring
        _ = ((((k + 1 : ℕ) : ℚ) * q + 1) / q) * riseProd q k *
            (((q - 1) * (1 / q) + ((k + 1 : ℚ) * (q - 1))) * S1 + S0) := by rw [← hfactor]
        _ = ((((k + 1 : ℕ) : ℚ) * q + 1) / q) * riseProd q k *
            ((q - 1) * S1 * (1 / q) + S0 + ((k + 1 : ℚ) * (q - 1)) * S1) := by ring

/-! ### Part 6: Power series differential equations -/

def uSeries (q : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if n = 0 then 0 else (q - 1) ^ (n - 1) / (n.factorial : ℚ)

lemma coeff_uSeries_zero (q : ℚ) : PowerSeries.coeff 0 (uSeries q) = 0 := by
  simp [uSeries]

lemma coeff_uSeries_succ (q : ℚ) (n : ℕ) :
    PowerSeries.coeff (n + 1) (uSeries q) = (q - 1) ^ n / ((n + 1).factorial : ℚ) := by
  simp [uSeries]

lemma deriv_uSeries (q : ℚ) :
    PowerSeries.derivative ℚ (uSeries q) = 1 + PowerSeries.C (q - 1) * uSeries q := by
  ext n
  rw [PowerSeries.coeff_derivative, map_add, PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp [uSeries]
  | succ n =>
    simp only [coeff_uSeries_succ, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_add]
    rw [Nat.factorial_succ]
    push_cast
    have h1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h2 : ((n + 1).factorial : ℚ) ≠ 0 := by positivity
    have h3 : (n.factorial : ℚ) ≠ 0 := by positivity
    rw [pow_succ']
    field_simp [h1, h2, h3]

lemma coeff_uSeries_pow (q : ℚ) : ∀ k n : ℕ,
    PowerSeries.coeff n (uSeries q ^ k) =
      (k.factorial : ℚ) * (Nat.stirlingSecond n k : ℚ) * (q - 1) ^ (n - k) / (n.factorial : ℚ) := by
  intro k
  induction k with
  | zero =>
    intro n
    cases n with
    | zero => simp
    | succ n => simp [Nat.stirlingSecond_succ_zero]
  | succ k ih =>
    -- Prove by induction on n using derivative!
    intro n
    induction n with
    | zero =>
      rw [pow_succ, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
        ← PowerSeries.coeff_zero_eq_constantCoeff, coeff_uSeries_zero, mul_zero]
      simp [Nat.stirlingSecond_zero_succ]
    | succ n ihn =>
      -- Compare derivative coeff at n:
      -- (n+1) * coeff (n+1) (u^(k+1)) = coeff n (deriv (u^(k+1)))
      -- = coeff n ((k+1) * u^k * (1 + (q-1) * u))
      have hderiv : PowerSeries.derivative ℚ (uSeries q ^ (k + 1)) =
          PowerSeries.C ((k + 1 : ℕ) : ℚ) * (uSeries q ^ k + PowerSeries.C (q - 1) * uSeries q ^ (k + 1)) := by
        rw [PowerSeries.derivative_pow, Nat.add_sub_cancel, deriv_uSeries]
        rw [pow_succ]
        have hC : ((k + 1 : ℕ) : PowerSeries ℚ) = PowerSeries.C ((k + 1 : ℕ) : ℚ) := by simp
        rw [hC]; ring
      have hc := congrArg (PowerSeries.coeff n) hderiv
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, map_add,
        PowerSeries.coeff_C_mul, ih n, ihn] at hc
      have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
      have hfac : ((n + 1).factorial : ℚ) = ((n : ℚ) + 1) * (n.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hfacn : (n.factorial : ℚ) ≠ 0 := by positivity
      have hS : (Nat.stirlingSecond (n + 1) (k + 1) : ℚ) =
          ((k + 1 : ℕ) : ℚ) * (Nat.stirlingSecond n (k + 1) : ℚ) + (Nat.stirlingSecond n k : ℚ) := by
        rw [Nat.stirlingSecond_succ_succ]; push_cast; ring
      have hpow : (q - 1) * (q - 1) ^ (n - (k + 1)) * (Nat.stirlingSecond n (k + 1) : ℚ) =
          (q - 1) ^ (n - k) * (Nat.stirlingSecond n (k + 1) : ℚ) := by
        by_cases hkn : k + 1 ≤ n
        · have : n - k = (n - (k + 1)) + 1 := by omega
          rw [this, pow_succ']
        · simp [Nat.stirlingSecond_eq_zero_of_lt (by omega : n < k + 1)]
      have hfk : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hsub : n + 1 - (k + 1) = n - k := by omega
      rw [hsub, hfac, hS, hfk]
      rw [hfk] at hc
      have hhc : (q - 1) * (((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) * (Nat.stirlingSecond n (k + 1) : ℚ) *
          (q - 1) ^ (n - (k + 1)) / (n.factorial : ℚ)) =
          ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) * ((q - 1) ^ (n - k) * (Nat.stirlingSecond n (k + 1) : ℚ)) /
            (n.factorial : ℚ) := by
        rw [show (q - 1) * (((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) * (Nat.stirlingSecond n (k + 1) : ℚ) *
          (q - 1) ^ (n - (k + 1)) / (n.factorial : ℚ)) =
          ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) *
            ((q - 1) * (q - 1) ^ (n - (k + 1)) * (Nat.stirlingSecond n (k + 1) : ℚ)) / (n.factorial : ℚ) by ring,
          hpow]
      rw [hhc] at hc
      apply mul_right_cancel₀ hn1
      rw [hc]
      field_simp [hn1, hfacn]
      ring

lemma one_sub_uSeries_mul_deriv_exponent (q : ℕ) :
    (1 - uSeries (q : ℚ)) * PowerSeries.derivative ℚ (exponent q) = 1 := by
  ext n
  have hde : ∀ m : ℕ, PowerSeries.coeff m (PowerSeries.derivative ℚ (exponent q)) =
      ∑ k ∈ Finset.range (m + 1), PowerSeries.coeff m (uSeries (q : ℚ) ^ k) := by
    intro m
    rw [PowerSeries.coeff_derivative]
    simp only [exponent, PowerSeries.coeff_mk]
    simp_rw [coeff_uSeries_pow, ← Finset.sum_div]
    rw [Nat.factorial_succ]
    have h1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have h2 : (m.factorial : ℚ) ≠ 0 := by positivity
    push_cast
    field_simp [h1, h2]
  have hu_ge : ∀ k m : ℕ, m < k → PowerSeries.coeff m (uSeries (q : ℚ) ^ k) = 0 := by
    intro k m hmk
    rw [coeff_uSeries_pow, Nat.stirlingSecond_eq_zero_of_lt hmk]
    simp
  rw [sub_mul, one_mul, map_sub, hde n, PowerSeries.coeff_mul]
  have hconv : ∑ p ∈ HasAntidiagonal.antidiagonal n,
      PowerSeries.coeff p.1 (uSeries (q : ℚ)) *
        PowerSeries.coeff p.2 (PowerSeries.derivative ℚ (exponent q)) =
      ∑ k ∈ Finset.range n, PowerSeries.coeff n (uSeries (q : ℚ) ^ (k + 1)) := by
    simp_rw [hde]
    have hpad : ∀ p ∈ HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 (uSeries (q : ℚ)) *
          (∑ k ∈ Finset.range (p.2 + 1), PowerSeries.coeff p.2 (uSeries (q : ℚ) ^ k)) =
        ∑ k ∈ Finset.range n,
          PowerSeries.coeff p.1 (uSeries (q : ℚ)) * PowerSeries.coeff p.2 (uSeries (q : ℚ) ^ k) := by
      intro p hp
      have hp_eq : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · simp [hp1, coeff_uSeries_zero]
      · rw [Finset.mul_sum]
        refine Finset.sum_subset (Finset.range_mono (by omega : p.2 + 1 ≤ n)) ?_
        intro k _ hk
        rw [hu_ge k p.2 (by simp at hk; omega), mul_zero]
    rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ', PowerSeries.coeff_mul]
  rw [hconv]
  cases n with
  | zero => simp [coeff_uSeries_pow]
  | succ n =>
    rw [Finset.sum_range_succ', coeff_uSeries_pow, Nat.stirlingSecond_succ_zero]
    simp

/-- `H q` is the formal power series `e^{((q-1)/q) x} * ∑_k (∏_{j=0}^{k-1} (j*q+1)/q) u^k / k!`. -/
def fallProd (q : ℚ) : ℕ → ℚ
  | 0 => 1
  | k + 1 => fallProd q k * ((k : ℚ) * q + 1) / q

lemma fallProd_succ (q : ℚ) (k : ℕ) :
    fallProd q (k + 1) = (1 / q) * riseProd q k := by
  induction k with
  | zero => simp [fallProd, riseProd]
  | succ k ih =>
    change fallProd q (k + 1) * (((k + 1 : ℕ) : ℚ) * q + 1) / q = _
    rw [ih]
    simp only [riseProd]
    ring

noncomputable def GSeries (q : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1), (fallProd q k / (k.factorial : ℚ)) * PowerSeries.coeff n (uSeries q ^ k)

def expScale (c : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => c ^ n / (n.factorial : ℚ)

lemma deriv_expScale (c : ℚ) :
    PowerSeries.derivative ℚ (expScale c) = PowerSeries.C c * expScale c := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
  simp only [expScale, PowerSeries.coeff_mk]
  rw [Nat.factorial_succ, pow_succ']
  have h1 : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : (n.factorial : ℚ) ≠ 0 := by positivity
  push_cast
  field_simp [h1, h2]

lemma deriv_GSeries (q : ℚ) (hq : q ≠ 0) :
    PowerSeries.derivative ℚ (GSeries q) =
      PowerSeries.C (1 / q) *
        (PowerSeries.mk fun n =>
          ∑ k ∈ Finset.range (n + 1), (riseProd q k / (k.factorial : ℚ)) * PowerSeries.coeff n (uSeries q ^ k)) *
        PowerSeries.derivative ℚ (uSeries q) := by
  -- Actually even simpler: directly prove `(1 - uSeries q) * deriv (expScale ((q-1)/q) * GSeries q) = expScale ((q-1)/q) * GSeries q`
  -- AND `deriv (expScale ((q-1)/q) * GSeries q) = deriv (partialSumEGF b)`!
  -- Wait: let's prove `deriv GSeries q` directly first!
  ext n
  rw [PowerSeries.coeff_derivative]
  simp only [GSeries, PowerSeries.coeff_mk]
  -- On LHS: (n+1) * ∑_{k=0}^{n+1} (fallProd q k / k!) * coeff (n+1) (u^k)
  -- The k=0 term vanishes since coeff (n+1) 1 = 0!
  rw [Finset.sum_range_succ']
  have h0 : PowerSeries.coeff (n + 1) (uSeries q ^ 0) = 0 := by simp
  rw [h0, mul_zero, add_zero, Finset.sum_mul]
  have hlhs : ∀ k ∈ Finset.range (n + 1),
      ((fallProd q (k + 1) / ((k + 1).factorial : ℚ)) *
        PowerSeries.coeff (n + 1) (uSeries q ^ (k + 1))) * ((n : ℚ) + 1) =
      (1 / q) * (riseProd q k / (k.factorial : ℚ)) *
        PowerSeries.coeff n (uSeries q ^ k * PowerSeries.derivative ℚ (uSeries q)) := by
    intro k _
    have hd := congrArg (PowerSeries.coeff n) (PowerSeries.derivative_pow (R := ℚ) (uSeries q) (k + 1))
    rw [PowerSeries.coeff_derivative, Nat.add_sub_cancel] at hd
    have hfk : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hfk0 : (k.factorial : ℚ) ≠ 0 := by positivity
    rw [fallProd_succ, hfk]
    have hmul : PowerSeries.coeff n (((k + 1 : ℕ) : PowerSeries ℚ) * uSeries q ^ k * PowerSeries.derivative ℚ (uSeries q)) =
        ((k + 1 : ℕ) : ℚ) * PowerSeries.coeff n (uSeries q ^ k * PowerSeries.derivative ℚ (uSeries q)) := by
      have hC : ((k + 1 : ℕ) : PowerSeries ℚ) = PowerSeries.C ((k + 1 : ℕ) : ℚ) := by simp
      rw [mul_assoc, hC, PowerSeries.coeff_C_mul]
    rw [hmul] at hd
    calc (1 / q * riseProd q k / (((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ)) *
          PowerSeries.coeff (n + 1) (uSeries q ^ (k + 1))) * ((n : ℚ) + 1)
        = (1 / q * riseProd q k / (((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ))) *
          (PowerSeries.coeff (n + 1) (uSeries q ^ (k + 1)) * ((n : ℚ) + 1)) := by ring
      _ = (1 / q * riseProd q k / (((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ))) *
          (((k + 1 : ℕ) : ℚ) * PowerSeries.coeff n (uSeries q ^ k * PowerSeries.derivative ℚ (uSeries q))) := by rw [hd]
      _ = (1 / q) * (riseProd q k / (k.factorial : ℚ)) *
          PowerSeries.coeff n (uSeries q ^ k * PowerSeries.derivative ℚ (uSeries q)) := by
        field_simp [hq, hk1, hfk0]
  rw [Finset.sum_congr rfl hlhs]
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk]
  have hu_ge : ∀ k m : ℕ, m < k → PowerSeries.coeff m (uSeries q ^ k) = 0 := by
    intro k m hmk; rw [coeff_uSeries_pow, Nat.stirlingSecond_eq_zero_of_lt hmk]; simp
  have hpad : ∀ p ∈ HasAntidiagonal.antidiagonal n,
      (∑ k ∈ Finset.range (p.1 + 1), (riseProd q k / (k.factorial : ℚ)) * PowerSeries.coeff p.1 (uSeries q ^ k)) *
        PowerSeries.coeff p.2 (PowerSeries.derivative ℚ (uSeries q)) =
      ∑ k ∈ Finset.range (n + 1), (riseProd q k / (k.factorial : ℚ)) *
        (PowerSeries.coeff p.1 (uSeries q ^ k) * PowerSeries.coeff p.2 (PowerSeries.derivative ℚ (uSeries q))) := by
    intro p hp
    have hp_eq : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp hp
    rw [Finset.sum_mul]
    refine (Finset.sum_subset (Finset.range_mono (by omega : p.1 + 1 ≤ n + 1)) ?_).trans ?_
    · intro k _ hk; rw [hu_ge k p.1 (by simp at hk; omega), mul_zero, zero_mul]
    · refine Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl hpad, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [PowerSeries.coeff_mul, ← Finset.mul_sum, mul_assoc]

/-- `RSeries q` is `∑_k (riseProd q k / k!) u^k`. -/
noncomputable def RSeries (q : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1), (riseProd q k / (k.factorial : ℚ)) * PowerSeries.coeff n (uSeries q ^ k)

lemma one_sub_uSeries_mul_RSeries (q : ℚ) (hq : q ≠ 0) :
    (1 - uSeries q) * RSeries q = GSeries q := by
  ext n
  have hu_ge : ∀ k m : ℕ, m < k → PowerSeries.coeff m (uSeries q ^ k) = 0 := by
    intro k m hmk; rw [coeff_uSeries_pow, Nat.stirlingSecond_eq_zero_of_lt hmk]; simp
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_mul]
  simp only [RSeries, GSeries, PowerSeries.coeff_mk]
  have hconv : ∑ p ∈ HasAntidiagonal.antidiagonal n,
      PowerSeries.coeff p.1 (uSeries q) *
        (∑ k ∈ Finset.range (p.2 + 1), (riseProd q k / (k.factorial : ℚ)) * PowerSeries.coeff p.2 (uSeries q ^ k)) =
      ∑ k ∈ Finset.range n, (riseProd q k / (k.factorial : ℚ)) * PowerSeries.coeff n (uSeries q ^ (k + 1)) := by
    have hpad : ∀ p ∈ HasAntidiagonal.antidiagonal n,
        PowerSeries.coeff p.1 (uSeries q) *
          (∑ k ∈ Finset.range (p.2 + 1), (riseProd q k / (k.factorial : ℚ)) * PowerSeries.coeff p.2 (uSeries q ^ k)) =
        ∑ k ∈ Finset.range n, (riseProd q k / (k.factorial : ℚ)) *
          (PowerSeries.coeff p.1 (uSeries q) * PowerSeries.coeff p.2 (uSeries q ^ k)) := by
      intro p hp
      have hp_eq : p.1 + p.2 = n := HasAntidiagonal.mem_antidiagonal.mp hp
      by_cases hp1 : p.1 = 0
      · simp [hp1, coeff_uSeries_zero]
      · rw [Finset.mul_sum]
        refine (Finset.sum_subset (Finset.range_mono (by omega : p.2 + 1 ≤ n)) ?_).trans ?_
        · intro k _ hk; rw [hu_ge k p.2 (by simp at hk; omega), mul_zero, mul_zero]
        · refine Finset.sum_congr rfl fun k _ => by ring
    rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [pow_succ', PowerSeries.coeff_mul, ← Finset.mul_sum]
  rw [hconv]
  cases n with
  | zero => simp [riseProd, fallProd]
  | succ n =>
    rw [Finset.sum_range_succ' (fun k => (riseProd q k / (k.factorial : ℚ)) * PowerSeries.coeff (n + 1) (uSeries q ^ k))]
    rw [Finset.sum_range_succ' (fun k => (fallProd q k / (k.factorial : ℚ)) * PowerSeries.coeff (n + 1) (uSeries q ^ k))]
    have h0 : PowerSeries.coeff (n + 1) (uSeries q ^ 0) = 0 := by simp
    simp only [h0, mul_zero, add_zero]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hfk : ((k + 1).factorial : ℚ) = ((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hfk0 : (k.factorial : ℚ) ≠ 0 := by positivity
    rw [fallProd_succ, hfk]
    have hdiff : riseProd q (k + 1) / (((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ)) -
        riseProd q k / (k.factorial : ℚ) =
        (1 / q) * riseProd q k / (((k + 1 : ℕ) : ℚ) * (k.factorial : ℚ)) := by
      simp only [riseProd]
      push_cast
      field_simp [hq, hk1, hfk0]; ring
    rw [← sub_mul, hdiff]

lemma deriv_H_eq_expScale_mul_RSeries (q : ℚ) (hq : q ≠ 0) :
    PowerSeries.derivative ℚ (expScale ((q - 1) / q) * GSeries q) =
      expScale ((q - 1) / q) * RSeries q := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_expScale, deriv_GSeries q hq, deriv_uSeries]
  rw [← one_sub_uSeries_mul_RSeries q hq]
  have hC1 : PowerSeries.C ((q - 1) / q) = PowerSeries.C (q - 1) * PowerSeries.C (1 / q) := by
    rw [← map_mul]; congr 1; ring
  have hC2 : PowerSeries.C (q - 1) * PowerSeries.C (1 / q) + PowerSeries.C (1 / q) = 1 := by
    rw [← map_mul, ← map_add]
    have : (q - 1) * (1 / q) + 1 / q = 1 := by field_simp [hq]; ring
    rw [this, map_one]
  calc expScale ((q - 1) / q) * (PowerSeries.C (1 / q) * RSeries q * (1 + PowerSeries.C (q - 1) * uSeries q)) +
        ((1 - uSeries q) * RSeries q) * (PowerSeries.C ((q - 1) / q) * expScale ((q - 1) / q))
      = expScale ((q - 1) / q) * RSeries q *
        (PowerSeries.C ((q - 1) / q) * (1 - uSeries q) +
          PowerSeries.C (1 / q) * (1 + PowerSeries.C (q - 1) * uSeries q)) := by ring
    _ = expScale ((q - 1) / q) * RSeries q *
        (PowerSeries.C (q - 1) * PowerSeries.C (1 / q) + PowerSeries.C (1 / q)) := by rw [hC1]; ring
    _ = expScale ((q - 1) / q) * RSeries q := by rw [hC2, mul_one]

lemma deriv_partialSumEGF_eq_expScale_mul_RSeries {q : ℕ} (hq : 0 < q)
    {b : ℕ → ℤ} (hb : satisfiesRecurrence q b) :
    PowerSeries.derivative ℚ (partialSumEGF b) =
      expScale (((q : ℚ) - 1) / (q : ℚ)) * RSeries (q : ℚ) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext r
  rw [PowerSeries.coeff_derivative]
  simp only [partialSumEGF, PowerSeries.coeff_mk]
  have hfac : ((r + 1).factorial : ℚ) = ((r : ℚ) + 1) * (r.factorial : ℚ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hr1 : ((r : ℚ) + 1) ≠ 0 := by positivity
  have hfacr : (r.factorial : ℚ) ≠ 0 := by positivity
  have hU0 : (↑(∑ k ∈ Finset.range (2 ^ r), b k) : ℚ) =
      ∑ k ∈ Finset.range (r + 1), C (q : ℚ) r k := by
    have := U_eq_sum_C hq hb r 0
    simp only [U, pow_zero, one_mul, mul_one] at this
    exact this
  rw [hU0, hfac]
  have hlhs : ((∑ k ∈ Finset.range (r + 1), C (q : ℚ) r k) /
      (((r : ℚ) + 1) * (r.factorial : ℚ))) * ((r : ℚ) + 1) =
      (∑ k ∈ Finset.range (r + 1), C (q : ℚ) r k) / (r.factorial : ℚ) := by
    field_simp [hr1, hfacr]
  rw [hlhs]
  -- Expand RHS coeff_mul
  rw [PowerSeries.coeff_mul]
  simp only [expScale, RSeries, PowerSeries.coeff_mk]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a c =>
    (((q : ℚ) - 1) / (q : ℚ)) ^ a / (a.factorial : ℚ) *
      ∑ k ∈ Finset.range (c + 1), (riseProd (q : ℚ) k / (k.factorial : ℚ)) *
        PowerSeries.coeff c (uSeries (q : ℚ) ^ k))]
  -- Substitute C_closed_form on LHS and match sums!
  simp_rw [C_closed_form (q : ℚ) hq0 r, Finset.mul_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  -- Reindex LHS n -> r - n (so a = r - n, c = n)
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun a ha => ?_
  have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hsub : r + 1 - 1 - a = r - a := by omega
  rw [hsub]
  -- In LHS, k ranges over range (r + 1), but stirlingSecond (r - a) k = 0 for k > r - a
  symm
  refine (Finset.sum_subset (Finset.range_mono (by omega : r - a + 1 ≤ r + 1)) ?_).trans ?_
  · intro k _ hk
    rw [coeff_uSeries_pow, Nat.stirlingSecond_eq_zero_of_lt (by simp at hk; omega)]
    simp
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_uSeries_pow]
    have hchoose : (Nat.choose r (r - a) : ℚ) * (a.factorial : ℚ) * ((r - a).factorial : ℚ) =
        (r.factorial : ℚ) := by
      have := Nat.choose_mul_factorial_mul_factorial har
      rw [← Nat.choose_symm har] at this
      have hcast := congrArg (Nat.cast (R := ℚ)) this
      push_cast at hcast
      linarith
    have ha_fac : (a.factorial : ℚ) ≠ 0 := by positivity
    have hra_fac : ((r - a).factorial : ℚ) ≠ 0 := by positivity
    have hk_fac : (k.factorial : ℚ) ≠ 0 := by positivity
    have hrr : r - (r - a) = a := by omega
    rw [hrr]
    field_simp [hfacr, ha_fac, hra_fac, hk_fac]
    rw [← hchoose]
    ring

lemma powerSeries_eq_of_deriv_eq {F G : PowerSeries ℚ}
    (h0 : PowerSeries.constantCoeff F = PowerSeries.constantCoeff G)
    (hd : PowerSeries.derivative ℚ F = PowerSeries.derivative ℚ G) : F = G := by
  ext n
  cases n with
  | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0
  | succ n =>
    have hc := congrArg (PowerSeries.coeff n) hd
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative] at hc
    exact mul_right_cancel₀ (by positivity : ((n : ℚ) + 1) ≠ 0) hc

lemma partialSumEGF_eq_H {q : ℕ} (hq : 0 < q) {b : ℕ → ℤ} (hb : satisfiesRecurrence q b) :
    partialSumEGF b = expScale (((q : ℚ) - 1) / (q : ℚ)) * GSeries (q : ℚ) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  apply powerSeries_eq_of_deriv_eq
  · simp [partialSumEGF, expScale, GSeries, fallProd, coeff_uSeries_pow]
  · rw [deriv_partialSumEGF_eq_expScale_mul_RSeries hq hb, deriv_H_eq_expScale_mul_RSeries (q : ℚ) hq0]

lemma powerSeries_ode_unique {F G g : PowerSeries ℚ}
    (h0 : PowerSeries.constantCoeff F = PowerSeries.constantCoeff G)
    (hF : PowerSeries.derivative ℚ F = F * g)
    (hG : PowerSeries.derivative ℚ G = G * g) : F = G := by
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0
    | succ n =>
      have hcF := congrArg (PowerSeries.coeff n) hF
      have hcG := congrArg (PowerSeries.coeff n) hG
      rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hcF hcG
      apply mul_right_cancel₀ (by positivity : ((n : ℚ) + 1) ≠ 0)
      rw [hcF, hcG]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp1 : p.1 < n + 1 := by
        have := HasAntidiagonal.mem_antidiagonal.mp hp; omega
      rw [ih p.1 hp1]

lemma deriv_partialSumEGF_ode {q : ℕ} (hq : 0 < q) {b : ℕ → ℤ} (hb : satisfiesRecurrence q b) :
    PowerSeries.derivative ℚ (partialSumEGF b) =
      partialSumEGF b * PowerSeries.derivative ℚ (exponent q) := by
  have hq0 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hH := partialSumEGF_eq_H hq hb
  have hd := deriv_partialSumEGF_eq_expScale_mul_RSeries hq hb
  have h1 := one_sub_uSeries_mul_RSeries (q : ℚ) hq0
  have h2 := one_sub_uSeries_mul_deriv_exponent q
  calc PowerSeries.derivative ℚ (partialSumEGF b)
      = expScale (((q : ℚ) - 1) / (q : ℚ)) * RSeries (q : ℚ) * 1 := by rw [hd, mul_one]
    _ = expScale (((q : ℚ) - 1) / (q : ℚ)) * RSeries (q : ℚ) *
        ((1 - uSeries (q : ℚ)) * PowerSeries.derivative ℚ (exponent q)) := by rw [h2]
    _ = expScale (((q : ℚ) - 1) / (q : ℚ)) * ((1 - uSeries (q : ℚ)) * RSeries (q : ℚ)) *
        PowerSeries.derivative ℚ (exponent q) := by ring
    _ = expScale (((q : ℚ) - 1) / (q : ℚ)) * GSeries (q : ℚ) *
        PowerSeries.derivative ℚ (exponent q) := by rw [h1]
    _ = partialSumEGF b * PowerSeries.derivative ℚ (exponent q) := by rw [← hH]

lemma partialSumEGF_eq_exp_subst {q : ℕ} (hq : 0 < q) {b : ℕ → ℤ} (hb : satisfiesRecurrence q b) :
    partialSumEGF b = (PowerSeries.exp ℚ).subst (exponent q) := by
  have hexp0 : PowerSeries.constantCoeff (exponent q) = 0 := by
    simp [exponent]
  have hsub_has : PowerSeries.HasSubst (exponent q) :=
    PowerSeries.HasSubst.of_constantCoeff_zero hexp0
  apply powerSeries_ode_unique (g := PowerSeries.derivative ℚ (exponent q))
  · have hcs : PowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst (exponent q)) = 1 := by
      change MvPowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst (exponent q)) = 1
      rw [PowerSeries.constantCoeff_subst hsub_has (PowerSeries.exp ℚ), finsum_eq_single _ 0]
      · simp
      · intro d hd
        have h0 : MvPowerSeries.constantCoeff (exponent q ^ d) = 0 := by
          rw [map_pow]
          change (PowerSeries.constantCoeff (exponent q)) ^ d = 0
          rw [hexp0, zero_pow hd]
        rw [h0, smul_zero]
    rw [hcs]
    simp [partialSumEGF]
  · exact deriv_partialSumEGF_ode hq hb
  · rw [PowerSeries.derivative_subst hsub_has, PowerSeries.derivative_exp]

lemma q2_identity {b : ℕ → ℤ} (hb : satisfiesRecurrence 2 b) :
    partialSumEGF b ^ 2 * (2 - PowerSeries.exp ℚ) = PowerSeries.exp ℚ := by
  have hq : (0 : ℕ) < 2 := by norm_num
  have hq0 : (2 : ℚ) ≠ 0 := by norm_num
  have hu : 1 - uSeries (2 : ℚ) = 2 - PowerSeries.exp ℚ := by
    ext n
    cases n with
    | zero =>
      simp only [map_sub, PowerSeries.coeff_zero_eq_constantCoeff, map_one, map_ofNat,
        PowerSeries.constantCoeff_exp]
      have h0 : PowerSeries.constantCoeff (uSeries (2 : ℚ)) = 0 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_uSeries_zero]
      rw [h0]; norm_num
    | succ n =>
      simp only [map_sub, PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, zero_sub,
        coeff_uSeries_succ, PowerSeries.coeff_exp, Algebra.algebraMap_self, RingHom.id_apply]
      have h1 : ((2 : ℚ) - 1) ^ n = 1 := by norm_num
      have h2 : PowerSeries.coeff (n + 1) (2 : PowerSeries ℚ) = 0 := by
        rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
          PowerSeries.coeff_C]
        simp
      rw [h1, h2]; ring
  have hrel : (2 - PowerSeries.exp ℚ) * PowerSeries.derivative ℚ (partialSumEGF b) = partialSumEGF b := by
    rw [← hu, deriv_partialSumEGF_eq_expScale_mul_RSeries hq hb, partialSumEGF_eq_H hq hb]
    calc (1 - uSeries (2 : ℚ)) * (expScale (((2 : ℚ) - 1) / 2) * RSeries (2 : ℚ))
        = expScale (((2 : ℚ) - 1) / 2) * ((1 - uSeries (2 : ℚ)) * RSeries (2 : ℚ)) := by ring
      _ = expScale (((2 : ℚ) - 1) / 2) * GSeries (2 : ℚ) := by
        rw [one_sub_uSeries_mul_RSeries (2 : ℚ) hq0]
  apply powerSeries_ode_unique (g := 1)
  · simp only [map_mul, map_pow, map_sub, map_ofNat, PowerSeries.constantCoeff_exp]
    have h0 : PowerSeries.constantCoeff (partialSumEGF b) = 1 := by
      simp [partialSumEGF]
    rw [h0]; norm_num
  · rw [mul_one, Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_pow, map_sub,
      show PowerSeries.derivative ℚ (2 : PowerSeries ℚ) = 0 from by
        rw [show (2 : PowerSeries ℚ) = PowerSeries.C 2 from (map_ofNat PowerSeries.C 2).symm,
          PowerSeries.derivative_C],
      PowerSeries.derivative_exp, zero_sub]
    calc partialSumEGF b ^ 2 * (-PowerSeries.exp ℚ) +
          (2 - PowerSeries.exp ℚ) * ((2 : PowerSeries ℚ) * partialSumEGF b ^ (2 - 1) * PowerSeries.derivative ℚ (partialSumEGF b))
        = 2 * partialSumEGF b * ((2 - PowerSeries.exp ℚ) * PowerSeries.derivative ℚ (partialSumEGF b)) -
          partialSumEGF b ^ 2 * PowerSeries.exp ℚ := by ring
      _ = 2 * partialSumEGF b * partialSumEGF b - partialSumEGF b ^ 2 * PowerSeries.exp ℚ := by rw [hrel]
      _ = partialSumEGF b ^ 2 * (2 - PowerSeries.exp ℚ) := by ring
  · rw [mul_one, PowerSeries.derivative_exp]

theorem main_proof :
    (∀ b, satisfiesRecurrence 2 b →
      partialSumEGF b ^ 2 * (2 - PowerSeries.exp ℚ) = PowerSeries.exp ℚ) ∧
    ∀ q : ℕ, 0 < q →
      (∃ b, satisfiesRecurrence q b) ∧
      ∀ b, satisfiesRecurrence q b →
        partialSumEGF b = (PowerSeries.exp ℚ).subst (exponent q) := by
  refine ⟨fun b hb => q2_identity hb, fun q hq => ⟨⟨bRec q, bRec_satisfies q⟩,
    fun b hb => partialSumEGF_eq_exp_subst hq hb⟩⟩

end Mo474865

theorem OMA.solution : type_of% @OMA.S_mo_474865.main :=
  Mo474865.main_proof
