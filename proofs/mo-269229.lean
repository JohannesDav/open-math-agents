import Mathlib
import OMAStatements.S_mo_269229

open scoped Pointwise

namespace Mo269229

open OMA.S_mo_269229

/-! ### Part 1: Basic properties of atoms and pointwise sumsets in `Finset ℕ` -/

lemma mem_zero_iff {a : ℕ} : a ∈ (0 : Finset ℕ) ↔ a = 0 :=
  Finset.mem_zero

lemma zero_mem_nsmul {X : Finset ℕ} (h0 : 0 ∈ X) : ∀ n : ℕ, 0 ∈ n • X
  | 0 => by simp
  | n + 1 => by
    rw [succ_nsmul]
    exact Finset.add_mem_add (zero_mem_nsmul h0 n) h0

lemma nsmul_subset_nsmul {X : Finset ℕ} (h0 : 0 ∈ X) {m n : ℕ} (hmn : m ≤ n) :
    m • X ⊆ n • X := by
  induction hmn with
  | refl => exact Finset.Subset.rfl
  | @step k _ ih =>
    intro x hx
    rw [succ_nsmul]
    simpa using Finset.add_mem_add (ih hx) h0

lemma exists_pos_of_ne_zero {A : Finset ℕ} (h0 : 0 ∈ A) (hne : A ≠ 0) :
    ∃ a ∈ A, 0 < a := by
  by_contra h
  push Not at h
  apply hne
  ext x
  rw [mem_zero_iff]
  constructor
  · intro hx; exact Nat.eq_zero_of_le_zero (h x hx)
  · rintro rfl; exact h0

/-- Every 2-element set `{0, c}` with `c > 0` is an atom. -/
lemma isAtom_pair {c : ℕ} (hc : 0 < c) : OMA.S_mo_269229.IsAtom ({0, c} : Finset ℕ) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro h
    have hc0 : c ∈ (0 : Finset ℕ) := h ▸ (by simp : c ∈ ({0, c} : Finset ℕ))
    rw [mem_zero_iff] at hc0
    omega
  · intro B C hB0 hC0 hBC
    by_contra h
    push Not at h
    obtain ⟨b, hbB, hbpos⟩ := exists_pos_of_ne_zero hB0 h.1
    obtain ⟨d, hdC, hdpos⟩ := exists_pos_of_ne_zero hC0 h.2
    have hb_mem : b ∈ ({0, c} : Finset ℕ) := by
      rw [← hBC]; simpa using Finset.add_mem_add hbB hC0
    have hd_mem : d ∈ ({0, c} : Finset ℕ) := by
      rw [← hBC]; simpa using Finset.add_mem_add hB0 hdC
    have hbd_mem : b + d ∈ ({0, c} : Finset ℕ) := by
      rw [← hBC]; exact Finset.add_mem_add hbB hdC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb_mem hd_mem hbd_mem
    omega

/-- Every `A : Finset ℕ` with `0 ∈ A` factors into a list of atoms. -/
lemma exists_atom_factorization (A : Finset ℕ) (h0 : 0 ∈ A) :
    ∃ L : List (Finset ℕ), (∀ B ∈ L, OMA.S_mo_269229.IsAtom B) ∧ L.sum = A := by
  induction hn : A.card using Nat.strong_induction_on generalizing A with
  | _ k ih =>
    by_cases hA0 : A = 0
    · exact ⟨[], by simp, by simp [hA0]⟩
    · by_cases hat : OMA.S_mo_269229.IsAtom A
      · exact ⟨[A], by simp [hat], by simp⟩
      · unfold OMA.S_mo_269229.IsAtom at hat
        push Not at hat
        obtain ⟨B, C, hB0, hC0, hBC, hBne, hCne⟩ := hat h0 hA0
        have hBsub : B ⊆ A := by
          intro b hb; rw [← hBC]; simpa using Finset.add_mem_add hb hC0
        have hCsub : C ⊆ A := by
          intro c hc; rw [← hBC]; simpa using Finset.add_mem_add hB0 hc
        have hBlt : B.card < k := by
          rw [← hn]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hBsub, fun heq => ?_⟩)
          obtain ⟨c, hcC, hcpos⟩ := exists_pos_of_ne_zero hC0 hCne
          let bmax := B.max' ⟨0, hB0⟩
          have hbmax : bmax ∈ B := Finset.max'_mem B ⟨0, hB0⟩
          have hsum_mem : bmax + c ∈ B := by
            rw [heq, ← hBC]; exact Finset.add_mem_add hbmax hcC
          have hle : bmax + c ≤ bmax := Finset.le_max' B _ hsum_mem
          omega
        have hClt : C.card < k := by
          rw [← hn]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hCsub, fun heq => ?_⟩)
          obtain ⟨b, hbB, hbpos⟩ := exists_pos_of_ne_zero hB0 hBne
          let cmax := C.max' ⟨0, hC0⟩
          have hcmax : cmax ∈ C := Finset.max'_mem C ⟨0, hC0⟩
          have hsum_mem : b + cmax ∈ C := by
            rw [heq, ← hBC]; exact Finset.add_mem_add hbB hcmax
          have hle : b + cmax ≤ cmax := Finset.le_max' C _ hsum_mem
          omega
        obtain ⟨LB, hLB_at, hLB_sum⟩ := ih B.card hBlt B hB0 rfl
        obtain ⟨LC, hLC_at, hLC_sum⟩ := ih C.card hClt C hC0 rfl
        refine ⟨LB ++ LC, ?_, ?_⟩
        · intro X hX
          rcases List.mem_append.mp hX with h | h
          · exact hLB_at X h
          · exact hLC_at X h
        · rw [List.sum_append, hLB_sum, hLC_sum, hBC]

/-- The length of any atom factorization of `A` is bounded by `A.max'`. -/
lemma length_le_max'_of_atom_factorization {L : List (Finset ℕ)}
    (hL : ∀ B ∈ L, OMA.S_mo_269229.IsAtom B) :
    ∀ hne : L.sum.Nonempty, L.length ≤ L.sum.max' hne := by
  induction L with
  | nil => intro _; simp
  | cons B t ih =>
    intro hne
    have hB : OMA.S_mo_269229.IsAtom B := hL B (List.mem_cons_self ..)
    have ht : ∀ C ∈ t, OMA.S_mo_269229.IsAtom C := fun C hC => hL C (List.mem_cons_of_mem _ hC)
    have ht0 : 0 ∈ t.sum := by
      clear hne ih hL hB
      induction t with
      | nil => simp
      | cons C r ihr =>
        rw [List.sum_cons]
        have hC := ht C (List.mem_cons_self ..)
        exact Finset.add_mem_add hC.1 (ihr fun D hD => ht D (List.mem_cons_of_mem _ hD))
    obtain ⟨b, hbB, hbpos⟩ := exists_pos_of_ne_zero hB.1 hB.2.1
    have htsum_max : t.sum.max' ⟨0, ht0⟩ ∈ t.sum := Finset.max'_mem t.sum ⟨0, ht0⟩
    have hmem : b + t.sum.max' ⟨0, ht0⟩ ∈ (B :: t).sum := by
      rw [List.sum_cons]; exact Finset.add_mem_add hbB htsum_max
    have hle : b + t.sum.max' ⟨0, ht0⟩ ≤ (B :: t).sum.max' hne := Finset.le_max' _ _ hmem
    have iht := ih ht ⟨0, ht0⟩
    simp only [List.length_cons]
    omega

/-! ### Part 2: Frobenius coin bound and stabilization `(n₀ + 1) • X = n₀ • X + {0, M}` -/

/-- Bézout representation of `S.gcd id` as a `ℤ`-linear combination of elements of `S`. -/
lemma exists_int_linear_comb_gcd (S : Finset ℕ) :
    ∃ c : ℕ → ℤ, (∑ x ∈ S, c x * (x : ℤ)) = ((S.gcd id : ℕ) : ℤ) := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c, hc⟩ := ih
    let g := s.gcd id
    let u := Nat.gcdA a g
    let v := Nat.gcdB a g
    refine ⟨fun x => if x = a then u else v * c x, ?_⟩
    rw [Finset.sum_insert ha]
    dsimp only
    rw [if_pos rfl]
    have hrest : ∑ x ∈ s, (if x = a then u else v * c x) * (x : ℤ) = v * (g : ℤ) := by
      rw [← hc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxa : x ≠ a := fun h => ha (h ▸ hx)
      rw [if_neg hxa]; ring
    rw [hrest, Finset.gcd_insert]
    have hbez : (Nat.gcd a g : ℤ) = (a : ℤ) * u + (g : ℤ) * v := Nat.gcd_eq_gcd_ab a g
    change u * (a : ℤ) + v * (g : ℤ) = (Nat.gcd a g : ℤ)
    linarith

lemma sum_mul_mem_closure {X : Finset ℕ} (k : ℕ → ℕ) :
    (∑ x ∈ X, k x * x) ∈ AddSubmonoid.closure (X : Set ℕ) := by
  refine AddSubmonoid.sum_mem _ fun x hx => ?_
  rw [← smul_eq_mul]
  exact nsmul_mem (AddSubmonoid.subset_closure hx) (k x)

/-- If `X : Finset ℕ` has `X.gcd id = 1` and `X` contains a positive element, then
`AddSubmonoid.closure (X : Set ℕ)` contains all sufficiently large natural numbers. -/
lemma eventually_mem_closure_of_gcd_one {X : Finset ℕ} (hg : X.gcd id = 1)
    (hpos : ∃ m ∈ X, 0 < m) :
    ∃ F : ℕ, ∀ z : ℕ, F ≤ z → z ∈ AddSubmonoid.closure (X : Set ℕ) := by
  obtain ⟨m, hmX, hmpos⟩ := hpos
  obtain ⟨c, hc⟩ := exists_int_linear_comb_gcd X
  rw [hg, Nat.cast_one] at hc
  let cp : ℕ → ℕ := fun x => (c x).toNat
  let cm : ℕ → ℕ := fun x => (-c x).toNat
  have hsplit : ∀ x : ℕ, c x = (cp x : ℤ) - (cm x : ℤ) := fun x => by
    simp only [cp, cm]; omega
  let A := m + ∑ x ∈ X, cm x * x
  let B := m + ∑ x ∈ X, cp x * x
  have hAB : A + 1 = B := by
    have h1 : (∑ x ∈ X, (cp x : ℤ) * (x : ℤ)) - (∑ x ∈ X, (cm x : ℤ) * (x : ℤ)) = 1 := by
      rw [← Finset.sum_sub_distrib]
      calc ∑ x ∈ X, ((cp x : ℤ) * (x : ℤ) - (cm x : ℤ) * (x : ℤ))
          = ∑ x ∈ X, c x * (x : ℤ) := Finset.sum_congr rfl fun x _ => by rw [hsplit x]; ring
        _ = 1 := hc
    have h2 : (B : ℤ) = (A : ℤ) + 1 := by
      simp only [A, B, Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
      linarith
    omega
  have hApos : 0 < A := by omega
  have hA_mem : A ∈ AddSubmonoid.closure (X : Set ℕ) :=
    AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure hmX) (sum_mul_mem_closure cm)
  have hB_mem : B ∈ AddSubmonoid.closure (X : Set ℕ) :=
    AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure hmX) (sum_mul_mem_closure cp)
  refine ⟨A * A, fun z hz => ?_⟩
  let q := z / A
  let r := z % A
  have hrlt : r < A := Nat.mod_lt z hApos
  have hqge : A ≤ q := (Nat.le_div_iff_mul_le hApos).mpr hz
  have hz_eq : z = (q - r) * A + r * B := by
    have hdiv : A * q + r = z := Nat.div_add_mod z A
    have hsub : (q - r) * A + r * A = q * A := by
      rw [← add_mul, Nat.sub_add_cancel (le_trans (le_of_lt hrlt) hqge)]
    calc z = A * q + r := hdiv.symm
      _ = q * A + r := by rw [mul_comm]
      _ = (q - r) * A + r * A + r := by rw [← hsub]
      _ = (q - r) * A + r * (A + 1) := by ring
      _ = (q - r) * A + r * B := by rw [hAB]
  rw [hz_eq]
  exact AddSubmonoid.add_mem _
    (by rw [← smul_eq_mul]; exact nsmul_mem hA_mem _)
    (by rw [← smul_eq_mul]; exact nsmul_mem hB_mem _)

lemma mem_closure_iff_exists_nsmul {X : Finset ℕ} (_h0 : 0 ∈ X) (s : ℕ) :
    s ∈ AddSubmonoid.closure (X : Set ℕ) ↔ ∃ k : ℕ, s ∈ k • X := by
  constructor
  · intro hs
    induction hs using AddSubmonoid.closure_induction with
    | mem x hx => exact ⟨1, by simpa using hx⟩
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨k1, hk1⟩ := ihx
      obtain ⟨k2, hk2⟩ := ihy
      exact ⟨k1 + k2, by rw [add_nsmul]; exact Finset.add_mem_add hk1 hk2⟩
  · rintro ⟨k, hk⟩
    induction k generalizing s with
    | zero =>
      rw [zero_nsmul, mem_zero_iff] at hk
      subst hk; exact AddSubmonoid.zero_mem _
    | succ k ih =>
      rw [succ_nsmul, Finset.mem_add] at hk
      obtain ⟨a, ha, b, hb, rfl⟩ := hk
      exact AddSubmonoid.add_mem _ (ih a ha) (AddSubmonoid.subset_closure hb)

lemma exists_nsmul_bound_closure {X : Finset ℕ} (h0 : 0 ∈ X) (B : ℕ) :
    ∃ K : ℕ, ∀ s < B, s ∈ AddSubmonoid.closure (X : Set ℕ) → s ∈ K • X := by
  induction B with
  | zero => exact ⟨0, fun s hs => by omega⟩
  | succ B ih =>
    obtain ⟨K, hK⟩ := ih
    by_cases hB : B ∈ AddSubmonoid.closure (X : Set ℕ)
    · obtain ⟨kB, hkB⟩ := (mem_closure_iff_exists_nsmul h0 B).mp hB
      refine ⟨max K kB, fun s hs hsC => ?_⟩
      by_cases hlt : s < B
      · exact nsmul_subset_nsmul h0 (le_max_left K kB) (hK s hlt hsC)
      · obtain rfl : s = B := by omega
        exact nsmul_subset_nsmul h0 (le_max_right K kB) hkB
    · refine ⟨K, fun s hs hsC => ?_⟩
      have hlt : s < B := by
        by_contra h; exact hB (by rwa [show B = s by omega])
      exact hK s hlt hsC

lemma mem_nsmul_le_mul_max {X : Finset ℕ} {M : ℕ} (hM : ∀ x ∈ X, x ≤ M) :
    ∀ n z, z ∈ n • X → z ≤ n * M
  | 0, z, hz => by rw [zero_nsmul, mem_zero_iff] at hz; omega
  | n + 1, z, hz => by
    rw [succ_nsmul, Finset.mem_add] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    have h1 := mem_nsmul_le_mul_max hM n a ha
    have h2 := hM b hb
    rw [Nat.succ_mul]
    omega

lemma mem_nsmul_rev_iff {X : Finset ℕ} {M : ℕ} (hM : ∀ x ∈ X, x ≤ M) (n : ℕ) :
    ∀ w : ℕ, w ∈ n • (X.image (fun x => M - x)) ↔
      ∃ u ∈ n • X, u ≤ n * M ∧ w = n * M - u := by
  induction n with
  | zero =>
    intro w
    simp
  | succ n ih =>
    intro w
    constructor
    · intro hw
      rw [succ_nsmul, Finset.mem_add] at hw
      obtain ⟨a, ha, b, hb, rfl⟩ := hw
      obtain ⟨u, hu, hu_le, rfl⟩ := (ih a).mp ha
      rw [Finset.mem_image] at hb
      obtain ⟨x, hxX, rfl⟩ := hb
      have hx_le : x ≤ M := hM x hxX
      refine ⟨u + x, ?_, ?_, ?_⟩
      · rw [succ_nsmul]; exact Finset.add_mem_add hu hxX
      · rw [Nat.succ_mul]; omega
      · rw [Nat.succ_mul]; omega
    · rintro ⟨u, hu, hu_le, rfl⟩
      rw [succ_nsmul, Finset.mem_add] at hu
      obtain ⟨a, ha, x, hxX, rfl⟩ := hu
      have ha_le : a ≤ n * M := mem_nsmul_le_mul_max hM n a ha
      have hx_le : x ≤ M := hM x hxX
      have h1 : n * M - a ∈ n • (X.image (fun x => M - x)) :=
        (ih (n * M - a)).mpr ⟨a, ha, ha_le, rfl⟩
      have h2 : M - x ∈ X.image (fun x => M - x) := Finset.mem_image_of_mem _ hxX
      rw [succ_nsmul]
      have heq : (n + 1) * M - (a + x) = (n * M - a) + (M - x) := by rw [Nat.succ_mul]; omega
      rw [heq]
      exact Finset.add_mem_add h1 h2

lemma mul_mem_nsmul_pair {M : ℕ} (q : ℕ) : q * M ∈ q • ({0, M} : Finset ℕ) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [succ_nsmul, Nat.succ_mul]
    exact Finset.add_mem_add ih (by simp)

lemma nsmul_pair_subset_nsmul {X : Finset ℕ} {M : ℕ} (h0 : 0 ∈ X) (hM : M ∈ X) (q : ℕ) :
    q • ({0, M} : Finset ℕ) ⊆ q • X := by
  induction q with
  | zero => exact Finset.Subset.rfl
  | succ q ih =>
    intro z hz
    rw [succ_nsmul, Finset.mem_add] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    rw [succ_nsmul]
    have hbX : b ∈ X := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> assumption
    exact Finset.add_mem_add (ih ha) hbX

/-- Stabilization when `X.gcd id = 1`: there exists `n₀` with `(n₀ + 1) • X = n₀ • X + {0, M}`. -/
lemma exists_stabilize_of_gcd_one {X : Finset ℕ} (h0 : 0 ∈ X) (hne : X ≠ 0)
    (hg : X.gcd id = 1) :
    ∃ n₀ : ℕ, (n₀ + 1) • X = n₀ • X + {0, X.max' ⟨0, h0⟩} := by
  set M := X.max' ⟨0, h0⟩
  have hM_mem : M ∈ X := Finset.max'_mem X ⟨0, h0⟩
  have hM_le : ∀ x ∈ X, x ≤ M := fun x hx => Finset.le_max' X x hx
  have hM_pos : 0 < M := by
    obtain ⟨a, ha, hapos⟩ := exists_pos_of_ne_zero h0 hne
    exact lt_of_lt_of_le hapos (hM_le a ha)
  -- Reversed set `Xrev = {M - x | x ∈ X}` also has `0 ∈ Xrev`, `M ∈ Xrev`, `Xrev.gcd id = 1`.
  let Xrev : Finset ℕ := X.image (fun x => M - x)
  have hrev0 : 0 ∈ Xrev := by
    rw [Finset.mem_image]; exact ⟨M, hM_mem, Nat.sub_self M⟩
  have hrevM : M ∈ Xrev := by
    rw [Finset.mem_image]; exact ⟨0, h0, Nat.sub_zero M⟩
  have hrev_gcd : Xrev.gcd id = 1 := by
    apply Nat.dvd_one.mp
    rw [← hg]
    refine Finset.dvd_gcd fun x hx => ?_
    have hdM : Xrev.gcd id ∣ M := Finset.gcd_dvd hrevM
    have hdMx : Xrev.gcd id ∣ M - x := Finset.gcd_dvd (Finset.mem_image_of_mem _ hx)
    have hxle : x ≤ M := hM_le x hx
    have hsub : M - (M - x) = x := Nat.sub_sub_self hxle
    rw [← hsub]
    exact Nat.dvd_sub hdM hdMx
  obtain ⟨F, hF⟩ := eventually_mem_closure_of_gcd_one hg ⟨M, hM_mem, hM_pos⟩
  obtain ⟨K1, hK1⟩ := exists_nsmul_bound_closure h0 (F + M)
  let F' := F + K1 * M
  obtain ⟨K2, hK2⟩ := exists_nsmul_bound_closure hrev0 (F' + M)
  let n₀ := max (K1 + K2 + 1) (F + F' + 1)
  refine ⟨n₀, Finset.Subset.antisymm ?_ ?_⟩
  · intro z hz
    have hz_le : z ≤ (n₀ + 1) * M := mem_nsmul_le_mul_max hM_le (n₀ + 1) z hz
    by_cases h1 : z < F
    · have hzC : z ∈ AddSubmonoid.closure (X : Set ℕ) :=
        (mem_closure_iff_exists_nsmul h0 z).mpr ⟨n₀ + 1, hz⟩
      have hzK1 : z ∈ K1 • X := hK1 z (by omega) hzC
      have hzn0 : z ∈ n₀ • X := nsmul_subset_nsmul h0 (by omega) hzK1
      simpa using Finset.add_mem_add hzn0 (by simp : (0 : ℕ) ∈ ({0, M} : Finset ℕ))
    · by_cases h2 : z ≤ n₀ * M - F'
      · let q := (z - F) / M
        let r := F + (z - F) % M
        have hr_ge : F ≤ r := by omega
        have hr_lt : r < F + M := by
          have := Nat.mod_lt (z - F) hM_pos; omega
        have hr_mem : r ∈ K1 • X := hK1 r hr_lt (hF r hr_ge)
        have hz_eq : r + q * M = z := by
          have hdiv : M * q + (z - F) % M = z - F := Nat.div_add_mod (z - F) M
          have : q * M + (z - F) % M = z - F := by rw [mul_comm]; exact hdiv
          omega
        have hqK1 : K1 + q ≤ n₀ := by
          have hqM : q * M ≤ n₀ * M - F' - F := by omega
          have h1' : (K1 + q) * M ≤ n₀ * M := by
            rw [add_mul]
            have : F' + F ≤ n₀ * M := by
              have : F + F' + 1 ≤ n₀ := le_max_right _ _
              nlinarith
            omega
          exact Nat.le_of_mul_le_mul_right h1' hM_pos
        have hq_mem : q * M ∈ q • X :=
          nsmul_pair_subset_nsmul h0 hM_mem q (mul_mem_nsmul_pair q)
        have hz_in : z ∈ (K1 + q) • X := by
          rw [← hz_eq, add_nsmul]
          exact Finset.add_mem_add hr_mem hq_mem
        have hzn0 : z ∈ n₀ • X := nsmul_subset_nsmul h0 hqK1 hz_in
        simpa using Finset.add_mem_add hzn0 (by simp : (0 : ℕ) ∈ ({0, M} : Finset ℕ))
      · -- Case 3: `z > n₀ * M - F'`, so `w = (n₀ + 1) * M - z < F' + M`.
        let w := (n₀ + 1) * M - z
        have hw_mem : w ∈ (n₀ + 1) • Xrev :=
          (mem_nsmul_rev_iff hM_le (n₀ + 1) w).mpr ⟨z, hz, hz_le, rfl⟩
        have hw_C : w ∈ AddSubmonoid.closure (Xrev : Set ℕ) :=
          (mem_closure_iff_exists_nsmul hrev0 w).mpr ⟨n₀ + 1, hw_mem⟩
        have hw_lt : w < F' + M := by
          have hbig : F' ≤ n₀ * M := by
            have : F + F' + 1 ≤ n₀ := le_max_right _ _
            nlinarith
          have : (n₀ + 1) * M = n₀ * M + M := by rw [Nat.succ_mul]
          omega
        have hw_K2 : w ∈ K2 • Xrev := hK2 w hw_lt hw_C
        have hw_n0 : w ∈ n₀ • Xrev := nsmul_subset_nsmul hrev0 (by omega) hw_K2
        obtain ⟨u, hu, hu_le, hwu⟩ := (mem_nsmul_rev_iff hM_le n₀ w).mp hw_n0
        have hzu : z = u + M := by
          have : (n₀ + 1) * M = n₀ * M + M := by rw [Nat.succ_mul]
          omega
        rw [hzu]
        exact Finset.add_mem_add hu (by simp)
  · intro z hz
    rw [succ_nsmul]
    rw [Finset.mem_add] at hz
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    have hbX : b ∈ X := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb
      rcases hb with rfl | rfl <;> assumption
    exact Finset.add_mem_add ha hbX

lemma image_mul_nsmul (Y : Finset ℕ) (g : ℕ) :
    ∀ n : ℕ, (n • Y).image (· * g) = n • (Y.image (· * g))
  | 0 => by simp [Finset.singleton_zero]
  | n + 1 => by
    rw [succ_nsmul, succ_nsmul, ← image_mul_nsmul Y g n]
    ext z
    simp only [Finset.mem_image, Finset.mem_add]
    constructor
    · rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, rfl⟩
      exact ⟨a * g, ⟨a, ha, rfl⟩, b * g, ⟨b, hb, rfl⟩, by ring⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, ⟨a, ha, b, hb, rfl⟩, by ring⟩

/-- General stabilization for arbitrary `X` with `0 ∈ X` and `X ≠ 0`:
there exists `n₀` with `(n₀ + 1) • X = n₀ • X + {0, X.max'}`. -/
lemma exists_stabilize {X : Finset ℕ} (h0 : 0 ∈ X) (hne : X ≠ 0) :
    ∃ n₀ : ℕ, (n₀ + 1) • X = n₀ • X + {0, X.max' ⟨0, h0⟩} := by
  let g := X.gcd id
  have hg_pos : 0 < g := by
    obtain ⟨a, ha, hapos⟩ := exists_pos_of_ne_zero h0 hne
    by_contra h
    have hg0 : g = 0 := by omega
    have hda : g ∣ a := Finset.gcd_dvd ha
    rw [hg0, zero_dvd_iff] at hda
    omega
  let Y : Finset ℕ := X.image (· / g)
  have hY0 : 0 ∈ Y := by
    rw [Finset.mem_image]; exact ⟨0, h0, Nat.zero_div g⟩
  have hX_eq : Y.image (· * g) = X := by
    ext x
    simp only [Y, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      have hd : g ∣ a := Finset.gcd_dvd ha
      rwa [Nat.div_mul_cancel hd]
    · intro hx
      have hd : g ∣ x := Finset.gcd_dvd hx
      exact ⟨x / g, ⟨x, hx, rfl⟩, Nat.div_mul_cancel hd⟩
  have hYne : Y ≠ 0 := by
    intro hY
    apply hne
    rw [← hX_eq, hY]
    simp [Finset.singleton_zero]
  have hYgcd : Y.gcd id = 1 := by
    apply Nat.dvd_one.mp
    have hmul : g * Y.gcd id ∣ g := by
      refine Finset.dvd_gcd fun x hx => ?_
      have hd1 : g ∣ x := Finset.gcd_dvd hx
      have hd2 : Y.gcd id ∣ x / g := Finset.gcd_dvd (Finset.mem_image_of_mem _ hx)
      have := Nat.mul_dvd_mul_left g hd2
      rwa [Nat.mul_div_cancel' hd1] at this
    exact (Nat.mul_dvd_mul_iff_left hg_pos).mp (by simpa using hmul)
  obtain ⟨n₀, hn₀⟩ := exists_stabilize_of_gcd_one hY0 hYne hYgcd
  refine ⟨n₀, ?_⟩
  have hmax_eq : Y.max' ⟨0, hY0⟩ * g = X.max' ⟨0, h0⟩ := by
    apply le_antisymm
    · have hm : Y.max' ⟨0, hY0⟩ * g ∈ X := by
        rw [← hX_eq]; exact Finset.mem_image_of_mem _ (Finset.max'_mem Y ⟨0, hY0⟩)
      exact Finset.le_max' X _ hm
    · have hm : X.max' ⟨0, h0⟩ / g ∈ Y :=
        Finset.mem_image_of_mem _ (Finset.max'_mem X ⟨0, h0⟩)
      have hle : X.max' ⟨0, h0⟩ / g ≤ Y.max' ⟨0, hY0⟩ := Finset.le_max' Y _ hm
      have hd : g ∣ X.max' ⟨0, h0⟩ := Finset.gcd_dvd (Finset.max'_mem X ⟨0, h0⟩)
      calc X.max' ⟨0, h0⟩ = X.max' ⟨0, h0⟩ / g * g := (Nat.div_mul_cancel hd).symm
        _ ≤ Y.max' ⟨0, hY0⟩ * g := Nat.mul_le_mul_right g hle
  have h := congrArg (fun S : Finset ℕ => S.image (· * g)) hn₀
  rw [image_mul_nsmul, hX_eq] at h
  rw [h]
  ext z
  simp only [Finset.mem_image, Finset.mem_add, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨w, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    refine ⟨a * g, ?_, b * g, ?_, by ring⟩
    · rw [← hX_eq, ← image_mul_nsmul]; exact Finset.mem_image_of_mem _ ha
    · rcases hb with rfl | rfl
      · left; simp
      · right; exact hmax_eq
  · rintro ⟨u, hu, v, hv, rfl⟩
    rw [← hX_eq, ← image_mul_nsmul, Finset.mem_image] at hu
    obtain ⟨a, ha, rfl⟩ := hu
    rcases hv with rfl | rfl
    · exact ⟨a + 0, ⟨a, ha, 0, Or.inl rfl, rfl⟩, by ring⟩
    · exact ⟨a + Y.max' ⟨0, hY0⟩, ⟨a, ha, Y.max' ⟨0, hY0⟩, Or.inr rfl, rfl⟩, by
        rw [add_mul, hmax_eq]⟩

lemma nsmul_add_eq_of_stabilize {X : Finset ℕ} {M n₀ : ℕ}
    (hstab : (n₀ + 1) • X = n₀ • X + {0, M}) :
    ∀ m : ℕ, (n₀ + m) • X = n₀ • X + m • ({0, M} : Finset ℕ)
  | 0 => by simp
  | m + 1 => by
    rw [← add_assoc, succ_nsmul, nsmul_add_eq_of_stabilize hstab m,
        add_right_comm, ← succ_nsmul, hstab, add_assoc, ← succ_nsmul']

/-! ### Part 3: Multiple factorization lengths of `m • {0, M}` and main proof -/

lemma pair_add_double (M : ℕ) :
    ({0, M} : Finset ℕ) + ({0, 2 * M} : Finset ℕ) = 3 • ({0, M} : Finset ℕ) := by
  have h3 : (3 : ℕ) • ({0, M} : Finset ℕ) = {0, M} + ({0, M} + {0, M}) := by
    rw [show (3 : ℕ) = 2 + 1 by rfl, succ_nsmul, show (2 : ℕ) = 1 + 1 by rfl,
        succ_nsmul, one_nsmul, add_comm]
  rw [h3]
  ext z
  simp only [Finset.mem_add, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha | ha, b, hb | hb, rfl⟩
    · exact ⟨0, Or.inl rfl, 0, ⟨0, Or.inl rfl, 0, Or.inl rfl, rfl⟩, by omega⟩
    · exact ⟨0, Or.inl rfl, 2 * M, ⟨M, Or.inr rfl, M, Or.inr rfl, by omega⟩, by omega⟩
    · exact ⟨M, Or.inr rfl, 0, ⟨0, Or.inl rfl, 0, Or.inl rfl, rfl⟩, by omega⟩
    · exact ⟨M, Or.inr rfl, 2 * M, ⟨M, Or.inr rfl, M, Or.inr rfl, by omega⟩, by omega⟩
  · rintro ⟨a, ha | ha, _, ⟨b, hb | hb, c, hc | hc, rfl⟩, rfl⟩
    · exact ⟨0, Or.inl rfl, 0, Or.inl rfl, by omega⟩
    · exact ⟨M, Or.inr rfl, 0, Or.inl rfl, by omega⟩
    · exact ⟨M, Or.inr rfl, 0, Or.inl rfl, by omega⟩
    · exact ⟨0, Or.inl rfl, 2 * M, Or.inr rfl, by omega⟩
    · exact ⟨M, Or.inr rfl, 0, Or.inl rfl, by omega⟩
    · exact ⟨0, Or.inl rfl, 2 * M, Or.inr rfl, by omega⟩
    · exact ⟨0, Or.inl rfl, 2 * M, Or.inr rfl, by omega⟩
    · exact ⟨M, Or.inr rfl, 2 * M, Or.inr rfl, by omega⟩

lemma pair_trade (M : ℕ) : ∀ j m : ℕ, 3 * j ≤ m →
    j • ({0, 2 * M} : Finset ℕ) + (m - 2 * j) • ({0, M} : Finset ℕ) = m • ({0, M} : Finset ℕ) := by
  intro j
  induction j with
  | zero => intro m _; simp
  | succ j ih =>
    intro m hm
    have hsplit : m - 2 * (j + 1) = (m - 3) - 2 * j + 1 := by omega
    rw [succ_nsmul, hsplit, succ_nsmul]
    calc j • {0, 2 * M} + {0, 2 * M} + ((m - 3 - 2 * j) • {0, M} + {0, M})
        = (j • {0, 2 * M} + (m - 3 - 2 * j) • {0, M}) + ({0, M} + {0, 2 * M}) := by abel
      _ = (m - 3) • {0, M} + 3 • {0, M} := by rw [ih (m - 3) (by omega), pair_add_double]
      _ = m • {0, M} := by rw [← add_nsmul, Nat.sub_add_cancel (by omega)]

lemma sum_replicate_eq_nsmul (A : Finset ℕ) (k : ℕ) :
    (List.replicate k A).sum = k • A := by
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ, List.sum_cons, ih, succ_nsmul, add_comm]

theorem main_proof : ∀ X : Finset ℕ, 0 ∈ X → X ≠ 0 →
    ∀ K : ℕ, ∃ N : ℕ, ∀ n ≥ N, K ≤ Set.ncard {k | HasLength (n • X) k} := by
  intro X h0 hne K
  obtain ⟨n₀, hstab⟩ := exists_stabilize h0 hne
  set M := X.max' ⟨0, h0⟩
  have hM_pos : 0 < M := by
    obtain ⟨a, ha, hapos⟩ := exists_pos_of_ne_zero h0 hne
    exact lt_of_lt_of_le hapos (Finset.le_max' X a ha)
  obtain ⟨L₀, hL₀_at, hL₀_sum⟩ := exists_atom_factorization (n₀ • X) (zero_mem_nsmul h0 n₀)
  refine ⟨n₀ + 3 * K, fun n hn => ?_⟩
  let m := n - n₀
  have hnm : n = n₀ + m := by omega
  have hm3K : 3 * K ≤ m := by omega
  have hfin : {k | HasLength (n • X) k}.Finite := by
    have hne_n : (n • X).Nonempty := ⟨0, zero_mem_nsmul h0 n⟩
    refine (Set.finite_Iic ((n • X).max' hne_n)).subset ?_
    rintro k ⟨L, rfl, hLat, hLsum⟩
    have hle := length_le_max'_of_atom_factorization hLat (hLsum.symm ▸ hne_n)
    simpa [hLsum] using hle
  -- Construct `K` distinct lengths `L₀.length + m - j` for `j ∈ Finset.range K`.
  let f : ℕ → ℕ := fun j => L₀.length + m - j
  have hf_mem : ∀ j ∈ Finset.range K, f j ∈ {k | HasLength (n • X) k} := by
    intro j hj
    have hjK : j < K := Finset.mem_range.mp hj
    have hj3 : 3 * j ≤ m := by omega
    let L := L₀ ++ List.replicate j ({0, 2 * M} : Finset ℕ) ++
      List.replicate (m - 2 * j) ({0, M} : Finset ℕ)
    refine ⟨L, ?_, ?_, ?_⟩
    · simp only [L, List.length_append, List.length_replicate, f]
      omega
    · intro B hB
      simp only [L, List.mem_append, List.mem_replicate] at hB
      rcases hB with (hB | ⟨_, rfl⟩) | ⟨_, rfl⟩
      · exact hL₀_at B hB
      · exact isAtom_pair (by omega : 0 < 2 * M)
      · exact isAtom_pair hM_pos
    · simp only [L, List.sum_append, sum_replicate_eq_nsmul, hL₀_sum]
      rw [add_assoc, pair_trade M j m hj3, ← nsmul_add_eq_of_stabilize hstab m, ← hnm]
  have hf_inj : Set.InjOn f (Finset.range K : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ heq
    have h1 : j₁ < K := Finset.mem_range.mp hj₁
    have h2 : j₂ < K := Finset.mem_range.mp hj₂
    simp only [f] at heq
    omega
  have hsub : ((Finset.range K).image f : Set ℕ) ⊆ {k | HasLength (n • X) k} := by
    intro k hk
    rw [Finset.coe_image, Set.mem_image] at hk
    obtain ⟨j, hj, rfl⟩ := hk
    exact hf_mem j hj
  calc K = (Finset.range K).card := (Finset.card_range K).symm
    _ = ((Finset.range K).image f).card := (Finset.card_image_of_injOn hf_inj).symm
    _ = Set.ncard (((Finset.range K).image f : Finset ℕ) : Set ℕ) := (Set.ncard_coe_finset _).symm
    _ ≤ Set.ncard {k | HasLength (n • X) k} := Set.ncard_le_ncard hsub hfin

end Mo269229

theorem OMA.solution : type_of% @OMA.S_mo_269229.main :=
  Mo269229.main_proof
