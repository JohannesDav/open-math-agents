import Mathlib
import OMAStatements.S_mo_344592

namespace Mo344592

universe u

/-- Iterate a ring endomorphism `n` times as a ring homomorphism. -/
def iterRingHom {S : Type*} [CommRing S] (g : S →+* S) : ℕ → (S →+* S)
  | 0 => RingHom.id S
  | n + 1 => g.comp (iterRingHom g n)

lemma iterRingHom_surjective {S : Type*} [CommRing S] {g : S →+* S}
    (hg : Function.Surjective g) : ∀ n, Function.Surjective (iterRingHom g n)
  | 0 => Function.surjective_id
  | n + 1 => hg.comp (iterRingHom_surjective hg n)

/-- Hopfian property: every surjective endomorphism of a Noetherian commutative ring is injective. -/
lemma hopfian_of_isNoetherianRing {S : Type*} [CommRing S] [IsNoetherianRing S]
    {g : S →+* S} (hg : Function.Surjective g) : Function.Injective g := by
  let K : ℕ →o Ideal S :=
    { toFun := fun n => RingHom.ker (iterRingHom g n)
      monotone' := by
        intro m n hmn
        induction hmn with
        | refl => exact le_rfl
        | @step k _ ih =>
          intro x hx
          have hx' : iterRingHom g k x = 0 := ih hx
          change g (iterRingHom g k x) = 0
          rw [hx', map_zero] }
  obtain ⟨n, hn⟩ := monotone_stabilizes_iff_noetherian.mpr ‹IsNoetherianRing S› K
  have hstab : K (n + 1) = K n := (hn (n + 1) (Nat.le_succ n)).symm
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, hy⟩ := iterRingHom_surjective hg n x
  have hy1 : y ∈ K (n + 1) := by
    change g (iterRingHom g n y) = 0
    rw [hy, hx]
  rw [hstab] at hy1
  exact hy.symm.trans hy1

/-- Binomial bound for powers of a sum of two ideals: `(I ⊔ J) ^ (m + k) ≤ I ^ m ⊔ J ^ k`. -/
lemma sup_pow_add_le {R : Type*} [CommRing R] (I J : Ideal R) (m k : ℕ) :
    (I ⊔ J) ^ (m + k) ≤ I ^ m ⊔ J ^ k := by
  suffices ∀ s m k : ℕ, m + k = s → (I ⊔ J) ^ s ≤ I ^ m ⊔ J ^ k from this (m + k) m k rfl
  intro s
  induction s with
  | zero =>
    intro m k h
    obtain rfl : m = 0 := by omega
    obtain rfl : k = 0 := by omega
    simp
  | succ s ih =>
    intro m k h
    cases m with
    | zero =>
      obtain rfl : k = s + 1 := by omega
      simp
    | succ m =>
      cases k with
      | zero =>
        obtain rfl : m = s := by omega
        simp
      | succ k =>
        rw [pow_succ, Ideal.mul_sup]
        refine sup_le ?_ ?_
        · calc (I ⊔ J) ^ s * I
              ≤ (I ^ m ⊔ J ^ (k + 1)) * I := Ideal.mul_mono_left (ih m (k + 1) (by omega))
            _ = I ^ m * I ⊔ J ^ (k + 1) * I := Ideal.sup_mul _ _ _
            _ ≤ I ^ (m + 1) ⊔ J ^ (k + 1) := by
              rw [pow_succ]
              exact sup_le_sup le_rfl Ideal.mul_le_left
        · calc (I ⊔ J) ^ s * J
              ≤ (I ^ (m + 1) ⊔ J ^ k) * J := Ideal.mul_mono_left (ih (m + 1) k (by omega))
            _ = I ^ (m + 1) * J ⊔ J ^ k * J := Ideal.sup_mul _ _ _
            _ ≤ I ^ (m + 1) ⊔ J ^ (k + 1) := by
              rw [pow_succ]
              exact sup_le_sup Ideal.mul_le_left le_rfl

/-- Quotients of a `J`-adically complete Noetherian ring are `J`-adically Hausdorff. -/
lemma isHausdorff_quotient_of_isAdicComplete {R : Type*} [CommRing R] [IsNoetherianRing R]
    (J K : Ideal R) [IsAdicComplete J R] : IsHausdorff J (R ⧸ K) := by
  have : Module.Finite R (R ⧸ K) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ R K).toLinearMap Ideal.Quotient.mk_surjective
  exact IsHausdorff.of_le_jacobson J (R ⧸ K) (IsAdicComplete.le_jacobson_bot J)

/-- Quotients of a `J`-adically precomplete ring are `J`-adically precomplete. -/
lemma isPrecomplete_quotient_of_isPrecomplete {R : Type*} [CommRing R]
    (J K : Ideal R) [IsPrecomplete J R] : IsPrecomplete J (R ⧸ K) where
  prec' f hf := by
    have hstep : ∀ n : ℕ, ∃ d : R, d ∈ J ^ n ∧
        Ideal.Quotient.mk K d = f (n + 1) - f n := by
      intro n
      have hdiff : f (n + 1) - f n ∈ (J ^ n • ⊤ : Submodule R (R ⧸ K)) := by
        have h := hf (Nat.le_succ n)
        rw [SModEq.sub_mem] at h
        have := (J ^ n • ⊤ : Submodule R (R ⧸ K)).neg_mem h
        simpa using this
      have hmem : ∀ x ∈ (J ^ n • ⊤ : Submodule R (R ⧸ K)),
          ∃ d ∈ J ^ n, Ideal.Quotient.mk K d = x := by
        intro x hx
        refine Submodule.smul_induction_on hx ?_ ?_
        · intro a ha y _
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
          exact ⟨a * r, Ideal.mul_mem_right r _ ha, by simp [Algebra.smul_def]⟩
        · rintro x₁ x₂ ⟨d₁, hd₁, rfl⟩ ⟨d₂, hd₂, rfl⟩
          exact ⟨d₁ + d₂, Ideal.add_mem _ hd₁ hd₂, by simp⟩
      exact hmem _ hdiff
    choose d hd_mem hd_eq using hstep
    obtain ⟨r0, hr0⟩ := Ideal.Quotient.mk_surjective (f 0)
    let r : ℕ → R := fun n => r0 + ∑ i ∈ Finset.range n, d i
    have hr_mk : ∀ n, Ideal.Quotient.mk K (r n) = f n := by
      intro n
      induction n with
      | zero => simp [r, hr0]
      | succ n ih =>
        simp only [r, Finset.sum_range_succ, ← add_assoc, map_add, ih, hd_eq]
        abel
    have hr_cauchy : ∀ {m n}, m ≤ n → r m ≡ r n [SMOD (J ^ m • ⊤ : Submodule R R)] := by
      intro m n hmn
      rw [SModEq.sub_mem]
      have hsub : r m - r n = -(∑ i ∈ Finset.Ico m n, d i) := by
        simp only [r]
        have hsplit : ∑ i ∈ Finset.range n, d i =
            ∑ i ∈ Finset.range m, d i + ∑ i ∈ Finset.Ico m n, d i := by
          rw [← Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
            simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega)]
          congr 1; ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        rw [hsplit]; ring
      rw [hsub, smul_eq_mul, Ideal.mul_top]
      refine Submodule.neg_mem _ (Ideal.sum_mem _ fun i hi => ?_)
      have him : m ≤ i := (Finset.mem_Ico.mp hi).1
      exact Ideal.pow_le_pow_right him (hd_mem i)
    obtain ⟨L, hL⟩ := IsPrecomplete.prec ‹IsPrecomplete J R› hr_cauchy
    refine ⟨Ideal.Quotient.mk K L, fun n => ?_⟩
    have hn := hL n
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at hn
    rw [SModEq.sub_mem, ← hr_mk n, ← map_sub]
    have hsmul : Ideal.Quotient.mk K (r n - L) = (r n - L) • (1 : R ⧸ K) := by
      simp [Algebra.smul_def]
    rw [hsmul]
    exact Submodule.smul_mem_smul hn trivial

/-- If `R` is Noetherian and `J`-adically complete and `I ≤ J`, then `R` is `I`-adically complete. -/
lemma isAdicComplete_of_le {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I J : Ideal R} (hIJ : I ≤ J) [IsAdicComplete J R] : IsAdicComplete I R where
  toIsHausdorff := IsHausdorff.of_le_jacobson I R (hIJ.trans (IsAdicComplete.le_jacobson_bot J))
  prec' f hf := by
    have hfJ : ∀ {m n}, m ≤ n → f m ≡ f n [SMOD (J ^ m • ⊤ : Submodule R R)] := by
      intro m n hmn
      have h := hf hmn
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h ⊢
      exact Ideal.pow_right_mono hIJ m h
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete J R) hfJ
    refine ⟨L, fun m => ?_⟩
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have := isHausdorff_quotient_of_isAdicComplete J (I ^ m)
    refine IsHausdorff.haus this _ fun k => ?_
    rw [SModEq.zero]
    let N := max m k
    have h1 : f m - f N ∈ I ^ m := by
      have h := hf (le_max_left m k)
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
      exact h
    have h2 : f N - L ∈ J ^ k := by
      have h := hL N
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
      exact Ideal.pow_le_pow_right (le_max_right m k) h
    have heq : Ideal.Quotient.mk (I ^ m) (f m - L) = Ideal.Quotient.mk (I ^ m) (f N - L) := by
      rw [show f m - L = (f m - f N) + (f N - L) by ring, map_add,
        Ideal.Quotient.eq_zero_iff_mem.mpr h1, zero_add]
    rw [heq, show Ideal.Quotient.mk (I ^ m) (f N - L) = (f N - L) • (1 : R ⧸ I ^ m) by
      simp [Algebra.smul_def]]
    exact Submodule.smul_mem_smul h2 trivial

/-- Helper: membership in `J ^ k • ⊤` in `R ⧸ I ^ m` from membership in `I ^ m ⊔ J ^ k`. -/
lemma mk_mem_pow_smul_of_mem_sup {R : Type*} [CommRing R] (I J : Ideal R) (m k : ℕ)
    {r : R} (hr : r ∈ I ^ m ⊔ J ^ k) :
    Ideal.Quotient.mk (I ^ m) r ∈ (J ^ k • ⊤ : Submodule R (R ⧸ I ^ m)) := by
  rw [Submodule.mem_sup] at hr
  obtain ⟨a, ha, b, hb, rfl⟩ := hr
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ha, zero_add,
    show Ideal.Quotient.mk (I ^ m) b = b • (1 : R ⧸ I ^ m) by simp [Algebra.smul_def]]
  exact Submodule.smul_mem_smul hb trivial

/-- Compatibility of `AdicCompletion.evalₐ` with `Ideal.Quotient.factor`. -/
lemma factor_evalₐ {R : Type*} [CommRing R] (I : Ideal R) {m n : ℕ} (hmn : m ≤ n)
    (x : AdicCompletion I R) :
    Ideal.Quotient.factor (Ideal.pow_le_pow_right hmn) (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  have hle : ∀ k, (I ^ k • (⊤ : Submodule R R)) ≤ I ^ k := fun k => by
    rw [smul_eq_mul, Ideal.mul_top]
  rw [← AdicCompletion.factor_eval_eq_evalₐ I x (hle n),
      ← AdicCompletion.factor_eval_eq_evalₐ I x (hle m)]
  have hc : AdicCompletion.transitionMap I R hmn (AdicCompletion.eval I R n x) =
      AdicCompletion.eval I R m x := x.property hmn
  rw [← hc]
  obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (AdicCompletion.eval I R n x)
  rw [← hr]
  rfl

/-- If `R` is Noetherian and `J`-adically complete, then the canonical `R`-algebra map
`AdicCompletion I R →ₐ[R] AdicCompletion (I ⊔ J) R` is bijective. -/
noncomputable def adicCompletionEquivSup {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I J : Ideal R) [IsAdicComplete J R] :
    AdicCompletion I R ≃ₐ[R] AdicCompletion (I ⊔ J) R := by
  let fwd : AdicCompletion I R →ₐ[R] AdicCompletion (I ⊔ J) R :=
    AdicCompletion.liftAlgHom (I ⊔ J)
      (fun n => (Ideal.Quotient.factorₐ R (Ideal.pow_right_mono (le_sup_left : I ≤ I ⊔ J) n)).comp
        (AdicCompletion.evalₐ I n))
      (fun {m n} hmn => by
        ext x
        simp only [AlgHom.comp_apply, Ideal.Quotient.factorₐ_apply]
        rw [← factor_evalₐ I hmn x]
        obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
        rw [← hr]
        rfl)
  have hfwd_val : ∀ (x : AdicCompletion I R) (n : ℕ),
      AdicCompletion.evalₐ (I ⊔ J) n (fwd x) =
        Ideal.Quotient.factor (Ideal.pow_right_mono (le_sup_left : I ≤ I ⊔ J) n)
          (AdicCompletion.evalₐ I n x) := fun x n => by
    simp [fwd]
  have hbij : Function.Bijective fwd := by
    constructor
    · -- Injective
      rw [injective_iff_map_eq_zero]
      intro x hx
      refine AdicCompletion.ext_evalₐ fun m => ?_
      rw [map_zero]
      have hH := isHausdorff_quotient_of_isAdicComplete J (I ^ m)
      refine IsHausdorff.haus hH _ fun k => ?_
      rw [SModEq.zero]
      obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I (m + k) x)
      have hmk_m : AdicCompletion.evalₐ I m x = Ideal.Quotient.mk (I ^ m) r := by
        rw [← factor_evalₐ I (Nat.le_add_right m k) x, ← hr]; rfl
      have hzero : Ideal.Quotient.mk ((I ⊔ J) ^ (m + k)) r = 0 := by
        have h1 := congrArg (AdicCompletion.evalₐ (I ⊔ J) (m + k)) hx
        rw [map_zero, hfwd_val, ← hr] at h1
        exact h1
      rw [Ideal.Quotient.eq_zero_iff_mem] at hzero
      rw [hmk_m]
      exact mk_mem_pow_smul_of_mem_sup I J m k (sup_pow_add_le I J m k hzero)
    · -- Surjective
      intro y
      have hlift : ∀ n : ℕ, ∃ r : R, Ideal.Quotient.mk ((I ⊔ J) ^ n) r = AdicCompletion.evalₐ (I ⊔ J) n y :=
        fun n => Ideal.Quotient.mk_surjective _
      choose r hr using hlift
      have hL : ∀ m : ℕ, ∃ L : R ⧸ I ^ m, ∀ k : ℕ,
          Ideal.Quotient.mk (I ^ m) (r (m + k)) ≡ L [SMOD (J ^ k • ⊤ : Submodule R (R ⧸ I ^ m))] := by
        intro m
        have hP := isPrecomplete_quotient_of_isPrecomplete J (I ^ m)
        refine IsPrecomplete.prec hP (f := fun k => Ideal.Quotient.mk (I ^ m) (r (m + k))) ?_
        intro k₁ k₂ hk
        rw [SModEq.sub_mem, ← map_sub]
        have hdiff : r (m + k₁) - r (m + k₂) ∈ (I ⊔ J) ^ (m + k₁) := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hr (m + k₁),
              ← factor_evalₐ (I ⊔ J) (Nat.add_le_add_left hk m) y, ← hr (m + k₂)]
          exact sub_self _
        exact mk_mem_pow_smul_of_mem_sup I J m k₁ (sup_pow_add_le I J m k₁ hdiff)
      choose L hL using hL
      have hcompat : ∀ {m₁ m₂ : ℕ} (h : m₁ ≤ m₂),
          Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (L m₂) = L m₁ := by
        intro m₁ m₂ h
        have hH := isHausdorff_quotient_of_isAdicComplete J (I ^ m₁)
        rw [← sub_eq_zero]
        refine IsHausdorff.haus hH _ fun k => ?_
        rw [SModEq.zero]
        have h1 : Ideal.Quotient.mk (I ^ m₁) (r (m₁ + k)) - L m₁ ∈ (J ^ k • ⊤ : Submodule R (R ⧸ I ^ m₁)) := by
          have := hL m₁ k; rwa [SModEq.sub_mem] at this
        have h2 : Ideal.Quotient.mk (I ^ m₂) (r (m₂ + k)) - L m₂ ∈ (J ^ k • ⊤ : Submodule R (R ⧸ I ^ m₂)) := by
          have := hL m₂ k; rwa [SModEq.sub_mem] at this
        have h2' : Ideal.Quotient.mk (I ^ m₁) (r (m₂ + k)) -
            Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (L m₂) ∈
            (J ^ k • ⊤ : Submodule R (R ⧸ I ^ m₁)) := by
          let φm := (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right h : I ^ m₂ ≤ I ^ m₁)).toLinearMap
          have hmap := Submodule.mem_map_of_mem (f := φm) h2
          have hle : (J ^ k • ⊤ : Submodule R (R ⧸ I ^ m₂)).map φm ≤
              (J ^ k • ⊤ : Submodule R (R ⧸ I ^ m₁)) := by
            rw [Submodule.map_smul'']
            exact Submodule.smul_mono le_rfl le_top
          have hmem := hle hmap
          rw [map_sub] at hmem
          exact hmem
        have h3 : Ideal.Quotient.mk (I ^ m₁) (r (m₂ + k)) - Ideal.Quotient.mk (I ^ m₁) (r (m₁ + k)) ∈
            (J ^ k • ⊤ : Submodule R (R ⧸ I ^ m₁)) := by
          rw [← map_sub]
          have hdiff : r (m₂ + k) - r (m₁ + k) ∈ (I ⊔ J) ^ (m₁ + k) := by
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hr (m₁ + k),
                ← factor_evalₐ (I ⊔ J) (Nat.add_le_add_right h k) y, ← hr (m₂ + k)]
            exact sub_self _
          exact mk_mem_pow_smul_of_mem_sup I J m₁ k (sup_pow_add_le I J m₁ k hdiff)
        have hcomb : Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (L m₂) - L m₁ =
            (Ideal.Quotient.mk (I ^ m₁) (r (m₁ + k)) - L m₁) +
            (Ideal.Quotient.mk (I ^ m₁) (r (m₂ + k)) - Ideal.Quotient.mk (I ^ m₁) (r (m₁ + k))) -
            (Ideal.Quotient.mk (I ^ m₁) (r (m₂ + k)) -
              Ideal.Quotient.factor (Ideal.pow_le_pow_right h) (L m₂)) := by abel
        rw [hcomb]
        exact Submodule.sub_mem _ (Submodule.add_mem _ h1 h3) h2'
      have hle_top : ∀ m, I ^ m ≤ (I ^ m • (⊤ : Submodule R R)) := fun m => by
        rw [smul_eq_mul, Ideal.mul_top]
      let x : AdicCompletion I R :=
        ⟨fun m => Ideal.Quotient.factor (hle_top m) (L m),
         fun {m₁ m₂} h => by
           dsimp only
           rw [← hcompat h]
           obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (L m₂)
           rw [← hs]
           rfl⟩
      have hx_eval : ∀ m, AdicCompletion.evalₐ I m x = L m := by
        intro m
        have hle' : (I ^ m • (⊤ : Submodule R R)) ≤ I ^ m := by rw [smul_eq_mul, Ideal.mul_top]
        rw [← AdicCompletion.factor_eval_eq_evalₐ I x hle']
        obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (L m)
        change Submodule.factor hle' (Ideal.Quotient.factor (hle_top m) (L m)) = L m
        rw [← hs]
        rfl
      refine ⟨x, AdicCompletion.ext_evalₐ fun n => ?_⟩
      rw [hfwd_val, hx_eval]
      obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (L n)
      rw [← hs]
      have hdiff_mod : Ideal.Quotient.mk (I ^ n) (r (n + n)) - Ideal.Quotient.mk (I ^ n) s ∈
          (J ^ n • ⊤ : Submodule R (R ⧸ I ^ n)) := by
        rw [hs]; have := hL n n; rwa [SModEq.sub_mem] at this
      have hzero : Ideal.Quotient.mk ((I ⊔ J) ^ n) (r (n + n) - s) = 0 := by
        let hf := Ideal.Quotient.factorₐ R (Ideal.pow_right_mono (le_sup_left : I ≤ I ⊔ J) n)
        have hmap : hf (Ideal.Quotient.mk (I ^ n) (r (n + n)) - Ideal.Quotient.mk (I ^ n) s) = 0 := by
          refine Submodule.smul_induction_on hdiff_mod ?_ ?_
          · intro a ha z _
            rw [map_smul, Algebra.smul_def]
            have ha' : algebraMap R (R ⧸ (I ⊔ J) ^ n) a = 0 := by
              change Ideal.Quotient.mk ((I ⊔ J) ^ n) a = 0
              rw [Ideal.Quotient.eq_zero_iff_mem]
              exact Ideal.pow_right_mono (le_sup_right : J ≤ I ⊔ J) n ha
            rw [ha', zero_mul]
          · intro z₁ z₂ hz₁ hz₂
            rw [map_add, hz₁, hz₂, add_zero]
        rw [← map_sub] at hmap
        exact hmap
      rw [map_sub, sub_eq_zero] at hzero
      change Ideal.Quotient.mk ((I ⊔ J) ^ n) s = AdicCompletion.evalₐ (I ⊔ J) n y
      rw [← hzero, ← factor_evalₐ (I ⊔ J) (Nat.le_add_right n n) y, ← hr (n + n)]
      rfl
  exact AlgEquiv.ofBijective fwd hbij

/-- If `R` is Noetherian and `J`-adically complete, then `AdicCompletion I R` is
`((I ⊔ J).map (algebraMap R (AdicCompletion I R)))`-adically complete. -/
lemma isAdicComplete_sup_map {R : Type*} [CommRing R] [IsNoetherianRing R]
    (I J : Ideal R) [IsAdicComplete J R] :
    IsAdicComplete ((I ⊔ J).map (algebraMap R (AdicCompletion I R))) (AdicCompletion I R) := by
  have : IsAdicComplete (I ⊔ J) (AdicCompletion (I ⊔ J) R) :=
    AdicCompletion.isAdicComplete (IsNoetherian.noetherian (I ⊔ J))
  have h1 : IsAdicComplete ((I ⊔ J).map (algebraMap R (AdicCompletion (I ⊔ J) R)))
      (AdicCompletion (I ⊔ J) R) :=
    (IsAdicComplete.map_algebraMap_iff (I ⊔ J) (AdicCompletion (I ⊔ J) R)).mpr this
  let e := adicCompletionEquivSup I J
  have hmap : ((I ⊔ J).map (algebraMap R (AdicCompletion (I ⊔ J) R))).map
      (e.symm.toRingEquiv : AdicCompletion (I ⊔ J) R →+* AdicCompletion I R) =
      (I ⊔ J).map (algebraMap R (AdicCompletion I R)) := by
    rw [Ideal.map_map]
    congr 1
    apply RingHom.ext
    intro r
    exact e.symm.commutes r
  rw [← hmap]
  exact (IsAdicComplete.congr_ringEquiv _ e.symm.toRingEquiv).mpr h1

/-- For any ideal `K` with `I ≤ K` in a Noetherian ring `R`,
`R ⧸ K ≃+* AdicCompletion I R ⧸ K.map (algebraMap R (AdicCompletion I R))`. -/
noncomputable def quotientEquivCompletionQuotient {R : Type*} [CommRing R] [IsNoetherianRing R]
    {I K : Ideal R} (hIK : I ≤ K) :
    (R ⧸ K) ≃+* (AdicCompletion I R ⧸ K.map (algebraMap R (AdicCompletion I R))) := by
  let f : R →+* AdicCompletion I R := algebraMap R (AdicCompletion I R)
  let fwd : R ⧸ K →+* AdicCompletion I R ⧸ K.map f :=
    Ideal.Quotient.lift K ((Ideal.Quotient.mk (K.map f)).comp f) fun r hr => by
      simp only [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_map_of_mem f hr
  let evalK : AdicCompletion I R →+* R ⧸ K :=
    (Ideal.Quotient.factor hIK).comp (AdicCompletion.evalOneₐ I).toRingHom
  have hevalK_f : ∀ r : R, evalK (f r) = Ideal.Quotient.mk K r := fun r => by
    simp [evalK, f]
  let bwd : AdicCompletion I R ⧸ K.map f →+* R ⧸ K :=
    Ideal.Quotient.lift (K.map f) evalK fun x hx => by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨r, hr, rfl⟩
        rw [hevalK_f, Ideal.Quotient.eq_zero_iff_mem]
        exact hr
      · simp
      · intro a b _ _ ha hb; rw [map_add, ha, hb, add_zero]
      · intro a b _ hb; rw [smul_eq_mul, map_mul, hb, mul_zero]
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · ext x
    change fwd (bwd (Ideal.Quotient.mk (K.map f) x)) = Ideal.Quotient.mk (K.map f) x
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalOneₐ I x)
    have hx_sub : x - f r ∈ RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom := by
      simp only [RingHom.mem_ker, map_sub, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      change AdicCompletion.evalOneₐ I x - AdicCompletion.evalOneₐ I (f r) = 0
      rw [← hr]
      simp [f]
    have hker : RingHom.ker (AdicCompletion.evalOneₐ I).toRingHom = I.map f :=
      AdicCompletion.ker_evalOneₐ_eq_map (I := I) (IsNoetherian.noetherian I)
    have hx_mem : x - f r ∈ K.map f := by
      rw [hker] at hx_sub
      exact Ideal.map_mono hIK hx_sub
    have hmk_eq : Ideal.Quotient.mk (K.map f) x = Ideal.Quotient.mk (K.map f) (f r) := by
      rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact hx_mem
    rw [hmk_eq]
    simp [fwd, bwd, hevalK_f]
  · ext r
    change bwd (fwd (Ideal.Quotient.mk K r)) = Ideal.Quotient.mk K r
    simp [fwd, bwd, hevalK_f]

/-- Core theorem: if a Noetherian commutative ring `R` is abstractly isomorphic as a ring
to its `I`-adic completion, then `R` is `I`-adically complete. -/
lemma isAdicComplete_of_ringEquiv {R : Type u} [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (φ : R ≃+* AdicCompletion I R) : IsAdicComplete I R := by
  let f : R →+* AdicCompletion I R := algebraMap R (AdicCompletion I R)
  let J : ℕ → Ideal R := Nat.rec ⊥ (fun _ prev => ((I ⊔ prev).map f).comap φ)
  have hJ_comp : ∀ n : ℕ, IsAdicComplete (J n) R := by
    intro n
    induction n with
    | zero =>
      change IsAdicComplete (⊥ : Ideal R) R
      exact { toIsHausdorff := inferInstance, toIsPrecomplete := inferInstance }
    | succ n ih =>
      have hsup : IsAdicComplete ((I ⊔ J n).map f) (AdicCompletion I R) :=
        @isAdicComplete_sup_map R _ _ I (J n) ih
      have hcomap : ((I ⊔ J n).map f).comap (φ : R →+* AdicCompletion I R) =
          ((I ⊔ J n).map f).map (φ.symm : AdicCompletion I R →+* R) := by
        ext r
        simp only [Ideal.mem_comap, RingEquiv.coe_toRingHom]
        constructor
        · intro hr
          have := Ideal.mem_map_of_mem (φ.symm : AdicCompletion I R →+* R) hr
          simpa using this
        · intro hr
          rw [Ideal.mem_map_iff_of_surjective (φ.symm : AdicCompletion I R →+* R) φ.symm.surjective] at hr
          obtain ⟨y, hy, rfl⟩ := hr
          simpa using hy
      change IsAdicComplete (((I ⊔ J n).map f).comap (φ : R →+* AdicCompletion I R)) R
      rw [hcomap]
      exact (IsAdicComplete.congr_ringEquiv _ φ.symm).mpr hsup
  have hJ_mono : Monotone J := by
    refine monotone_nat_of_le_succ fun n => ?_
    induction n with
    | zero => exact bot_le
    | succ n ih =>
      exact Ideal.comap_mono (Ideal.map_mono (sup_le_sup_left ih I))
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr ‹IsNoetherianRing R› ⟨J, hJ_mono⟩
  have hstab : J (N + 1) = J N := (hN (N + 1) (Nat.le_succ N)).symm
  obtain ⟨K, hK_eq⟩ : ∃ K : Ideal R, J N = K := ⟨J N, rfl⟩
  have hK_comp : IsAdicComplete K R := hK_eq ▸ hJ_comp N
  have hK_map : K.map (φ : R →+* AdicCompletion I R) = (I ⊔ K).map f := by
    have h1 : K = ((I ⊔ K).map f).comap (φ : R →+* AdicCompletion I R) := by
      rw [← hK_eq]; exact hstab.symm
    conv_lhs => rw [h1]
    exact Ideal.map_comap_of_surjective _ φ.surjective _
  let π : (R ⧸ K) →+* (R ⧸ (I ⊔ K)) :=
    Ideal.Quotient.lift K (Ideal.Quotient.mk (I ⊔ K)) fun a ha =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_right ha)
  have hπ_surj : Function.Surjective π := by
    intro y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk K r, rfl⟩
  let e1 : (R ⧸ (I ⊔ K)) ≃+* (AdicCompletion I R ⧸ (I ⊔ K).map f) :=
    quotientEquivCompletionQuotient (le_sup_left : I ≤ I ⊔ K)
  let e2 : (AdicCompletion I R ⧸ (I ⊔ K).map f) ≃+* (R ⧸ K) :=
    (Ideal.quotientEquiv K ((I ⊔ K).map f) φ hK_map.symm).symm
  let g : (R ⧸ K) →+* (R ⧸ K) := (e2.toRingHom.comp e1.toRingHom).comp π
  have hg_surj : Function.Surjective g :=
    (e2.surjective.comp e1.surjective).comp hπ_surj
  have hg_inj : Function.Injective g := hopfian_of_isNoetherianRing (S := R ⧸ K) hg_surj
  have hπ_inj : Function.Injective π := by
    intro a b hab
    apply hg_inj
    simp [g, hab]
  have hIK : I ≤ K := by
    intro a ha
    have h0 : π (Ideal.Quotient.mk K a) = 0 := by
      change Ideal.Quotient.mk (I ⊔ K) a = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_sup_left ha
    have h1 : Ideal.Quotient.mk K a = 0 := hπ_inj (h0.trans (map_zero π).symm)
    rwa [Ideal.Quotient.eq_zero_iff_mem] at h1
  exact @isAdicComplete_of_le R _ _ I K hIK hK_comp

/-- Main disproof of MathOverflow 344592: for any Noetherian commutative ring `R` and ideal `I`,
an abstract ring isomorphism `R ≃+* AdicCompletion I R` forces the canonical map
`algebraMap R (AdicCompletion I R)` to be bijective. -/
theorem disproof_proof :
    ¬ ∃ (R : Type u) (_ : CommRing R) (_ : IsNoetherianRing R) (I : Ideal R),
      Nonempty (R ≃+* AdicCompletion I R) ∧
        ¬ Function.Bijective (algebraMap R (AdicCompletion I R)) := by
  rintro ⟨R, _, _, I, ⟨φ⟩, hnb⟩
  have hI_comp : IsAdicComplete I R := isAdicComplete_of_ringEquiv I φ
  exact hnb ((AdicCompletion.of_bijective_iff (I := I) (M := R)).mpr hI_comp)

end Mo344592

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_344592.main) :=
  Mo344592.disproof_proof
