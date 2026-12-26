import OMAReductions.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1_H1_R1

-- Step Erdos5.erdos_5.variants.pintz.R2.H2.R1.H1.R1.H2.R1.H1.R1.H3: hypothesis H3 of reduction Erdos5.erdos_5.variants.pintz.R2.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @evowizz
-- Banks-Freiberg-Maynard (arXiv:1404.5094) Lemma 4.6: Maynard's weight g(t) = 1/(1+At) on the simplex,
-- then scaling to support delta and a smooth sum-of-products approximation.

open MeasureTheory Set

namespace H3A

/-- The orthant `[0,inf)^k`. -/
abbrev S0 (k : ℕ) : Set (Fin k → ℝ) := Set.univ.pi fun _ => Set.Ici (0 : ℝ)
/-- The orthant with a dummy `[0,1]` range in coordinate `i₀`. -/
abbrev S1 {k : ℕ} (i₀ : Fin k) : Set (Fin k → ℝ) :=
  Set.univ.pi fun i => if i = i₀ then Set.Icc (0 : ℝ) 1 else Set.Ici 0
/-- The orthant with a dummy `[0,1]` range in coordinates `i₀, j₀`. -/
abbrev S2 {k : ℕ} (i₀ j₀ : Fin k) : Set (Fin k → ℝ) :=
  Set.univ.pi fun i => if i = i₀ ∨ i = j₀ then Set.Icc (0 : ℝ) 1 else Set.Ici 0

/-- `I(G)` in the form used by `H3`. -/
noncomputable def Iq {k : ℕ} (G : (Fin k → ℝ) → ℝ) : ℝ := ∫ t in S0 k, (G t) ^ 2
/-- `J_{i₀}(G)` in the form used by `H3`. -/
noncomputable def Jq {k : ℕ} (G : (Fin k → ℝ) → ℝ) (i₀ : Fin k) : ℝ :=
  ∫ t in S1 i₀, (∫ u in Set.Ici (0 : ℝ), G (Function.update t i₀ u)) ^ 2
/-- `L_{i₀,j₀}(G)` in the form used by `H3`. -/
noncomputable def Lq {k : ℕ} (G : (Fin k → ℝ) → ℝ) (i₀ j₀ : Fin k) : ℝ :=
  ∫ t in S2 i₀ j₀, (∫ u in Set.Ici (0 : ℝ), ∫ v in Set.Ici (0 : ℝ),
    G (Function.update (Function.update t i₀ u) j₀ v)) ^ 2

/-! ### Scaling -/

lemma setIntegral_diag {k : ℕ} (D : Fin k → ℝ) (hD : ∀ l, 0 < D l) (S : Set (Fin k → ℝ))
    (hS : ∀ t, (fun l => D l * t l) ∈ S ↔ t ∈ S) (H : (Fin k → ℝ) → ℝ) :
    ∫ t in S, H (fun l => D l * t l) = (∏ l, D l)⁻¹ * ∫ t in S, H t := by
  have hP : 0 < ∏ l, D l := Finset.prod_pos fun l _ => hD l
  have hdet : (Matrix.diagonal D).det = ∏ l, D l := Matrix.det_diagonal
  have hmap := Real.smul_map_diagonal_volume_pi (D := D) (by rw [hdet]; exact hP.ne')
  have hfun : ⇑(Matrix.toLin' (Matrix.diagonal D)) = fun t : Fin k → ℝ => fun l => D l * t l := by
    ext t l; simp [Matrix.mulVec_diagonal]
  rw [hdet, abs_of_pos hP, hfun] at hmap
  have hemb : MeasurableEmbedding (fun t : Fin k → ℝ => fun l => D l * t l) :=
    (Homeomorph.piCongrRight fun l => Homeomorph.mulLeft₀ (D l) (hD l).ne').measurableEmbedding
  have h1 : ∫ t in S, H t = (∏ l, D l) * ∫ t in S, H (fun l => D l * t l) := by
    conv_lhs => rw [← hmap]
    rw [Measure.restrict_smul, integral_smul_measure, hemb.setIntegral_map,
      ENNReal.toReal_ofReal hP.le, smul_eq_mul]
    congr 2
    have : (fun t : Fin k → ℝ => fun l => D l * t l) ⁻¹' S = S := by ext t; exact hS t
    rw [this]
  rw [h1]; field_simp

lemma mul_mem_dummy {k : ℕ} (P : Fin k → Prop) [DecidablePred P] {s : ℝ} (hs : 0 < s)
    (t : Fin k → ℝ) :
    ((fun l => (if P l then 1 else s) * t l) ∈
      Set.univ.pi fun i => if P i then Set.Icc (0 : ℝ) 1 else Set.Ici 0) ↔
    t ∈ Set.univ.pi fun i => if P i then Set.Icc (0 : ℝ) 1 else Set.Ici 0 := by
  simp only [Set.mem_univ_pi]
  refine forall_congr' fun l => ?_
  by_cases h : P l
  · simp [h]
  · simp [h, mul_nonneg_iff_of_pos_left hs]

lemma integral_Ici_scale {s : ℝ} (hs : 0 < s) (g : ℝ → ℝ) :
    ∫ u in Set.Ici (0 : ℝ), g (s⁻¹ * u) = s * ∫ u in Set.Ici (0 : ℝ), g u := by
  rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi,
    integral_comp_mul_left_Ioi g 0 (inv_pos.2 hs)]
  simp

theorem Iq_scale {k : ℕ} (G : (Fin k → ℝ) → ℝ) {s : ℝ} (hs : 0 < s) :
    Iq (fun t => G fun l => t l / s) = s ^ k * Iq G := by
  have h := setIntegral_diag (fun _ : Fin k => s⁻¹) (fun _ => inv_pos.2 hs) (S0 k)
    (fun t => by
      simp only [Set.mem_univ_pi, Set.mem_Ici]
      exact forall_congr' fun l => mul_nonneg_iff_of_pos_left (inv_pos.2 hs))
    (fun t => (G t) ^ 2)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow, inv_inv] at h
  simpa only [Iq, div_eq_inv_mul] using h

theorem Jq_scale {k : ℕ} (G : (Fin k → ℝ) → ℝ) (i₀ : Fin k) {s : ℝ} (hs : 0 < s) :
    Jq (fun t => G fun l => t l / s) i₀ = s ^ (k + 1) * Jq G i₀ := by
  have h := setIntegral_diag (fun l : Fin k => if l = i₀ then 1 else s⁻¹)
    (fun l => by split_ifs <;> positivity) (S1 i₀)
    (mul_mem_dummy (fun l => l = i₀) (inv_pos.2 hs))
    (fun t => (∫ u in Set.Ici (0 : ℝ), G (Function.update t i₀ u)) ^ 2)
  have hprod : (∏ l : Fin k, if l = i₀ then (1 : ℝ) else s⁻¹)⁻¹ * s ^ 2 = s ^ (k + 1) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const,
      Finset.filter_ne', Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Fintype.card_fin, inv_pow, inv_inv, ← pow_add]
    congr 1; have := i₀.pos; omega
  have hin : ∀ t : Fin k → ℝ, (∫ u in Set.Ici (0 : ℝ),
      G fun l => Function.update t i₀ u l / s) = s * ∫ u in Set.Ici (0 : ℝ),
        G (Function.update (fun l => (if l = i₀ then 1 else s⁻¹) * t l) i₀ u) := by
    intro t
    rw [← integral_Ici_scale hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    congr 1; ext l
    by_cases hl : l = i₀
    · subst hl; simp [div_eq_inv_mul]
    · simp [hl, div_eq_inv_mul]
  simp only [Jq, hin, mul_pow]
  rw [integral_const_mul, h, ← hprod]; ring

theorem Lq_scale {k : ℕ} (G : (Fin k → ℝ) → ℝ) {i₀ j₀ : Fin k} (hij : i₀ ≠ j₀) {s : ℝ}
    (hs : 0 < s) :
    Lq (fun t => G fun l => t l / s) i₀ j₀ = s ^ (k + 2) * Lq G i₀ j₀ := by
  have h := setIntegral_diag (fun l : Fin k => if l = i₀ ∨ l = j₀ then 1 else s⁻¹)
    (fun l => by split_ifs <;> positivity) (S2 i₀ j₀)
    (mul_mem_dummy (fun l => l = i₀ ∨ l = j₀) (inv_pos.2 hs))
    (fun t => (∫ u in Set.Ici (0 : ℝ), ∫ v in Set.Ici (0 : ℝ),
      G (Function.update (Function.update t i₀ u) j₀ v)) ^ 2)
  have hprod : (∏ l : Fin k, if l = i₀ ∨ l = j₀ then (1 : ℝ) else s⁻¹)⁻¹ * (s * s) ^ 2
      = s ^ (k + 2) := by
    have hc : (Finset.univ.filter fun l : Fin k => ¬ (l = i₀ ∨ l = j₀)).card + 2 = k := by
      have h1 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
        (fun l => l = i₀ ∨ l = j₀)
      have h2 : (Finset.univ.filter fun l : Fin k => l = i₀ ∨ l = j₀) = {i₀, j₀} := by
        ext l; simp
      rw [h2, Finset.card_pair hij, Finset.card_univ, Fintype.card_fin] at h1
      omega
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const, inv_pow, inv_inv,
      ← pow_two, ← pow_mul, ← pow_add]
    congr 1; omega
  have hin : ∀ t : Fin k → ℝ, (∫ u in Set.Ici (0 : ℝ), ∫ v in Set.Ici (0 : ℝ),
      G fun l => Function.update (Function.update t i₀ u) j₀ v l / s) =
      (s * s) * ∫ u in Set.Ici (0 : ℝ), ∫ v in Set.Ici (0 : ℝ),
        G (Function.update (Function.update
          (fun l => (if l = i₀ ∨ l = j₀ then 1 else s⁻¹) * t l) i₀ u) j₀ v) := by
    intro t
    rw [mul_assoc, ← integral_const_mul, ← integral_Ici_scale hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    dsimp only
    rw [← integral_Ici_scale hs]
    refine integral_congr_ae (Filter.Eventually.of_forall fun v => ?_)
    dsimp only
    congr 1; ext l
    by_cases hl : l = j₀
    · subst hl; simp [div_eq_inv_mul]
    · by_cases hl' : l = i₀
      · subst hl'; simp [hl, div_eq_inv_mul]
      · simp [hl, hl', div_eq_inv_mul]
  simp only [Lq, hin, mul_pow _ (∫ _ in _, _)]
  rw [integral_const_mul, h, ← hprod]; ring

/-! ### Tail integrals -/

/-- For `f` smooth, nonnegative and vanishing on `[b, inf)`, there is `F` smooth, compactly
supported, nonnegative, with `F' = -f` on `[0, inf)`, and `F t ≠ 0` for `t ≥ 0` only if `f` is
nonzero somewhere to the right of `t`. -/
theorem exists_tail (f : ℝ → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (h0 : ∀ x, 0 ≤ f x) (b : ℝ)
    (hb : ∀ x, b ≤ x → f x = 0) :
    ∃ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧ (∀ t, 0 ≤ F t) ∧
      (∀ t, 0 ≤ t → deriv F t = - f t) ∧ (∀ t, 0 ≤ t → F t ≠ 0 → ∃ u, t ≤ u ∧ f u ≠ 0) := by
  set T : ℝ → ℝ := fun t => ∫ u in t..b, f u with hT
  have hder : ∀ t, HasDerivAt T (- f t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_left (hf.continuous.intervalIntegrable _ _)
      hf.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  have hTs : ContDiff ℝ (⊤ : ℕ∞) T := by
    rw [contDiff_infty_iff_deriv]
    refine ⟨fun t => (hder t).differentiableAt, ?_⟩
    rw [funext fun t => (hder t).deriv]
    exact hf.neg
  have hTb : ∀ t, b ≤ t → T t = 0 := by
    intro t ht
    rw [hT]; dsimp only
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le ht,
      setIntegral_eq_zero_of_forall_eq_zero fun u hu => hb u hu.1.le, neg_zero]
  have hT0 : ∀ t, 0 ≤ T t := by
    intro t
    rcases le_total b t with h | h
    · rw [hTb t h]
    · exact intervalIntegral.integral_nonneg h fun u _ => h0 u
  set c : ℝ → ℝ := fun t => Real.smoothTransition (t + 2) with hc
  have hcs : ContDiff ℝ (⊤ : ℕ∞) c :=
    Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)
  refine ⟨fun t => c t * T t, hcs.mul hTs, ?_, fun t =>
    mul_nonneg (Real.smoothTransition.nonneg _) (hT0 t), ?_, ?_⟩
  · refine HasCompactSupport.intro (isCompact_Icc (a := -2) (b := b)) fun t ht => ?_
    by_cases h : t < -2
    · simp [hc, Real.smoothTransition.zero_of_nonpos (by linarith : t + 2 ≤ 0)]
    · have : b ≤ t := by
        by_contra h'
        exact ht ⟨by linarith, by linarith⟩
      simp [hTb t this]
  · intro t ht
    have he : (fun t => c t * T t) =ᶠ[nhds t] T := by
      filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < t by linarith)] with x hx
      have hx' : (-1 : ℝ) < x := hx
      simp [hc, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x + 2)]
    rw [he.deriv_eq, (hder t).deriv]
  · intro t _ hne
    by_contra hcon
    push Not at hcon
    apply hne
    have : T t = 0 := by
      rcases le_total b t with h | h
      · exact hTb t h
      · rw [hT]; dsimp only
        rw [intervalIntegral.integral_of_le h]
        exact setIntegral_eq_zero_of_forall_eq_zero fun u hu => hcon u hu.1.le
    simp [this]

/-! ### Smooth partition of unity on a grid -/

/-- A smooth bump supported on `[-1,1]` whose integer translates sum to one. -/
noncomputable def phi (x : ℝ) : ℝ := Real.smoothTransition (x + 1) - Real.smoothTransition x

lemma phi_contDiff : ContDiff ℝ (⊤ : ℕ∞) phi :=
  (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).sub
    Real.smoothTransition.contDiff

lemma phi_nonneg (x : ℝ) : 0 ≤ phi x := by
  unfold phi
  rcases le_total x 0 with h | h
  · rw [Real.smoothTransition.zero_of_nonpos h, sub_zero]; exact Real.smoothTransition.nonneg _
  · rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ x + 1), sub_nonneg]
    exact Real.smoothTransition.le_one _

lemma phi_support {x : ℝ} (h : phi x ≠ 0) : |x| < 1 := by
  by_contra h'
  rw [not_lt, le_abs] at h'
  apply h
  unfold phi
  rcases h' with h' | h'
  · rw [Real.smoothTransition.one_of_one_le h',
      Real.smoothTransition.one_of_one_le (by linarith), sub_self]
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith : x ≤ 0),
      Real.smoothTransition.zero_of_nonpos (by linarith), sub_self]

lemma phi_sum (N : ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ N - 1) :
    ∑ n : Fin (2 * N), phi (x - ((n : ℕ) - N : ℝ)) = 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ => phi (x - ((n : ℝ) - N))) (2 * N)]
  have : ∀ n ∈ Finset.range (2 * N), phi (x - ((n : ℝ) - N)) =
      (fun n : ℕ => Real.smoothTransition (x + N + 1 - n)) n -
      (fun n : ℕ => Real.smoothTransition (x + N + 1 - n)) (n + 1) := by
    intro n _
    unfold phi; dsimp only; push_cast
    congr 2 <;> ring
  rw [Finset.sum_congr rfl this, Finset.sum_range_sub']
  push_cast
  have hN : (0 : ℝ) ≤ N := N.cast_nonneg
  rw [Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]

/-! ### `L^1` continuity of `I`, `J`, `L` on bounded functions supported in a box -/

/-- The orthant with a dummy `[0,1]` range in the coordinates satisfying `P`. -/
abbrev SP {k : ℕ} (P : Fin k → Prop) [DecidablePred P] : Set (Fin k → ℝ) :=
  Set.univ.pi fun i => if P i then Set.Icc (0 : ℝ) 1 else Set.Ici 0

lemma S0_eq (k : ℕ) : S0 k = SP (fun _ => False) := by simp [S0, SP]

lemma zero_mem_S0 (k : ℕ) : (0 : Fin k → ℝ) ∈ S0 k := fun _ _ => Set.mem_Ici.2 le_rfl

lemma measurableSet_SP {k : ℕ} (P : Fin k → Prop) [DecidablePred P] : MeasurableSet (SP P) :=
  MeasurableSet.univ_pi fun i => by
    split_ifs
    · exact measurableSet_Icc
    · exact measurableSet_Ici

/-- Integrating out coordinate `i`. -/
noncomputable def Op {k : ℕ} (i : Fin k) (A : (Fin k → ℝ) → ℝ) (t : Fin k → ℝ) : ℝ :=
  ∫ u in Set.Ici (0 : ℝ), A (Function.update t i u)

lemma mp_update {k : ℕ} (P Q : Fin k → Prop) [DecidablePred P] [DecidablePred Q] (i : Fin k)
    (hPi : ¬ P i) (hQ : ∀ l, Q l ↔ P l ∨ l = i) :
    MeasurePreserving (fun p : (Fin k → ℝ) × ℝ => Function.update p.1 i p.2)
      ((volume.restrict (SP Q)).prod (volume.restrict (Set.Ici (0 : ℝ))))
      (volume.restrict (SP P)) := by
  have hm : Measurable (fun p : (Fin k → ℝ) × ℝ => Function.update p.1 i p.2) := by
    refine measurable_pi_lambda _ fun l => ?_
    by_cases h : l = i
    · subst h; simpa using measurable_snd
    · simpa [h, Function.comp_def] using (measurable_pi_apply l).comp measurable_fst
  refine ⟨hm, ?_⟩
  rw [volume_pi, Measure.restrict_pi_pi, Measure.restrict_pi_pi]
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (Fin k → ℝ) × ℝ => Function.update p.1 i p.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Function.update s i Set.univ)) ×ˢ (s i) := by
    ext ⟨t, u⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun l => ?_, by simpa using h i⟩
      by_cases hl : l = i
      · subst hl; simp
      · simpa [hl] using h l
    · rintro ⟨h, h'⟩ l
      by_cases hl : l = i
      · subst hl; simpa using h'
      · simpa [hl] using h l
  rw [hpre, Measure.prod_prod, Measure.pi_pi, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun l => _) (Finset.mem_univ i)]
  have h1 : (volume.restrict (if Q i then Set.Icc (0 : ℝ) 1 else Set.Ici 0))
      (Function.update s i Set.univ i) = 1 := by
    simp [(hQ i).2 (Or.inr rfl)]
  rw [h1, one_mul, mul_comm, if_neg hPi]
  congr 1
  refine Finset.prod_congr rfl fun l hl => ?_
  have hl' : l ≠ i := Finset.ne_of_mem_erase hl
  have : Q l ↔ P l := by simp [hQ, hl']
  simp [hl', this]

lemma Op_step {k : ℕ} (P Q : Fin k → Prop) [DecidablePred P] [DecidablePred Q] (i : Fin k)
    (hPi : ¬ P i) (hQ : ∀ l, Q l ↔ P l ∨ l = i) {A B : (Fin k → ℝ) → ℝ}
    (hA : IntegrableOn A (SP P)) (hB : IntegrableOn B (SP P)) :
    IntegrableOn (Op i A) (SP Q) ∧ IntegrableOn (Op i B) (SP Q) ∧
      ∫ t in SP Q, |Op i A t - Op i B t| ≤ ∫ t in SP P, |A t - B t| := by
  have hmp := mp_update P Q i hPi hQ
  have hA' := hmp.integrable_comp_of_integrable hA
  have hB' := hmp.integrable_comp_of_integrable hB
  have hD' := hA'.sub hB'
  refine ⟨hA'.integral_prod_left, hB'.integral_prod_left, ?_⟩
  have h1 : ∫ t in SP P, |A t - B t| = ∫ t in SP Q, ∫ u in Set.Ici (0 : ℝ),
      |A (Function.update t i u) - B (Function.update t i u)| := by
    refine Eq.trans ?_ (integral_prod _ hD'.abs)
    rw [← hmp.map_eq]
    refine integral_map hmp.measurable.aemeasurable ?_
    rw [hmp.map_eq]
    exact (hA.sub hB).abs.aestronglyMeasurable
  rw [h1]
  refine integral_mono_ae (hA'.integral_prod_left.sub hB'.integral_prod_left).abs
    hD'.abs.integral_prod_left ?_
  filter_upwards [hA'.prod_right_ae, hB'.prod_right_ae] with t h2 h3
  have : Op i A t - Op i B t = ∫ u in Set.Ici (0 : ℝ),
      (A (Function.update t i u) - B (Function.update t i u)) := (integral_sub h2 h3).symm
  rw [this]
  exact abs_integral_le_integral_abs

/-- Bounded by `C` on the orthant `SP P`, with support inside the box `[0,R]` in the live
coordinates. -/
def Good {k : ℕ} (P : Fin k → Prop) [DecidablePred P] (R C : ℝ) (A : (Fin k → ℝ) → ℝ) : Prop :=
  ∀ t ∈ SP P, |A t| ≤ C ∧ (A t ≠ 0 → ∀ l, ¬ P l → t l ≤ R)

lemma update_mem_SP {k : ℕ} {P Q : Fin k → Prop} [DecidablePred P] [DecidablePred Q] {i : Fin k}
    (hPi : ¬ P i) (hQ : ∀ l, Q l ↔ P l ∨ l = i) {t : Fin k → ℝ} (ht : t ∈ SP Q) {u : ℝ}
    (hu : 0 ≤ u) : Function.update t i u ∈ SP P := by
  rw [Set.mem_univ_pi] at ht ⊢
  intro l
  by_cases hl : l = i
  · subst hl; simpa [hPi] using hu
  · have := ht l
    simpa [hQ, hl] using this

lemma Good.op {k : ℕ} {P Q : Fin k → Prop} [DecidablePred P] [DecidablePred Q] {i : Fin k}
    (hPi : ¬ P i) (hQ : ∀ l, Q l ↔ P l ∨ l = i) {R C : ℝ} (hR : 0 ≤ R)
    {A : (Fin k → ℝ) → ℝ} (hA : Good P R C A) : Good Q R (C * R) (Op i A) := by
  intro t ht
  constructor
  · have h1 : Op i A t = ∫ u in Set.Icc (0 : ℝ) R, A (Function.update t i u) := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
        (fun u hu => hu.1) fun u hu => ?_
      by_contra hne
      have := (hA _ (update_mem_SP hPi hQ ht hu.1)).2 hne i hPi
      rw [Function.update_self] at this
      exact hu.2 ⟨hu.1, this⟩
    rw [h1]
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Set.Icc (0 : ℝ) R)
      (f := fun u => A (Function.update t i u)) (C := C) (by simp)
      (fun u hu => (hA _ (update_mem_SP hPi hQ ht hu.1)).1)
    simpa [hR] using this
  · intro hne l hl
    have hl' : l ≠ i ∧ ¬ P l := by rw [hQ] at hl; tauto
    by_contra hlt
    apply hne
    refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
    by_contra h
    have := (hA _ (update_mem_SP hPi hQ ht hu)).2 h l hl'.2
    rw [Function.update_of_ne hl'.1] at this
    exact hlt this

lemma sq_diff {k : ℕ} {P : Fin k → Prop} [DecidablePred P] {R C : ℝ} {A B : (Fin k → ℝ) → ℝ}
    (hA : Good P R C A) (hB : Good P R C B) (hAi : IntegrableOn A (SP P))
    (hBi : IntegrableOn B (SP P)) :
    |(∫ t in SP P, A t ^ 2) - ∫ t in SP P, B t ^ 2| ≤ 2 * C * ∫ t in SP P, |A t - B t| := by
  have key : ∀ {X : (Fin k → ℝ) → ℝ}, Good P R C X → IntegrableOn X (SP P) →
      IntegrableOn (fun t => X t ^ 2) (SP P) := by
    intro X hX hXi
    refine Integrable.mono' (hXi.abs.const_mul C) (hXi.aestronglyMeasurable.pow 2) ?_
    filter_upwards [ae_restrict_mem (measurableSet_SP P)] with t ht
    rw [Real.norm_eq_abs, abs_pow, pow_two]
    exact mul_le_mul_of_nonneg_right (hX t ht).1 (abs_nonneg _)
  rw [← integral_sub (key hA hAi) (key hB hBi), ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans ?_
  refine integral_mono_ae ((key hA hAi).sub (key hB hBi)).abs
    ((hAi.sub hBi).abs.const_mul _) ?_
  filter_upwards [ae_restrict_mem (measurableSet_SP P)] with t ht
  have h1 := (hA t ht).1
  have h2 := (hB t ht).1
  have : A t ^ 2 - B t ^ 2 = (A t + B t) * (A t - B t) := by ring
  rw [this, abs_mul]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  linarith [abs_add_le (A t) (B t)]

/-- `I`, `J`, `L` are Lipschitz in `L^1` on functions bounded by `C` with support in `[0,R]^k`. -/
theorem IJL_lipschitz {k : ℕ} {R C : ℝ} (hR : 0 ≤ R) {G H : (Fin k → ℝ) → ℝ}
    (hG : Good (fun _ => False) R C G) (hH : Good (fun _ => False) R C H)
    (hGi : IntegrableOn G (S0 k)) (hHi : IntegrableOn H (S0 k)) :
    |Iq G - Iq H| ≤ 2 * C * ∫ t in S0 k, |G t - H t| ∧
    (∀ i, |Jq G i - Jq H i| ≤ 2 * (C * R) * ∫ t in S0 k, |G t - H t|) ∧
    (∀ i j, i ≠ j → |Lq G i j - Lq H i j| ≤ 2 * (C * R * R) * ∫ t in S0 k, |G t - H t|) := by
  have hC : 0 ≤ C := (abs_nonneg _).trans (hG 0 (S0_eq k ▸ zero_mem_S0 k)).1
  rw [S0_eq] at hGi hHi ⊢
  refine ⟨?_, fun i => ?_, fun i j hij => ?_⟩
  · have := sq_diff hG hH hGi hHi
    rwa [← S0_eq] at this ⊢
  · have hQ : ∀ l, l = i ↔ False ∨ l = i := by simp
    obtain ⟨h1, h2, h3⟩ := Op_step (fun _ => False) (fun l => l = i) i (by simp) hQ hGi hHi
    exact (sq_diff (hG.op (by simp) hQ hR) (hH.op (by simp) hQ hR) h1 h2).trans
      (mul_le_mul_of_nonneg_left h3 (by positivity))
  · have hQ : ∀ l, l = j ↔ False ∨ l = j := by simp
    have hQ' : ∀ l, (l = i ∨ l = j) ↔ l = j ∨ l = i := fun l => or_comm
    obtain ⟨h1, h2, h3⟩ := Op_step (fun _ => False) (fun l => l = j) j (by simp) hQ hGi hHi
    obtain ⟨h4, h5, h6⟩ := Op_step (fun l => l = j) (fun l => l = i ∨ l = j) i hij hQ' h1 h2
    exact (sq_diff ((hG.op (by simp) hQ hR).op (P := fun l => l = j) hij hQ' hR)
      ((hH.op (by simp) hQ hR).op (P := fun l => l = j) hij hQ' hR)
      h4 h5).trans (mul_le_mul_of_nonneg_left (h6.trans h3) (by positivity))

/-- `I`, `J`, `L` only see the values on the orthant, up to a global sign. -/
theorem IJL_congr {k : ℕ} {G H : (Fin k → ℝ) → ℝ} {c : ℝ} (hc : c ^ 2 = 1)
    (h : ∀ t ∈ S0 k, G t = c * H t) :
    Iq G = Iq H ∧ (∀ i, Jq G i = Jq H i) ∧ (∀ i j, i ≠ j → Lq G i j = Lq H i j) := by
  rw [S0_eq] at h
  refine ⟨?_, fun i => ?_, fun i j hij => ?_⟩
  · refine setIntegral_congr_fun (by rw [S0_eq]; exact measurableSet_SP _) fun t ht => ?_
    rw [S0_eq] at ht
    rw [h t ht, mul_pow, hc, one_mul]
  · refine setIntegral_congr_fun (measurableSet_SP (fun l => l = i)) fun t ht => ?_
    rw [setIntegral_congr_fun measurableSet_Ici fun u hu =>
      h _ (update_mem_SP (Q := fun l => l = i) (by simp) (by simp) ht hu),
      integral_const_mul, mul_pow, hc, one_mul]
  · refine setIntegral_congr_fun (measurableSet_SP (fun l => l = i ∨ l = j)) fun t ht => ?_
    have : ∀ u ∈ Set.Ici (0 : ℝ), (∫ v in Set.Ici (0 : ℝ),
        G (Function.update (Function.update t i u) j v)) = c * ∫ v in Set.Ici (0 : ℝ),
        H (Function.update (Function.update t i u) j v) := by
      intro u hu
      rw [setIntegral_congr_fun measurableSet_Ici fun v hv =>
        h _ (update_mem_SP (Q := fun l => l = j) (by simp) (by simp)
          (update_mem_SP (P := fun l => l = j) (Q := fun l => l = i ∨ l = j) hij
            (fun l => or_comm) ht hu) hv), integral_const_mul]
    rw [setIntegral_congr_fun measurableSet_Ici this, integral_const_mul, mul_pow, hc, one_mul]

/-! ### Approximation -/

lemma integrableOn_of_good {k : ℕ} {R C : ℝ} {G : (Fin k → ℝ) → ℝ} (hGm : Measurable G)
    (hG : Good (fun _ => False) R C G) : IntegrableOn G (S0 k) := by
  have hfin : volume (Set.univ.pi fun _ : Fin k => Set.Icc (0 : ℝ) R) ≠ ⊤ :=
    (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne
  have hms : MeasurableSet (Set.univ.pi fun _ : Fin k => Set.Icc (0 : ℝ) R) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hi : Integrable ((Set.univ.pi fun _ : Fin k => Set.Icc (0 : ℝ) R).indicator fun _ => C) :=
    (integrable_indicator_iff hms).2 (integrableOn_const hfin)
  refine Integrable.mono' hi.integrableOn hGm.aestronglyMeasurable ?_
  rw [S0_eq]
  filter_upwards [ae_restrict_mem (measurableSet_SP _)] with t ht
  by_cases h0 : G t = 0
  · rw [h0, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => (abs_nonneg _).trans (hG t ht).1) _
  · rw [Set.indicator_of_mem]
    · exact (hG t ht).1
    · intro l _
      have h1 := ht l (Set.mem_univ l)
      simp only [if_false, Set.mem_Ici] at h1
      exact ⟨h1, (hG t ht).2 h0 l (by simp)⟩

lemma good_of_simplex {k : ℕ} {a R C : ℝ} (haR : a ≤ R) {G : (Fin k → ℝ) → ℝ}
    (hb : ∀ t ∈ S0 k, |G t| ≤ C) (hs : ∀ t ∈ S0 k, G t ≠ 0 → ∑ l, t l ≤ a) :
    Good (fun _ => False) R C G := by
  intro t ht
  rw [← S0_eq] at ht
  refine ⟨hb t ht, fun h l _ => ?_⟩
  have := Finset.single_le_sum (f := t) (fun i _ => ht i (Set.mem_univ i)) (Finset.mem_univ l)
  linarith [hs t ht h]

/-- Step 1: approximation in `L^1` by a continuous compactly supported function, keeping the bounds
and (nearly) the support. -/
lemma approx_cont {k : ℕ} {G : (Fin k → ℝ) → ℝ} (hGm : Measurable G) {M a a' : ℝ}
    (hG0 : ∀ t ∈ S0 k, 0 ≤ G t) (hGM : ∀ t ∈ S0 k, G t ≤ M)
    (hs : ∀ t ∈ S0 k, G t ≠ 0 → ∑ l, t l ≤ a) (haa : a < a') {η : ℝ} (hη : 0 < η) :
    ∃ g : (Fin k → ℝ) → ℝ, Continuous g ∧ HasCompactSupport g ∧ (∀ t, 0 ≤ g t) ∧
      (∀ t, g t ≤ M) ∧ (∀ t, g t ≠ 0 → ∑ l, t l ≤ a') ∧ ∫ t in S0 k, |G t - g t| ≤ η := by
  have hM : 0 ≤ M := (hG0 0 (zero_mem_S0 k)).trans (hGM 0 (zero_mem_S0 k))
  have hSm : MeasurableSet (S0 k) := by rw [S0_eq]; exact measurableSet_SP _
  have hgood : Good (fun _ => False) |a| M G := good_of_simplex (le_abs_self a)
    (fun t ht => by rw [abs_of_nonneg (hG0 t ht)]; exact hGM t ht) hs
  have hGi := integrableOn_of_good hGm hgood
  obtain ⟨g, hgc, hgi, hgcont, hgint⟩ :=
    ((integrable_indicator_iff hSm).2 hGi).exists_hasCompactSupport_integral_sub_le hη
  set χ : (Fin k → ℝ) → ℝ := fun t =>
    1 - Real.smoothTransition ((∑ l, t l - a) / (a' - a)) with hχ
  have hχc : Continuous χ := continuous_const.sub
    (Real.smoothTransition.continuous.comp (by fun_prop))
  have hχ0 : ∀ t, 0 ≤ χ t := fun t => sub_nonneg.2 (Real.smoothTransition.le_one _)
  have hχ1 : ∀ t, χ t ≤ 1 := fun t => by
    have := Real.smoothTransition.nonneg ((∑ l, t l - a) / (a' - a))
    simp only [hχ]; linarith
  have hc0 : ∀ t, 0 ≤ min (max (g t) 0) M := fun t => le_min (le_max_right _ _) hM
  have hcabs : ∀ t, min (max (g t) 0) M ≤ |g t| := fun t =>
    (min_le_left _ _).trans (max_le (le_abs_self _) (abs_nonneg _))
  have hcont : Continuous fun t => min (max (g t) 0) M * χ t :=
    ((hgcont.max continuous_const).min continuous_const).mul hχc
  have hcs : HasCompactSupport fun t => min (max (g t) 0) M * χ t := by
    refine hgc.mono fun t ht => ?_
    intro h0
    apply ht
    simp [h0, hM]
  refine ⟨_, hcont, hcs, fun t => mul_nonneg (hc0 t) (hχ0 t), fun t => ?_, fun t ht => ?_, ?_⟩
  · calc _ ≤ min (max (g t) 0) M * 1 := mul_le_mul_of_nonneg_left (hχ1 t) (hc0 t)
      _ ≤ M := by rw [mul_one]; exact min_le_right _ _
  · by_contra hlt
    push Not at hlt
    apply ht
    have : 1 ≤ (∑ l, t l - a) / (a' - a) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    simp [hχ, Real.smoothTransition.one_of_one_le this]
  · refine le_trans ?_ hgi
    refine le_trans ?_ (setIntegral_le_integral (s := S0 k)
      (((integrable_indicator_iff hSm).2 hGi).sub hgint).norm
      (Filter.Eventually.of_forall fun t => norm_nonneg _))
    refine integral_mono_ae (hGi.sub (hcont.integrable_of_hasCompactSupport hcs).integrableOn).abs
      (((integrable_indicator_iff hSm).2 hGi).sub hgint).norm.integrableOn ?_
    filter_upwards [ae_restrict_mem hSm] with t ht
    rw [Set.indicator_of_mem ht, Real.norm_eq_abs]
    by_cases hta : ∑ l, t l ≤ a
    · have : χ t = 1 := by
        simp only [hχ]
        rw [Real.smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), sub_zero]
      rw [this, mul_one]
      have h1 : G t = min (max (G t) 0) M := by
        rw [max_eq_left (hG0 t ht), min_eq_left (hGM t ht)]
      calc |G t - min (max (g t) 0) M| = |min (max (G t) 0) M - min (max (g t) 0) M| := by
            rw [← h1]
        _ ≤ |max (G t) 0 - max (g t) 0| := by
            simpa using abs_min_sub_min_le_max (max (G t) 0) M (max (g t) 0) M
        _ ≤ |G t - g t| := abs_max_sub_max_le_abs _ _ _
    · have h0 : G t = 0 := by
        by_contra h; exact hta (hs t ht h)
      rw [h0, zero_sub, zero_sub, abs_neg, abs_neg, abs_of_nonneg (mul_nonneg (hc0 t) (hχ0 t))]
      calc _ ≤ min (max (g t) 0) M * 1 := mul_le_mul_of_nonneg_left (hχ1 t) (hc0 t)
        _ ≤ _ := by rw [mul_one]; exact hcabs t

/-- Step 2: uniform approximation of a continuous compactly supported function by a finite sum of
products of smooth nonnegative one-variable functions. -/
lemma approx_grid {k : ℕ} (hk : 0 < k) {g : (Fin k → ℝ) → ℝ} (hgc : Continuous g)
    (hgs : HasCompactSupport g) (hg0 : ∀ t, 0 ≤ g t) {a' δ : ℝ} (ha : a' < δ)
    (hs : ∀ t, g t ≠ 0 → ∑ l, t l ≤ a') (R : ℝ) {ω : ℝ} (hω : 0 < ω) :
    ∃ (m : ℕ) (f : Fin m → Fin k → ℝ → ℝ),
      (∀ j l, ContDiff ℝ (⊤ : ℕ∞) (f j l) ∧ (∀ x, 0 ≤ f j l x) ∧ ∃ b, ∀ x, b ≤ x → f j l x = 0) ∧
      (∀ j (u : Fin k → ℝ), (∀ l, f j l (u l) ≠ 0) → ∑ l, u l ≤ δ) ∧
      (∀ t ∈ S0 k, (∀ l, t l ≤ R) → |∑ j, ∏ l, f j l (t l) - g t| ≤ ω) := by
  classical
  obtain ⟨ρ, hρ, hunif⟩ := Metric.uniformContinuous_iff.1
    (hgs.uniformContinuous_of_continuous hgc) ω hω
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  obtain ⟨h, hh0, hhρ, hhk⟩ : ∃ h : ℝ, 0 < h ∧ h < ρ ∧ k * h ≤ δ - a' := by
    refine ⟨min (ρ / 2) ((δ - a') / k), lt_min (by linarith) (div_pos (by linarith) hk'),
      (min_le_left _ _).trans_lt (by linarith), ?_⟩
    calc (k : ℝ) * min (ρ / 2) ((δ - a') / k) ≤ k * ((δ - a') / k) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hk'.le
      _ = δ - a' := by field_simp
  obtain ⟨N, hN⟩ := exists_nat_ge (R / h + 1)
  let node : (Fin k → Fin (2 * N)) → Fin k → ℝ := fun p l => h * (((p l : ℕ) : ℝ) - N)
  let w : (Fin k → Fin (2 * N)) → Fin k → ℝ → ℝ := fun p l x => phi (x / h - (((p l : ℕ) : ℝ) - N))
  let c : (Fin k → Fin (2 * N)) → Fin k → ℝ := fun p l => if l = ⟨0, hk⟩ then g (node p) else 1
  have hc0 : ∀ p l, 0 ≤ c p l := fun p l => by
    simp only [c]; split_ifs
    · exact hg0 _
    · exact zero_le_one
  have hw : ∀ p l x, w p l x ≠ 0 → |x - node p l| < h := by
    intro p l x hne
    have h1 := phi_support hne
    have h2 : x - node p l = h * (x / h - (((p l : ℕ) : ℝ) - N)) := by
      simp only [node]; field_simp
    rw [h2, abs_mul, abs_of_pos hh0]
    nlinarith
  have hprod : ∀ p (t : Fin k → ℝ), ∏ l, c p l * w p l (t l) = g (node p) * ∏ l, w p l (t l) := by
    intro p t
    rw [Finset.prod_mul_distrib]
    congr 1
    simp [c]
  let e := Fintype.equivFin (Fin k → Fin (2 * N))
  refine ⟨_, fun j l x => c (e.symm j) l * w (e.symm j) l x, ?_, ?_, ?_⟩
  · intro j l
    refine ⟨contDiff_const.mul (phi_contDiff.comp ((contDiff_id.div_const _).sub contDiff_const)),
      fun x => mul_nonneg (hc0 _ _) (phi_nonneg _), node (e.symm j) l + h, fun x hx => ?_⟩
    have : w (e.symm j) l x = 0 := by
      by_contra hne
      have := (abs_lt.1 (hw _ _ _ hne)).2
      linarith
    simp only [this, mul_zero]
  · intro j u hu
    have h1 : g (node (e.symm j)) ≠ 0 := by
      have := left_ne_zero_of_mul (hu ⟨0, hk⟩)
      simpa [c] using this
    have h2 : ∀ l, u l ≤ node (e.symm j) l + h := fun l => by
      have := (abs_lt.1 (hw _ _ _ (right_ne_zero_of_mul (hu l)))).2
      linarith
    calc ∑ l, u l ≤ ∑ l, (node (e.symm j) l + h) := Finset.sum_le_sum fun l _ => h2 l
      _ = ∑ l, node (e.symm j) l + k * h := by simp [Finset.sum_add_distrib]
      _ ≤ δ := by linarith [hs _ h1]
  · intro t ht htR
    rw [e.symm.sum_comp (fun p => ∏ l, c p l * w p l (t l))]
    have hsum : ∑ p : Fin k → Fin (2 * N), ∏ l, w p l (t l) = 1 := by
      have := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset (Fin (2 * N))))
        (fun l n => phi (t l / h - (((n : ℕ) : ℝ) - N)))
      rw [Fintype.piFinset_univ] at this
      rw [← this]
      refine Finset.prod_eq_one fun l _ => phi_sum N (div_nonneg (ht l (Set.mem_univ l)) hh0.le) ?_
      have : t l / h ≤ R / h := div_le_div_of_nonneg_right (htR l) hh0.le
      linarith
    have hw0 : ∀ p, 0 ≤ ∏ l, w p l (t l) := fun p => Finset.prod_nonneg fun l _ => phi_nonneg _
    have : ∑ p, ∏ l, c p l * w p l (t l) - g t =
        ∑ p, (g (node p) - g t) * ∏ l, w p l (t l) := by
      simp only [hprod, sub_mul, Finset.sum_sub_distrib]
      rw [← Finset.mul_sum, hsum, mul_one]
    rw [this]
    calc _ ≤ ∑ p, |(g (node p) - g t) * ∏ l, w p l (t l)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ p, ω * ∏ l, w p l (t l) := by
          refine Finset.sum_le_sum fun p _ => ?_
          rw [abs_mul, abs_of_nonneg (hw0 p)]
          by_cases hz : ∏ l, w p l (t l) = 0
          · simp [hz]
          · refine mul_le_mul_of_nonneg_right ?_ (hw0 p)
            have hd : dist (node p) t < ρ := by
              rw [dist_pi_lt_iff hρ]
              intro l
              rw [dist_comm, Real.dist_eq]
              exact (hw p l _ (Finset.prod_ne_zero_iff.1 hz l (Finset.mem_univ l))).trans hhρ
            exact (hunif hd).le
      _ = ω := by rw [← Finset.mul_sum, hsum, mul_one]

/-- **Main approximation theorem.** A bounded measurable `G ≥ 0` on the orthant supported in
`∑ t ≤ a` is approximated, in the sense of `I`, `J`, `L`, by the functions `F'` allowed in `H3`
with product supports in `∑ t ≤ δ`, for any `δ > a`. -/
theorem approx_IJL {k : ℕ} (hk : 0 < k) {G : (Fin k → ℝ) → ℝ} (hGm : Measurable G) {M a δ : ℝ}
    (hG0 : ∀ t ∈ S0 k, 0 ≤ G t) (hGM : ∀ t ∈ S0 k, G t ≤ M)
    (hs : ∀ t ∈ S0 k, G t ≠ 0 → ∑ l, t l ≤ a) (haδ : a < δ) {η : ℝ} (hη : 0 < η) :
    ∃ (m : ℕ) (F : Fin m → Fin k → ℝ → ℝ),
      (∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l) ∧ ∀ t, 0 ≤ F j l t) ∧
      (∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ) ∧
      |Iq (fun t => ∑ j, ∏ l, deriv (F j l) (t l)) - Iq G| ≤ η ∧
      (∀ i, |Jq (fun t => ∑ j, ∏ l, deriv (F j l) (t l)) i - Jq G i| ≤ η) ∧
      (∀ i i', i ≠ i' →
        |Lq (fun t => ∑ j, ∏ l, deriv (F j l) (t l)) i i' - Lq G i i'| ≤ η) := by
  have hM : 0 ≤ M := (hG0 0 (zero_mem_S0 k)).trans (hGM 0 (zero_mem_S0 k))
  have hSm : MeasurableSet (S0 k) := by rw [S0_eq]; exact measurableSet_SP _
  set R : ℝ := |δ| with hRdef
  have hR : 0 ≤ R := abs_nonneg δ
  have hδR : δ ≤ R := le_abs_self δ
  set K : ℝ := 2 * (M + 1) * (1 + R + R * R) with hK
  have hKpos : 0 < K := by positivity
  have hRk : 0 < R ^ k + 1 := by positivity
  obtain ⟨g, hgc, hgs, hg0, hgM, hgsupp, hgL⟩ := approx_cont hGm hG0 hGM hs
    (show a < (a + δ) / 2 by linarith) (show 0 < η / (2 * K) by positivity)
  set ω : ℝ := min 1 (η / (2 * K * (R ^ k + 1))) with hωdef
  have hω : 0 < ω := lt_min one_pos (by positivity)
  obtain ⟨m, f, hf, hfs, hfg⟩ := approx_grid hk hgc hgs hg0 (show (a + δ) / 2 < δ by linarith)
    hgsupp R hω
  choose b hb using fun j l => (hf j l).2.2
  choose F hF1 hF2 hF3 hF4 hF5 using fun j l => exists_tail (f j l) (hf j l).1 (hf j l).2.1
    (b j l) (hb j l)
  set H : (Fin k → ℝ) → ℝ := fun t => ∑ j, ∏ l, f j l (t l) with hH
  have hle : ∀ t ∈ S0 k, ∑ l, t l ≤ δ → ∀ l, t l ≤ R := fun t ht h l =>
    ((Finset.single_le_sum (f := t) (fun i _ => ht i (Set.mem_univ i))
      (Finset.mem_univ l)).trans h).trans hδR
  have hHsupp : ∀ t ∈ S0 k, H t ≠ 0 → ∑ l, t l ≤ δ := by
    intro t _ hne
    obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact hfs j t fun l => Finset.prod_ne_zero_iff.1 hj l (Finset.mem_univ l)
  have hgsupp' : ∀ t ∈ S0 k, g t ≠ 0 → ∑ l, t l ≤ δ := fun t _ h => by linarith [hgsupp t h]
  have hHg : ∀ t ∈ S0 k, |H t - g t| ≤
      (Set.univ.pi fun _ : Fin k => Set.Icc (0 : ℝ) R).indicator (fun _ => ω) t := by
    intro t ht
    by_cases hbox : ∀ l, t l ≤ R
    · rw [Set.indicator_of_mem fun l _ => ⟨ht l (Set.mem_univ l), hbox l⟩]
      exact hfg t ht hbox
    · have h1 : H t = 0 := by
        by_contra h; exact hbox (hle t ht (hHsupp t ht h))
      have h2 : g t = 0 := by
        by_contra h; exact hbox (hle t ht (hgsupp' t ht h))
      rw [h1, h2, sub_zero, abs_zero]
      exact Set.indicator_nonneg (fun _ _ => hω.le) _
  have hHb : ∀ t ∈ S0 k, |H t| ≤ M + 1 := by
    intro t ht
    have h1 := (hHg t ht).trans (Set.indicator_le_self' (fun _ _ => hω.le) t)
    have h2 : |g t| ≤ M := by rw [abs_of_nonneg (hg0 t)]; exact hgM t
    have h3 : ω ≤ 1 := min_le_left _ _
    have h4 : |H t| ≤ |H t - g t| + |g t| := by
      simpa using abs_add_le (H t - g t) (g t)
    linarith
  have hHm : Measurable H := by
    refine Finset.measurable_sum _ fun j _ => Finset.measurable_prod _ fun l _ => ?_
    exact (hf j l).1.continuous.measurable.comp (measurable_pi_apply l)
  have hHgood : Good (fun _ => False) R (M + 1) H := good_of_simplex hδR hHb hHsupp
  have hGgood : Good (fun _ => False) R (M + 1) G := good_of_simplex (haδ.le.trans hδR)
    (fun t ht => by rw [abs_of_nonneg (hG0 t ht)]; linarith [hGM t ht]) hs
  have hggood : Good (fun _ => False) R (M + 1) g := good_of_simplex hδR
    (fun t ht => by rw [abs_of_nonneg (hg0 t)]; linarith [hgM t]) hgsupp'
  have hHi := integrableOn_of_good hHm hHgood
  have hGi := integrableOn_of_good hGm hGgood
  have hgi := integrableOn_of_good hgc.measurable hggood
  have hbm : MeasurableSet (Set.univ.pi fun _ : Fin k => Set.Icc (0 : ℝ) R) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hvol : volume.real (Set.univ.pi fun _ : Fin k => Set.Icc (0 : ℝ) R) = R ^ k := by
    rw [measureReal_def, volume_pi_pi]; simp [hR]
  have hE1 : ∫ t in S0 k, |H t - g t| ≤ η / (2 * K) := by
    have hfin : volume (Set.univ.pi fun _ : Fin k => Set.Icc (0 : ℝ) R) ≠ ⊤ :=
      (isCompact_univ_pi fun _ => isCompact_Icc).measure_lt_top.ne
    have hind : Integrable ((Set.univ.pi fun _ : Fin k => Set.Icc (0 : ℝ) R).indicator
        fun _ => ω) := (integrable_indicator_iff hbm).2 (integrableOn_const hfin)
    calc ∫ t in S0 k, |H t - g t| ≤ ∫ t in S0 k,
          (Set.univ.pi fun _ : Fin k => Set.Icc (0 : ℝ) R).indicator (fun _ => ω) t :=
          setIntegral_mono_on (hHi.sub hgi).abs hind.integrableOn hSm hHg
      _ ≤ ∫ t, (Set.univ.pi fun _ : Fin k => Set.Icc (0 : ℝ) R).indicator (fun _ => ω) t :=
          setIntegral_le_integral hind (Filter.Eventually.of_forall fun t =>
            Set.indicator_nonneg (fun _ _ => hω.le) t)
      _ = R ^ k * ω := by rw [integral_indicator_const _ hbm, hvol, smul_eq_mul]
      _ ≤ (R ^ k + 1) * (η / (2 * K * (R ^ k + 1))) :=
          mul_le_mul (by linarith) (min_le_right _ _) hω.le hRk.le
      _ = η / (2 * K) := by field_simp
  have hE : ∫ t in S0 k, |H t - G t| ≤ η / K := by
    calc ∫ t in S0 k, |H t - G t| ≤ ∫ t in S0 k, (|H t - g t| + |G t - g t|) := by
          refine setIntegral_mono_on (hHi.sub hGi).abs
            ((hHi.sub hgi).abs.add (hGi.sub hgi).abs) hSm fun t _ => ?_
          have := abs_sub_le (H t) (g t) (G t)
          rwa [abs_sub_comm (g t) (G t)] at this
      _ = (∫ t in S0 k, |H t - g t|) + ∫ t in S0 k, |G t - g t| :=
          integral_add (hHi.sub hgi).abs (hGi.sub hgi).abs
      _ ≤ η / (2 * K) + η / (2 * K) := add_le_add hE1 hgL
      _ = η / K := by field_simp; ring
  have hE0 : 0 ≤ ∫ t in S0 k, |H t - G t| := integral_nonneg fun t => abs_nonneg _
  have hfinal : ∀ c : ℝ, c ≤ K → c * ∫ t in S0 k, |H t - G t| ≤ η := by
    intro c hc
    calc c * ∫ t in S0 k, |H t - G t| ≤ K * (η / K) :=
          (mul_le_mul_of_nonneg_right hc hE0).trans (mul_le_mul_of_nonneg_left hE hKpos.le)
      _ = η := by field_simp
  have hF' : ∀ t ∈ S0 k, (fun t : Fin k → ℝ => ∑ j, ∏ l, deriv (F j l) (t l)) t =
      (-1) ^ k * H t := by
    intro t ht
    simp only [hH, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.prod_congr rfl fun l _ => hF4 j l (t l) (ht l (Set.mem_univ l)),
      Finset.prod_neg]
    simp
  obtain ⟨hI, hJ, hL⟩ := IJL_congr (by rw [← pow_mul, mul_comm, pow_mul]; simp) hF'
  obtain ⟨hI', hJ', hL'⟩ := IJL_lipschitz hR hHgood hGgood hHi hGi
  have hMR : 0 ≤ (M + 1) * R := by positivity
  have hMRR : 0 ≤ (M + 1) * R * R := by positivity
  refine ⟨m, F, fun j l => ⟨hF1 j l, hF2 j l, hF3 j l⟩, ?_, ?_, ?_, ?_⟩
  · intro j t ht hne
    have h1 : ∀ l, ∃ u, t l ≤ u ∧ f j l u ≠ 0 := fun l =>
      hF5 j l (t l) (ht l) (Finset.prod_ne_zero_iff.1 hne l (Finset.mem_univ l))
    choose u hu1 hu2 using h1
    exact (Finset.sum_le_sum fun l _ => hu1 l).trans (hfs j u hu2)
  · rw [hI]; exact hI'.trans (hfinal _ (by rw [hK]; nlinarith))
  · intro i; rw [hJ]; exact (hJ' i).trans (hfinal _ (by rw [hK]; nlinarith))
  · intro i i' hii; rw [hL i i' hii]
    exact (hL' i i' hii).trans (hfinal _ (by rw [hK]; nlinarith))

/-! ### Reduction of `H3` to a non-smooth profile -/

/-- From a bounded measurable profile with strict room in the ratios to the exact `F` of `H3`. -/
theorem smooth_of_profile {k : ℕ} (hk : 0 < k) {G : (Fin k → ℝ) → ℝ} (hGm : Measurable G)
    {M a δ τ c : ℝ} (hτ : 0 < τ) (hc : 0 < c)
    (hG0 : ∀ t ∈ S0 k, 0 ≤ G t) (hGM : ∀ t ∈ S0 k, G t ≤ M)
    (hs : ∀ t ∈ S0 k, G t ≠ 0 → ∑ l, t l ≤ a) (haδ : a < δ) (hI : 0 < Iq G)
    (hJ : ∀ i, (1 - τ / 2) * c * Iq G ≤ Jq G i)
    (hL : ∀ i j, i ≠ j → Lq G i j ≤ (1 + τ / 2) * c ^ 2 * Iq G) :
    ∃ (m : ℕ) (F : Fin m → Fin k → ℝ → ℝ),
      (∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l) ∧ ∀ t, 0 ≤ F j l t) ∧
      (∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ) ∧
      0 < Iq (fun t => ∑ j, ∏ l, deriv (F j l) (t l)) ∧
      (∀ i, (1 - τ) * c * Iq (fun t => ∑ j, ∏ l, deriv (F j l) (t l)) ≤
        Jq (fun t => ∑ j, ∏ l, deriv (F j l) (t l)) i) ∧
      (∀ i i', i ≠ i' → Lq (fun t => ∑ j, ∏ l, deriv (F j l) (t l)) i i' ≤
        (1 + τ) * c ^ 2 * Iq (fun t => ∑ j, ∏ l, deriv (F j l) (t l))) := by
  obtain ⟨η, hη, h1, h2, h3⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ Iq G / 2 ∧
      η * (1 + (1 + τ) * c) ≤ τ / 2 * c * Iq G ∧
      η * (1 + (1 + τ) * c ^ 2) ≤ τ / 2 * c ^ 2 * Iq G := by
    refine ⟨min (Iq G / 2) (min (τ / 2 * c * Iq G / (1 + (1 + τ) * c))
      (τ / 2 * c ^ 2 * Iq G / (1 + (1 + τ) * c ^ 2))), by positivity, min_le_left _ _, ?_, ?_⟩
    · rw [← le_div_iff₀ (by positivity)]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [← le_div_iff₀ (by positivity)]
      exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨m, F, hF, hFs, hI', hJ', hL'⟩ := approx_IJL hk hGm hG0 hGM hs haδ hη
  refine ⟨m, F, hF, hFs, ?_, fun i => ?_, fun i j hij => ?_⟩
  · linarith [(abs_le.1 hI').1]
  · have hx := abs_le.1 hI'
    have hy := abs_le.1 (hJ' i)
    have hz : (1 - τ) * c * (Iq (fun t => ∑ j, ∏ l, deriv (F j l) (t l)) - Iq G) ≤
        (1 + τ) * c * η := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hc]
      have : |1 - τ| ≤ 1 + τ := abs_le.2 ⟨by linarith, by linarith⟩
      gcongr
    linarith [hJ i, hy.1]
  · have hx := abs_le.1 hI'
    have hy := abs_le.1 (hL' i j hij)
    have hz : (1 + τ) * c ^ 2 * (Iq G - η) ≤
        (1 + τ) * c ^ 2 * Iq (fun t => ∑ j, ∏ l, deriv (F j l) (t l)) := by
      gcongr; linarith [hx.1]
    linarith [hL i j hij, hy.2]

def H3 : Prop :=
 ∀ τ : ℝ, 0 < τ → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ δ : ℝ, 0 < δ ∧ δ < τ ∧
 ∃ (m : ℕ) (F : Fin m → Fin k → ℝ → ℝ),
 (∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l) ∧ ∀ t, 0 ≤ F j l t) ∧
 (∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ) ∧
 ∀ I : ℝ, I = (∫ t in Set.univ.pi fun _ => Set.Ici (0 : ℝ), (∑ j, ∏ l, deriv (F j l) (t l)) ^ 2) →
 ∀ J : Fin k → ℝ, (∀ i₀, J i₀ = ∫ t in Set.univ.pi fun i => if i = i₀ then Set.Icc (0 : ℝ) 1 else Set.Ici 0,
  (∫ u in Set.Ici (0 : ℝ), ∑ j, ∏ l, deriv (F j l) (Function.update t i₀ u l)) ^ 2) →
 ∀ L : Fin k → Fin k → ℝ, (∀ i₀ j₀, L i₀ j₀ =
  ∫ t in Set.univ.pi fun i => if i = i₀ ∨ i = j₀ then Set.Icc (0 : ℝ) 1 else Set.Ici 0,
  (∫ u in Set.Ici (0 : ℝ), ∫ v in Set.Ici (0 : ℝ),
   ∑ j, ∏ l, deriv (F j l) (Function.update (Function.update t i₀ u) j₀ v l)) ^ 2) →
 0 < I ∧ (∀ i₀, (1 - τ) * (2 / (k : ℝ)) * I ≤ J i₀) ∧
  (∀ i₀ j₀, i₀ ≠ j₀ → L i₀ j₀ ≤ (1 + τ) * (2 / (k : ℝ)) ^ 2 * I)


/-- The non-smooth variational input (Maynard's profile): for every `ε > 0` and large `k` there is
a bounded measurable `G ≥ 0` supported on the unit simplex with
`J ≥ (1-ε) (log k / k) I` and `L ≤ (1+ε) (log k / k)^2 I`. -/
def ProfileInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ (G : (Fin k → ℝ) → ℝ) (M : ℝ), Measurable G ∧
    (∀ t ∈ S0 k, 0 ≤ G t) ∧ (∀ t ∈ S0 k, G t ≤ M) ∧ (∀ t ∈ S0 k, G t ≠ 0 → ∑ l, t l ≤ 1) ∧
    0 < Iq G ∧ (∀ i, (1 - ε) * (Real.log k / k) * Iq G ≤ Jq G i) ∧
    (∀ i j, i ≠ j → Lq G i j ≤ (1 + ε) * (Real.log k / k) ^ 2 * Iq G)

/-- `H3` follows from the non-smooth profile input. -/
theorem H3_of_profile (h : ProfileInput) : H3 := by
  intro τ hτ
  obtain ⟨k₁, hk₁⟩ := h (τ / 2) (by positivity)
  obtain ⟨k₂, hk₂⟩ := Filter.eventually_atTop.1
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (2 / τ))
  refine ⟨max k₁ (max k₂ 1), fun k hk => ?_⟩
  have hk1 : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk2 : k₂ ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hk3 : 0 < k := ((le_max_right _ _).trans (le_max_right _ _)).trans hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk3
  obtain ⟨G, M, hGm, hG0, hGM, hGs, hI, hJ, hL⟩ := hk₁ k hk1
  have hlog : 2 / τ < Real.log k := hk₂ k hk2
  have hlog0 : 0 < Real.log k := lt_trans (by positivity) hlog
  set s : ℝ := 2 / Real.log k with hs
  have hs0 : 0 < s := by positivity
  have hsτ : s < τ := by
    rw [hs, div_lt_iff₀ hlog0]
    rw [div_lt_iff₀ hτ] at hlog
    linarith
  have hsl : s * (Real.log k / k) = 2 / k := by rw [hs]; field_simp
  have hmem : ∀ t ∈ S0 k, (fun l => t l / s) ∈ S0 k := fun t ht l _ =>
    div_nonneg (ht l (Set.mem_univ l)) hs0.le
  have hsk : 0 < s ^ k := by positivity
  obtain ⟨m, F, hF, hFs, hI', hJ', hL'⟩ := smooth_of_profile hk3
    (G := fun t => G fun l => t l / s)
    (hGm.comp (by fun_prop : Measurable fun (t : Fin k → ℝ) l => t l / s))
    (M := M) (a := s) (δ := (s + τ) / 2) (c := 2 / k) hτ (by positivity)
    (fun t ht => hG0 _ (hmem t ht)) (fun t ht => hGM _ (hmem t ht))
    (fun t ht hne => by
      have := hGs _ (hmem t ht) hne
      rw [← Finset.sum_div, div_le_one hs0] at this
      exact this)
    (by linarith)
    (by rw [Iq_scale G hs0]; positivity)
    (fun i => by
      rw [Iq_scale G hs0, Jq_scale G i hs0]
      calc (1 - τ / 2) * (2 / k) * (s ^ k * Iq G)
          = s ^ (k + 1) * ((1 - τ / 2) * (Real.log k / k) * Iq G) := by rw [← hsl]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hJ i) (by positivity))
    (fun i j hij => by
      rw [Iq_scale G hs0, Lq_scale G hij hs0]
      calc s ^ (k + 2) * Lq G i j
          ≤ s ^ (k + 2) * ((1 + τ / 2) * (Real.log k / k) ^ 2 * Iq G) :=
            mul_le_mul_of_nonneg_left (hL i j hij) (by positivity)
        _ = _ := by rw [← hsl]; ring)
  refine ⟨(s + τ) / 2, by linarith, by linarith, m, F, hF, hFs, ?_⟩
  intro I hIe J hJe L hLe
  have e1 : I = Iq (fun t => ∑ j, ∏ l, deriv (F j l) (t l)) := hIe
  have e2 : ∀ i, J i = Jq (fun t => ∑ j, ∏ l, deriv (F j l) (t l)) i := hJe
  have e3 : ∀ i j, L i j = Lq (fun t => ∑ j, ∏ l, deriv (F j l) (t l)) i j := hLe
  refine ⟨by rw [e1]; exact hI', fun i => by rw [e1, e2]; exact hJ' i, fun i j hij => by
    rw [e1, e3]; exact hL' i j hij⟩

end H3A



namespace MaynardVar
open MeasureTheory Set Filter Topology

/-- General truncated tensor function on the unit simplex. -/
noncomputable def FG (G : ℝ → ℝ) {k : ℕ} (t : Fin k → ℝ) : ℝ :=
  open Classical in if (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1 then ∏ i, G (t i) else 0

/-- Standing assumptions on the one-variable weight. -/
structure Wt (G : ℝ → ℝ) (R : ℝ) : Prop where
  meas : Measurable G
  nn : ∀ u, 0 ≤ G u
  le1 : ∀ u, G u ≤ 1
  supp : ∀ u, u ∉ Icc 0 R → G u = 0

lemma integ {h : ℝ → ℝ} {R : ℝ} (hm : Measurable h) (C : ℝ) (hb : ∀ u ∈ Icc 0 R, |h u| ≤ C)
    (hs : ∀ u, u ∉ Icc 0 R → h u = 0) : Integrable h := by
  have : IntegrableOn h (Icc 0 R) :=
    Measure.integrableOn_of_bounded (M := C) (by simp) hm.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun u hu => hb u hu))
  exact (integrableOn_iff_integrable_of_support_subset (fun u hu => by
    by_contra h; exact hu (hs u h))).1 this

lemma FG_meas {G : ℝ → ℝ} (hG : Measurable G) (k : ℕ) : Measurable (FG G (k := k)) := by
  classical
  unfold FG
  refine Measurable.ite ?_
    (Finset.measurable_prod _ fun i _ => hG.comp (measurable_pi_apply i)) measurable_const
  have h1 : MeasurableSet {t : Fin k → ℝ | ∀ i, 0 ≤ t i} := by
    simp only [ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  exact h1.inter (measurableSet_le
    (show Measurable fun t : Fin k → ℝ => ∑ i, t i by fun_prop) measurable_const)

section one
variable {k : ℕ} (i₀ : Fin k)

lemma sum_upd (t : Fin k → ℝ) (u : ℝ) :
    ∑ i, Function.update t i₀ u i = u + ∑ i ∈ Finset.univ.erase i₀, t i := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
  congr 1
  · simp
  · exact Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]

lemma prod_upd (G : ℝ → ℝ) (t : Fin k → ℝ) (u : ℝ) :
    ∏ i, G (Function.update t i₀ u i) = G u * ∏ i ∈ Finset.univ.erase i₀, G (t i) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀)]
  congr 1
  · simp
  · exact Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]

/-- Fubini with a dummy coordinate in `[0,1]`. -/
lemma fub (Φ : (Fin k → ℝ) → ENNReal) (hΦ : Measurable Φ) :
    ∫⁻ t : Fin k → ℝ, (Icc (0:ℝ) 1).indicator 1 (t i₀) * ∫⁻ u, Φ (Function.update t i₀ u)
      = ∫⁻ t, Φ t := by
  have hI : Measurable fun t : Fin k → ℝ => ∫⁻ u, Φ (Function.update t i₀ u) := by
    refine Measurable.lintegral_prod_right' (f := fun p : (Fin k → ℝ) × ℝ =>
      Φ (Function.update p.1 i₀ p.2)) (hΦ.comp ?_)
    refine measurable_pi_iff.2 fun j => ?_
    by_cases h : j = i₀
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply j).comp measurable_fst
  have hm : Measurable fun t : Fin k → ℝ => (Icc (0:ℝ) 1).indicator (1 : ℝ → ENNReal) (t i₀) :=
    (measurable_one.indicator measurableSet_Icc).comp (measurable_pi_apply i₀)
  rw [volume_pi, lintegral_eq_lmarginal_univ (0 : Fin k → ℝ),
    lintegral_eq_lmarginal_univ (0 : Fin k → ℝ),
    lmarginal_erase' (fun t : Fin k → ℝ => (Icc (0:ℝ) 1).indicator (1 : ℝ → ENNReal) (t i₀) *
      ∫⁻ u, Φ (Function.update t i₀ u)) (hm.mul hI) (Finset.mem_univ i₀),
    lmarginal_erase' _ hΦ (Finset.mem_univ i₀)]
  congr 1
  funext t
  simp only [Function.update_self, Function.update_idem]
  rw [lintegral_mul_const _ (measurable_one.indicator measurableSet_Icc),
    lintegral_indicator_one measurableSet_Icc]
  simp

lemma integral_le_toReal {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ∫ x, f x ∂μ ≤ (∫⁻ x, ENNReal.ofReal (f x) ∂μ).toReal := by
  by_cases h : AEStronglyMeasurable f μ
  · rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf) h]
  · rw [integral_undef (fun h' => h h'.1)]; exact ENNReal.toReal_nonneg

lemma ofReal_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : ∀ x, 0 ≤ f x) : ENNReal.ofReal (∫ x, f x ∂μ) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂μ :=
  (ENNReal.ofReal_le_ofReal (integral_le_toReal hf)).trans ENNReal.ofReal_toReal_le

end one

section J
variable {G : ℝ → ℝ} {R : ℝ} {k : ℕ}

/-- weights: dummy coordinate gets `1_[0,1]`, the others `G^2`. -/
noncomputable def w (G : ℝ → ℝ) (i₀ i : Fin k) : ℝ → ℝ :=
  if i = i₀ then (Icc (0:ℝ) 1).indicator 1 else fun x => G x ^ 2

lemma w_nn (i₀ i : Fin k) (x : ℝ) : 0 ≤ w G i₀ i x := by
  unfold w; split_ifs
  · exact indicator_nonneg (fun _ _ => by simp) _
  · positivity

lemma w_int_poly (hG : Wt G R) (i₀ i : Fin k) (p : ℝ → ℝ) (hp : Continuous p) :
    Integrable fun x => w G i₀ i x * p x := by
  unfold w; split_ifs
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      hp.continuousOn
    refine integ (R := 1) ((measurable_one.indicator measurableSet_Icc).mul hp.measurable) C ?_ ?_
    · intro u hu; simpa [hu] using hC u hu
    · intro u hu; simp [indicator_of_notMem hu]
  · obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := R)).exists_bound_of_continuousOn
      hp.continuousOn
    refine integ (R := R) ((hG.meas.pow_const 2).mul hp.measurable) C ?_ ?_
    · intro u hu
      rw [abs_mul, abs_of_nonneg (sq_nonneg (G u))]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (hG.nn u) (hG.le1 u))).trans (hC u hu)
    · intro u hu; simp [hG.supp u hu]

/-- first and mixed moments of the product weight -/
lemma w_prod (hG : Wt G R) (i₀ : Fin k) (γ m v : ℝ) (hγ : ∫ u, G u ^ 2 = γ)
    (hm : ∫ u, G u ^ 2 * (u - m) = 0) (hv : ∫ u, G u ^ 2 * (u - m) ^ 2 ≤ v * γ) :
    (Integrable fun t : Fin k → ℝ => ∏ l, w G i₀ l (t l)) ∧
    (∫ t : Fin k → ℝ, ∏ l, w G i₀ l (t l) = γ ^ (k-1)) ∧
    ∀ i ≠ i₀, ∀ j ≠ i₀,
      (Integrable fun t : Fin k → ℝ => (∏ l, w G i₀ l (t l)) * ((t i - m) * (t j - m))) ∧
      ∫ t : Fin k → ℝ, (∏ l, w G i₀ l (t l)) * ((t i - m) * (t j - m))
        ≤ if i = j then v * γ ^ (k-1) else 0 := by
  have hγ0 : 0 ≤ γ := hγ ▸ integral_nonneg fun u => sq_nonneg _
  have hw0 : ∫ x, w G i₀ i₀ x = 1 := by
    simp [w, integral_indicator_one measurableSet_Icc]
  have hw1 : ∀ l ≠ i₀, ∫ x, w G i₀ l x = γ := fun l hl => by simpa [w, hl] using hγ
  refine ⟨Integrable.fintype_prod fun l => by
      simpa using w_int_poly hG i₀ l 1 continuous_one, ?_, ?_⟩
  · rw [integral_fintype_prod_volume_eq_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), hw0,
      Finset.prod_congr rfl fun l hl => hw1 l (Finset.ne_of_mem_erase hl)]
    simp
  · intro i hi j hj
    let f : Fin k → ℝ → ℝ := fun l x =>
      w G i₀ l x * ((if l = i then x - m else 1) * (if l = j then x - m else 1))
    have hf : ∀ t : Fin k → ℝ, (∏ l, w G i₀ l (t l)) * ((t i - m) * (t j - m))
        = ∏ l, f l (t l) := fun t => by
      simp only [f, Finset.prod_mul_distrib]
      simp
    simp_rw [hf]
    refine ⟨Integrable.fintype_prod fun l => w_int_poly hG i₀ l _ (by split_ifs <;> fun_prop), ?_⟩
    rw [integral_fintype_prod_volume_eq_prod]
    split_ifs with hij
    · subst hij
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨Ne.symm hi, Finset.mem_univ i₀⟩)]
      have e1 : ∫ x, f i x ≤ v * γ := by
        refine le_trans (le_of_eq ?_) hv
        simp [f, w, hi, sq]
      have e2 : ∫ x, f i₀ x = 1 := by simpa [f, Ne.symm hi] using hw0
      have e3 : ∏ l ∈ (Finset.univ.erase i).erase i₀, ∫ x, f l x = γ ^ (k-2) := by
        rw [Finset.prod_congr rfl (g := fun _ => γ) fun l hl => by
          have h1 := Finset.ne_of_mem_erase hl
          have h2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)
          simpa [f, h2] using hw1 l h1]
        rw [Finset.prod_const, Finset.card_erase_of_mem (by simp [Ne.symm hi]),
          Finset.card_erase_of_mem (Finset.mem_univ _)]
        simp [Nat.sub_sub]
      have hk : k - 1 = (k - 2) + 1 := by
        have : i.val ≠ i₀.val := fun h => hi (Fin.ext h)
        omega
      rw [e2, e3, one_mul, hk, pow_succ]
      calc _ ≤ (v * γ) * γ ^ (k-2) := mul_le_mul_of_nonneg_right e1 (by positivity)
        _ = _ := by ring
    · refine le_of_eq (Finset.prod_eq_zero (Finset.mem_univ i) ?_)
      rw [← hm]
      simp [f, w, hi, hij]

lemma FG_upd (hG : Wt G R) (i₀ : Fin k) (t : Fin k → ℝ) (ht : ∀ i ≠ i₀, 0 ≤ t i) (u : ℝ) :
    FG G (Function.update t i₀ u) = (∏ i ∈ Finset.univ.erase i₀, G (t i)) *
      (G u * if u ≤ 1 - ∑ i ∈ Finset.univ.erase i₀, t i then 1 else 0) := by
  unfold FG
  rw [sum_upd, prod_upd]
  by_cases hu : 0 ≤ u
  · have : ∀ i, 0 ≤ Function.update t i₀ u i := fun i => by
      by_cases h : i = i₀
      · subst h; simpa
      · simpa [h] using ht i h
    simp only [this, implies_true, true_and, le_sub_iff_add_le]
    split_ifs <;> ring
  · have : G u = 0 := hG.supp u fun h => hu h.1
    simp [this]

lemma J_lower (hG : Wt G R) (i₀ : Fin k) (b γ m v c : ℝ) (hb : ∫ u, G u = b)
    (hγ : ∫ u, G u ^ 2 = γ)
    (hm : ∫ u, G u ^ 2 * (u - m) = 0) (hv : ∫ u, G u ^ 2 * (u - m) ^ 2 ≤ v * γ)
    (hc : 0 < c) (hcm : c ≤ 1 - R - (k-1 : ℕ) * m) :
    b ^ 2 * (γ ^ (k-1) * (1 - (k-1 : ℕ) * v / c ^ 2)) ≤
      ∫ t in Set.univ.pi fun i => if i = i₀ then Set.Icc (0 : ℝ) 1 else Set.Ici 0,
        (∫ u in Set.Ici (0 : ℝ), FG G (Function.update t i₀ u)) ^ 2 := by
  obtain ⟨hP, hP1, hP2⟩ := w_prod hG i₀ γ m v hγ hm hv
  set S : Set (Fin k → ℝ) := Set.univ.pi fun i => if i = i₀ then Set.Icc (0 : ℝ) 1 else Set.Ici 0
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun i => by
    split_ifs
    exacts [measurableSet_Icc, measurableSet_Ici]
  let E := (Finset.univ : Finset (Fin k)).erase i₀
  let P : (Fin k → ℝ) → ℝ := fun t => ∏ l, w G i₀ l (t l)
  let φ : ℝ → ℝ := fun x => ∫ u, G u * if u ≤ x then 1 else 0
  have hGi : Integrable G := integ hG.meas 1
    (fun u _ => by rw [abs_of_nonneg (hG.nn u)]; exact hG.le1 u) hG.supp
  have hGix : ∀ x : ℝ, Integrable fun u => G u * if u ≤ x then (1:ℝ) else 0 := fun x =>
    integ (R := R) (hG.meas.mul (Measurable.ite measurableSet_Iic measurable_const measurable_const))
      1 (fun u _ => by split_ifs <;> simp [abs_of_nonneg (hG.nn u), hG.le1 u])
      (fun u hu => by simp [hG.supp u hu])
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => integral_nonneg fun u => by
    have := hG.nn u
    show 0 ≤ G u * _
    split_ifs <;> simp [this]
  have hφb : ∀ x, φ x ≤ b := fun x => hb ▸ integral_mono (hGix x) hGi fun u => by
    have := hG.nn u
    show G u * _ ≤ _
    split_ifs <;> simp [this]
  have hφR : ∀ x, R ≤ x → φ x = b := fun x hx => by
    rw [← hb]; refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    show G u * _ = _
    by_cases hu : u ∈ Icc 0 R
    · simp [hu.2.trans hx]
    · simp [hG.supp u hu]
  have hφm : Measurable φ := by
    refine Monotone.measurable fun x y hxy => integral_mono (hGix x) (hGix y) fun u => ?_
    have := hG.nn u
    show G u * _ ≤ G u * _
    split_ifs with h1 h2 <;> simp [this]
    exact absurd (h1.trans hxy) h2
  have hb0 : 0 ≤ b := (hφ0 0).trans (hφb 0)
  -- the inner integral
  have hin : ∀ t ∈ S, (∫ u in Set.Ici (0 : ℝ), FG G (Function.update t i₀ u)) ^ 2
      = P t * φ (1 - ∑ i ∈ E, t i) ^ 2 := by
    intro t ht
    have ht' : ∀ i ≠ i₀, 0 ≤ t i := fun i hi => by simpa [hi] using ht i (mem_univ i)
    have ht0 : t i₀ ∈ Icc (0:ℝ) 1 := by simpa using ht i₀ (mem_univ i₀)
    simp_rw [FG_upd hG i₀ t ht']
    rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      simp [hG.supp u fun h => hu h.1], mul_pow]
    congr 1
    show _ = ∏ l, _
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i₀), ← Finset.prod_pow]
    have : w G i₀ i₀ (t i₀) = 1 := by simp [w, indicator_of_mem ht0]
    rw [this, one_mul]
    exact Finset.prod_congr rfl fun i hi => by simp [w, Finset.ne_of_mem_erase hi]
  have hPS : ∀ t ∉ S, P t = 0 := by
    intro t ht
    simp only [S, Set.mem_univ_pi, not_forall] at ht
    obtain ⟨i, hi⟩ := ht
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    unfold w
    split_ifs with h
    · rw [if_pos h] at hi; exact indicator_of_notMem hi _
    · rw [if_neg h] at hi; simp [hG.supp _ fun h' => hi h'.1]
  rw [setIntegral_congr_fun hS hin, setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
    simp [hPS t ht]]
  have hP0 : ∀ t, 0 ≤ P t := fun t => Finset.prod_nonneg fun l _ => w_nn i₀ l _
  have hint : Integrable fun t => P t * φ (1 - ∑ i ∈ E, t i) ^ 2 := by
    refine (hP.mul_const (b^2)).mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact hP.1.mul ((hφm.comp (by fun_prop)).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hP0 t) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hφ0 _) (hφb _) 2) (hP0 t)
  -- quadratic truncation
  let Q : (Fin k → ℝ) → ℝ := fun t => ∑ i ∈ E, ∑ j ∈ E, P t * ((t i - m) * (t j - m))
  have hQeq : ∀ t, Q t = P t * (∑ i ∈ E, (t i - m)) ^ 2 := fun t => by
    simp only [Q]
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]
  have hQi : Integrable Q := integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj =>
    (hP2 i (Finset.ne_of_mem_erase hi) j (Finset.ne_of_mem_erase hj)).1
  have hQ : ∫ t, Q t ≤ (k-1 : ℕ) * (v * γ ^ (k-1)) := by
    show ∫ t, ∑ i ∈ E, ∑ j ∈ E, P t * ((t i - m) * (t j - m)) ≤ _
    rw [integral_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj =>
      (hP2 i (Finset.ne_of_mem_erase hi) j (Finset.ne_of_mem_erase hj)).1]
    calc _ ≤ ∑ i ∈ E, v * γ ^ (k-1) := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [integral_finsetSum _ fun j hj =>
            (hP2 i (Finset.ne_of_mem_erase hi) j (Finset.ne_of_mem_erase hj)).1]
          refine (Finset.sum_le_sum fun j hj =>
            (hP2 i (Finset.ne_of_mem_erase hi) j (Finset.ne_of_mem_erase hj)).2).trans ?_
          simp [hi]
      _ = _ := by simp [E]
  have key : ∀ t, b ^ 2 * (P t - Q t / c ^ 2) ≤ P t * φ (1 - ∑ i ∈ E, t i) ^ 2 := by
    intro t
    rw [hQeq]
    by_cases h : R ≤ 1 - ∑ i ∈ E, t i
    · rw [hφR _ h]
      have : 0 ≤ P t * (∑ i ∈ E, (t i - m)) ^ 2 / c ^ 2 := by have := hP0 t; positivity
      nlinarith [sq_nonneg b]
    · have h1 : c ≤ ∑ i ∈ E, (t i - m) := by
        rw [Finset.sum_sub_distrib]; simp [E] at h ⊢; linarith
      have h2 : 1 ≤ (∑ i ∈ E, (t i - m)) ^ 2 / c ^ 2 := by
        rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ hc.le h1 2
      have h3 : P t - P t * (∑ i ∈ E, (t i - m)) ^ 2 / c ^ 2 ≤ 0 := by
        rw [mul_div_assoc]; nlinarith [hP0 t]
      have h4 := mul_nonneg (hP0 t) (sq_nonneg (φ (1 - ∑ i ∈ E, t i)))
      nlinarith [sq_nonneg b]
  have := integral_mono ((hP.sub (hQi.div_const (c^2))).const_mul (b^2)) hint key
  refine le_trans ?_ this
  simp only [Pi.sub_apply]
  rw [integral_const_mul, integral_sub hP (hQi.div_const _), hP1, integral_div]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg b)
  have : (∫ t, Q t) / c ^ 2 ≤ (k-1 : ℕ) * (v * γ ^ (k-1)) / c ^ 2 := by gcongr
  calc _ = γ ^ (k-1) - (k-1 : ℕ) * (v * γ ^ (k-1)) / c ^ 2 := by ring
    _ ≤ _ := by linarith

lemma I_bounds (hG : Wt G R) (γ : ℝ) (hγ : ∫ u, G u ^ 2 = γ) :
    Integrable (fun t : Fin k → ℝ => FG G t ^ 2) ∧
    ∫ t in Set.univ.pi fun _ : Fin k => Set.Ici (0 : ℝ), FG G t ^ 2 = ∫ t : Fin k → ℝ, FG G t ^ 2 ∧
    ∫ t : Fin k → ℝ, FG G t ^ 2 ≤ γ ^ k := by
  have hg2 : Integrable fun u => G u ^ 2 := integ (R := R) (hG.meas.pow_const 2) 1
    (fun u _ => by rw [abs_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (hG.nn u) (hG.le1 u))
    (fun u hu => by simp [hG.supp u hu])
  have hp : Integrable fun t : Fin k → ℝ => ∏ i, G (t i) ^ 2 := Integrable.fintype_prod fun _ => hg2
  have hle : ∀ t : Fin k → ℝ, FG G t ^ 2 ≤ ∏ i, G (t i) ^ 2 := fun t => by
    unfold FG
    split_ifs
    · rw [Finset.prod_pow]
    · simpa using Finset.prod_nonneg fun i _ => sq_nonneg (G (t i))
  have hi : Integrable (fun t : Fin k → ℝ => FG G t ^ 2) :=
    hp.mono' ((FG_meas hG.meas k).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hle t)
  refine ⟨hi, setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => ?_, ?_⟩
  · have : ¬ ∀ i, 0 ≤ t i := fun h => ht fun i _ => h i
    simp [FG, this]
  · refine (integral_mono hi hp hle).trans (le_of_eq ?_)
    rw [integral_fintype_prod_volume_eq_pow (fun u => G u ^ 2), hγ]; simp

lemma I_pos (hG : Wt G R) (hR : 0 < R) (hp : ∀ u ∈ Icc 0 R, 0 < G u) :
    0 < ∫ t : Fin k → ℝ, FG G t ^ 2 := by
  obtain ⟨hi, -, -⟩ := I_bounds (k := k) hG _ rfl
  rw [integral_pos_iff_support_of_nonneg (fun t => sq_nonneg _) hi]
  let r := min R (1 / (k + 1 : ℝ))
  have hr : 0 < r := lt_min hR (by positivity)
  have hsub : (Set.univ.pi fun _ : Fin k => Ioo 0 r) ⊆
      Function.support fun t : Fin k → ℝ => FG G t ^ 2 := by
    intro t ht
    have ht' : ∀ i, t i ∈ Ioo 0 r := fun i => ht i (mem_univ i)
    have hs : ∑ i, t i ≤ 1 := by
      calc _ ≤ ∑ _i : Fin k, (1 / (k + 1 : ℝ)) :=
            Finset.sum_le_sum fun i _ => (ht' i).2.le.trans (min_le_right _ _)
        _ = k / (k + 1 : ℝ) := by simp [div_eq_mul_inv]
        _ ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have : FG G t = ∏ i, G (t i) := by
      unfold FG; rw [if_pos ⟨fun i => (ht' i).1.le, hs⟩]
    simp only [Function.mem_support, this]
    exact pow_ne_zero _ (Finset.prod_pos fun i _ =>
      hp _ ⟨(ht' i).1.le, (ht' i).2.le.trans (min_le_left _ _)⟩).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [volume_pi_pi]
  rw [pos_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  simpa using hr

end J
section L
variable {G : ℝ → ℝ} {R : ℝ} {k : ℕ}

lemma cut_int (hG : Wt G R) (n : ℕ) (hn : n ≠ 0) {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ)
    (hC : ∀ u, 0 ≤ u → |f u| ≤ C) : Integrable fun u => G u ^ n * f u := by
  refine integ (R := R) ((hG.meas.pow_const n).mul hf) C (fun u hu => ?_) (fun u hu => ?_)
  · rw [abs_mul, abs_of_nonneg (pow_nonneg (hG.nn u) n)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (hG.nn u) (hG.le1 u))).trans (hC u hu.1)
  · simp [hG.supp u hu, hn]

/-- the cut-off `1_{u ≤ x}` -/
noncomputable def ct (x u : ℝ) : ℝ := if u ≤ x then 1 else 0

lemma ct_nn (x u : ℝ) : 0 ≤ ct x u := by unfold ct; split_ifs <;> simp
lemma ct_le (x u : ℝ) : ct x u ≤ 1 := by unfold ct; split_ifs <;> simp
lemma ct_meas (x : ℝ) : Measurable (ct x) :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const
lemma ct_mono {x y : ℝ} (h : x ≤ y) (u : ℝ) : ct x u ≤ ct y u := by
  unfold ct; split_ifs with h1 h2
  · exact le_rfl
  · exact absurd (h1.trans h) h2
  · simp
  · exact le_rfl

/-- Chebyshev plus Cauchy-Schwarz: if `(∫_0^x G)^2 ≤ Λ ∫_0^x G^2` then the same holds with an
antitone factor `f` supported on `u ≤ x`. -/
lemma antitone_cs (hG : Wt G R) (a : ℝ) (ha : 0 < a) (hp : ∀ u, G u = (1 + a * u) * G u ^ 2)
    (Λ x : ℝ) (hΛ : (∫ u, G u * ct x u) ^ 2 ≤ Λ * ∫ u, G u ^ 2 * ct x u)
    (f : ℝ → ℝ) (hf : Antitone f) (hf0 : ∀ u, 0 ≤ f u) (hfx : ∀ u, x < u → f u = 0) :
    (∫ u, G u * f u) ^ 2 ≤ Λ * ∫ u, G u ^ 2 * f u ^ 2 := by
  have hfb : ∀ u, 0 ≤ u → |f u| ≤ f 0 := fun u hu => by rw [abs_of_nonneg (hf0 u)]; exact hf hu
  have hfct : ∀ u, f u * ct x u = f u := fun u => by
    unfold ct; split_ifs with h
    · simp
    · simp [hfx u (not_le.1 h)]
  have hcb : ∀ u, 0 ≤ u → |ct x u| ≤ 1 := fun u _ => by rw [abs_of_nonneg (ct_nn x u)]; exact ct_le x u
  have i1 : Integrable fun u => G u * f u := by
    simpa using cut_int hG 1 one_ne_zero hf.measurable _ hfb
  have i2 : Integrable fun u => G u ^ 2 * f u := cut_int hG 2 two_ne_zero hf.measurable _ hfb
  have i3 : Integrable fun u => G u ^ 2 * f u ^ 2 :=
    cut_int hG 2 two_ne_zero (hf.measurable.pow_const 2) (f 0 ^ 2) fun u hu => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hfb u hu) 2
  have i4 : Integrable fun u => G u * ct x u := by
    simpa using cut_int hG 1 one_ne_zero (ct_meas x) 1 hcb
  have i5 : Integrable fun u => G u ^ 2 * ct x u := cut_int hG 2 two_ne_zero (ct_meas x) 1 hcb
  set M := ∫ u, G u * ct x u
  set K := ∫ u, G u ^ 2 * ct x u
  set B := ∫ u, G u ^ 2 * f u
  set C := ∫ u, G u ^ 2 * f u ^ 2
  have hK : 0 ≤ K := integral_nonneg fun u => mul_nonneg (sq_nonneg _) (ct_nn x u)
  have hC : 0 ≤ C := integral_nonneg fun u => by positivity
  have hX : 0 ≤ ∫ u, G u * f u := integral_nonneg fun u => mul_nonneg (hG.nn u) (hf0 u)
  rcases hK.eq_or_lt with hK0 | hK0
  · have hM : M = 0 := by rw [← hK0, mul_zero] at hΛ; exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm hΛ (sq_nonneg _))
    have : ∫ u, G u * f u ≤ 0 := by
      calc _ ≤ ∫ u, f 0 * (G u * ct x u) := integral_mono i1 (i4.const_mul _) fun u => by
            show G u * f u ≤ f 0 * (G u * ct x u)
            by_cases hu : 0 ≤ u
            · have h1 := hf hu
              rw [← hfct u]
              have := mul_le_mul_of_nonneg_right h1 (mul_nonneg (hG.nn u) (ct_nn x u))
              linarith
            · simp [hG.supp u fun h => hu h.1]
        _ = 0 := by rw [integral_const_mul]; show f 0 * M = 0; rw [hM, mul_zero]
    have h0 : ∫ u, G u * f u = 0 := le_antisymm this hX
    -- C = 0 is not needed: need 0 ≤ Λ * C
    have hC0 : C = 0 := by
      refine le_antisymm ?_ hC
      calc C ≤ ∫ u, f 0 ^ 2 * (G u ^ 2 * ct x u) := integral_mono i3 (i5.const_mul _) fun u => by
            show G u ^ 2 * f u ^ 2 ≤ f 0 ^ 2 * (G u ^ 2 * ct x u)
            by_cases hu : 0 ≤ u
            · have h1 := pow_le_pow_left₀ (hf0 u) (hf hu) 2
              have h2 : f u ^ 2 = f u ^ 2 * ct x u := by rw [sq, mul_assoc, hfct]
              rw [h2]
              have := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg (G u)) (ct_nn x u))
              linarith
            · simp [hG.supp u fun h => hu h.1]
        _ = 0 := by rw [integral_const_mul]; show f 0 ^ 2 * K = 0; rw [← hK0, mul_zero]
    rw [h0, hC0]; simp
  · let p := M / K
    let u0 := (p - 1) / a
    have hpu : 1 + a * u0 = p := by simp only [u0]; field_simp; ring
    have h1 : ∫ u, G u * f u ≤ p * B := by
      have hpt : ∀ u, G u * f u - p * (G u ^ 2 * f u)
          - f u0 * (G u * ct x u - p * (G u ^ 2 * ct x u)) ≤ 0 := fun u => by
        have h2 : (u - u0) * (f u - f u0) ≤ 0 := by
          rcases le_total u u0 with h | h
          · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hf h])
          · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [hf h])
        have h3 : G u * f u - p * (G u ^ 2 * f u)
          - f u0 * (G u * ct x u - p * (G u ^ 2 * ct x u))
            = (a * (G u ^ 2 * ct x u)) * ((u - u0) * (f u - f u0)) := by
          rw [← hpu]
          have h4 := hp u
          have h5 := hfct u
          linear_combination (f u - f u0 * ct x u) * h4 - (a * (u - u0) * G u ^ 2) * h5
        rw [h3]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg ha.le (mul_nonneg (sq_nonneg _) (ct_nn x u))) h2
      have := integral_nonpos (μ := volume) hpt
      have j1 : Integrable fun u => G u * f u - p * (G u ^ 2 * f u) := i1.sub (i2.const_mul _)
      have j2 : Integrable fun u => G u * ct x u - p * (G u ^ 2 * ct x u) := i4.sub (i5.const_mul _)
      rw [integral_sub j1 (j2.const_mul _),
        integral_sub i1 (i2.const_mul _), integral_const_mul, integral_const_mul,
        integral_sub i4 (i5.const_mul _), integral_const_mul] at this
      have hz : M - p * K = 0 := by simp only [p]; field_simp; ring
      change _ - p * B - f u0 * (M - p * K) ≤ 0 at this
      rw [hz] at this; linarith
    have h2 : B ^ 2 ≤ K * C := by
      let s := B / K
      have : 0 ≤ ∫ u, (G u ^ 2 * f u ^ 2 - 2 * s * (G u ^ 2 * f u) + s ^ 2 * (G u ^ 2 * ct x u)) :=
        integral_nonneg fun u => by
          have h5 := hfct u
          have h6 : f u ^ 2 * ct x u = f u ^ 2 := by rw [sq, mul_assoc, h5]
          show 0 ≤ G u ^ 2 * f u ^ 2 - 2 * s * (G u ^ 2 * f u) + s ^ 2 * (G u ^ 2 * ct x u)
          have : G u ^ 2 * f u ^ 2 - 2 * s * (G u ^ 2 * f u) + s ^ 2 * (G u ^ 2 * ct x u)
            = (G u ^ 2 * ct x u) * (f u - s) ^ 2 := by
              linear_combination (- G u ^ 2) * h6 + (2 * s * G u ^ 2) * h5
          rw [this]
          exact mul_nonneg (mul_nonneg (sq_nonneg _) (ct_nn x u)) (sq_nonneg _)
      have i6 : Integrable fun u => G u ^ 2 * f u ^ 2 - 2 * s * (G u ^ 2 * f u) :=
        i3.sub (i2.const_mul _)
      rw [integral_add i6 (i5.const_mul _),
        integral_sub i3 (i2.const_mul _), integral_const_mul, integral_const_mul] at this
      change 0 ≤ C - 2 * s * B + s ^ 2 * K at this
      have e : C - 2 * s * B + s ^ 2 * K = (K * C - B ^ 2) / K := by
        simp only [s]; field_simp; ring
      rw [e, le_div_iff₀ hK0] at this; linarith
    calc (∫ u, G u * f u) ^ 2 ≤ (p * B) ^ 2 := pow_le_pow_left₀ hX h1 2
      _ = p ^ 2 * B ^ 2 := by ring
      _ ≤ p ^ 2 * (K * C) := by gcongr
      _ = M ^ 2 / K * C := by simp only [p]; field_simp
      _ ≤ Λ * C := by
          gcongr; rw [div_le_iff₀ hK0]; exact hΛ

/-- the two-variable bound -/
lemma two_dim (hG : Wt G R) (a : ℝ) (ha : 0 < a) (hp : ∀ u, G u = (1 + a * u) * G u ^ 2)
    (Λ : ℝ) (hΛ0 : 0 ≤ Λ) (hΛ : ∀ x, (∫ u, G u * ct x u) ^ 2 ≤ Λ * ∫ u, G u ^ 2 * ct x u) (x : ℝ) :
    (∫ u, G u * ∫ v, G v * ct (x - u) v) ^ 2 ≤
      Λ ^ 2 * ∫ u, G u ^ 2 * ∫ v, G v ^ 2 * ct (x - u) v := by
  have hcb : ∀ x u, 0 ≤ u → |ct x u| ≤ 1 := fun x u _ => by
    rw [abs_of_nonneg (ct_nn x u)]; exact ct_le x u
  have i4 : ∀ x, Integrable fun u => G u * ct x u := fun x => by
    simpa using cut_int hG 1 one_ne_zero (ct_meas x) 1 (hcb x)
  have i5 : ∀ x, Integrable fun u => G u ^ 2 * ct x u := fun x =>
    cut_int hG 2 two_ne_zero (ct_meas x) 1 (hcb x)
  let H : ℝ → ℝ := fun y => ∫ v, G v * ct y v
  let K : ℝ → ℝ := fun y => ∫ v, G v ^ 2 * ct y v
  have hH : Monotone H := fun y z hyz => integral_mono (i4 y) (i4 z) fun v =>
    mul_le_mul_of_nonneg_left (ct_mono hyz v) (hG.nn v)
  have hK : Monotone K := fun y z hyz => integral_mono (i5 y) (i5 z) fun v =>
    mul_le_mul_of_nonneg_left (ct_mono hyz v) (sq_nonneg _)
  have hK0 : ∀ y, 0 ≤ K y := fun y => integral_nonneg fun v => mul_nonneg (sq_nonneg _) (ct_nn y v)
  have hH0 : ∀ y, 0 ≤ H y := fun y => integral_nonneg fun v => mul_nonneg (hG.nn v) (ct_nn y v)
  have hHn : ∀ y < 0, H y = 0 := fun y hy => by
    refine (integral_congr_ae (Eventually.of_forall fun v => ?_)).trans (integral_zero ℝ ℝ)
    show G v * ct y v = 0
    by_cases hv : 0 ≤ v
    · have : ct y v = 0 := by unfold ct; rw [if_neg]; linarith
      rw [this, mul_zero]
    · simp [hG.supp v fun h => hv h.1]
  have hanti : Antitone fun u => H (x - u) := fun u v huv => hH (by linarith)
  have hantiK : Antitone fun u => K (x - u) := fun u v huv => hK (by linarith)
  have step := antitone_cs hG a ha hp Λ x (hΛ x) (fun u => H (x - u)) hanti (fun u => hH0 _)
    (fun u hu => hHn _ (by linarith))
  refine step.trans ?_
  have : ∫ u, G u ^ 2 * H (x - u) ^ 2 ≤ Λ * ∫ u, G u ^ 2 * K (x - u) := by
    rw [← integral_const_mul]
    refine integral_mono ?_ ?_ fun u => ?_
    · exact cut_int hG 2 two_ne_zero (hanti.measurable.pow_const 2) (H x ^ 2) fun u hu => by
        rw [abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hH0 _) (hH (by linarith)) 2
    · exact (cut_int hG 2 two_ne_zero hantiK.measurable (K x) fun u hu => by
        rw [abs_of_nonneg (hK0 _)]
        exact hK (by linarith)).const_mul Λ
    · have := mul_le_mul_of_nonneg_left (hΛ (x - u)) (sq_nonneg (G u))
      show G u ^ 2 * H (x - u) ^ 2 ≤ Λ * (G u ^ 2 * K (x - u))
      calc _ ≤ G u ^ 2 * (Λ * K (x - u)) := this
        _ = _ := by ring
  calc _ ≤ Λ * (Λ * ∫ u, G u ^ 2 * K (x - u)) := mul_le_mul_of_nonneg_left this hΛ0
    _ = _ := by ring

lemma FG_upd2 (hG : Wt G R) (i₀ j₀ : Fin k) (hij : i₀ ≠ j₀) (t : Fin k → ℝ)
    (ht : ∀ i, 0 ≤ t i) (u v : ℝ) :
    FG G (Function.update (Function.update t i₀ u) j₀ v) =
      (∏ i ∈ (Finset.univ.erase j₀).erase i₀, G (t i)) *
      (G u * (G v * ct (1 - ∑ i ∈ (Finset.univ.erase j₀).erase i₀, t i - u) v)) := by
  by_cases hu : 0 ≤ u
  · rw [FG_upd hG j₀ _ (fun i _ => by
      by_cases h : i = i₀
      · subst h; simpa using hu
      · simpa [h] using ht i)]
    have hm : i₀ ∈ Finset.univ.erase j₀ := Finset.mem_erase.2 ⟨hij, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hm, ← Finset.add_sum_erase _ _ hm]
    have e1 : ∏ i ∈ (Finset.univ.erase j₀).erase i₀, G (Function.update t i₀ u i)
        = ∏ i ∈ (Finset.univ.erase j₀).erase i₀, G (t i) :=
      Finset.prod_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
    have e2 : ∑ i ∈ (Finset.univ.erase j₀).erase i₀, Function.update t i₀ u i
        = ∑ i ∈ (Finset.univ.erase j₀).erase i₀, t i :=
      Finset.sum_congr rfl fun i hi => by simp [Finset.ne_of_mem_erase hi]
    rw [e1, e2, Function.update_self, ct, show ∀ s : ℝ, 1 - (u + s) = 1 - s - u from fun s => by ring]
    ring
  · have h0 : G u = 0 := hG.supp u fun h => hu h.1
    unfold FG
    rw [if_neg fun h => hu (by simpa [hij] using h.1 i₀), h0]; simp

lemma L_upper (hG : Wt G R) (a : ℝ) (ha : 0 < a) (hp : ∀ u, G u = (1 + a * u) * G u ^ 2)
    (Λ : ℝ) (hΛ0 : 0 ≤ Λ) (hΛ : ∀ x, (∫ u, G u * ct x u) ^ 2 ≤ Λ * ∫ u, G u ^ 2 * ct x u)
    (i₀ j₀ : Fin k) (hij : i₀ ≠ j₀) :
    (∫ t in Set.univ.pi fun i => if i = i₀ ∨ i = j₀ then Set.Icc (0 : ℝ) 1 else Set.Ici 0,
      (∫ u in Set.Ici (0 : ℝ), ∫ v in Set.Ici (0 : ℝ),
        FG G (Function.update (Function.update t i₀ u) j₀ v)) ^ 2) ≤
      Λ ^ 2 * ∫ t in Set.univ.pi fun _ : Fin k => Set.Ici (0 : ℝ), FG G t ^ 2 := by
  obtain ⟨hI, hI2, -⟩ := I_bounds (k := k) hG _ rfl
  rw [hI2]
  set S : Set (Fin k → ℝ) :=
    Set.univ.pi fun i => if i = i₀ ∨ i = j₀ then Set.Icc (0 : ℝ) 1 else Set.Ici 0 with hSdef
  have hS : MeasurableSet S := MeasurableSet.univ_pi fun i => by
    split_ifs
    exacts [measurableSet_Icc, measurableSet_Ici]
  have hpt : ∀ t ∈ S, (∫ u in Set.Ici (0 : ℝ), ∫ v in Set.Ici (0 : ℝ),
        FG G (Function.update (Function.update t i₀ u) j₀ v)) ^ 2 ≤
      Λ ^ 2 * ∫ u, ∫ v, FG G (Function.update (Function.update t i₀ u) j₀ v) ^ 2 := by
    intro t ht
    have ht0 : ∀ i, 0 ≤ t i := fun i => by
      have := ht i (mem_univ i)
      by_cases h : i = i₀ ∨ i = j₀
      · simp only [if_pos h] at this; exact this.1
      · simp only [if_neg h] at this; exact this
    simp_rw [FG_upd2 hG i₀ j₀ hij t ht0]
    set P := ∏ i ∈ (Finset.univ.erase j₀).erase i₀, G (t i)
    set x := 1 - ∑ i ∈ (Finset.univ.erase j₀).erase i₀, t i
    have e1 : ∀ u, (∫ v in Set.Ici (0 : ℝ), P * (G u * (G v * ct (x - u) v)))
        = P * (G u * ∫ v, G v * ct (x - u) v) := fun u => by
      rw [integral_const_mul, integral_const_mul,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by
          simp [hG.supp v fun h => hv h.1]]
    simp_rw [e1]
    rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => by
          simp [hG.supp v fun h => hv h.1], mul_pow]
    have e2 : ∀ u v, (P * (G u * (G v * ct (x - u) v))) ^ 2
        = P ^ 2 * (G u ^ 2 * (G v ^ 2 * ct (x - u) v)) := fun u v => by
      have : ct (x - u) v ^ 2 = ct (x - u) v := by unfold ct; split_ifs <;> simp
      linear_combination (P ^ 2 * G u ^ 2 * G v ^ 2) * this
    simp_rw [e2, integral_const_mul]
    calc _ ≤ P ^ 2 * (Λ ^ 2 * ∫ u, G u ^ 2 * ∫ v, G v ^ 2 * ct (x - u) v) :=
          mul_le_mul_of_nonneg_left (two_dim hG a ha hp Λ hΛ0 hΛ x) (sq_nonneg _)
      _ = _ := by ring
  let Φ : (Fin k → ℝ) → ENNReal := fun t => ENNReal.ofReal (FG G t ^ 2)
  have hΦ : Measurable Φ := ((FG_meas hG.meas k).pow_const 2).ennreal_ofReal
  let one1 : ℝ → ENNReal := (Icc (0:ℝ) 1).indicator 1
  let Ψ : (Fin k → ℝ) → ENNReal := fun t => one1 (t j₀) * ∫⁻ v, Φ (Function.update t j₀ v)
  have hΨ : Measurable Ψ := by
    refine ((measurable_one.indicator measurableSet_Icc).comp (measurable_pi_apply j₀)).mul ?_
    refine Measurable.lintegral_prod_right' (f := fun p : (Fin k → ℝ) × ℝ =>
      Φ (Function.update p.1 j₀ p.2)) (hΦ.comp ?_)
    refine measurable_pi_iff.2 fun j => ?_
    by_cases h : j = j₀
    · subst h; simpa using measurable_snd
    · simp only [Function.update_of_ne h]
      exact (measurable_pi_apply j).comp measurable_fst
  have hchain : ∫⁻ t in S, ENNReal.ofReal ((∫ u in Set.Ici (0 : ℝ), ∫ v in Set.Ici (0 : ℝ),
        FG G (Function.update (Function.update t i₀ u) j₀ v)) ^ 2)
      ≤ ENNReal.ofReal (Λ ^ 2) * ∫⁻ t, Φ t := by
    rw [← fub j₀ Φ hΦ, ← fub i₀ _ hΨ, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_indicator hS]
    refine lintegral_mono fun t => ?_
    by_cases ht : t ∈ S
    · rw [indicator_of_mem ht]
      have h1 : t i₀ ∈ Icc (0:ℝ) 1 := by simpa using ht i₀ (mem_univ _)
      have h2 : t j₀ ∈ Icc (0:ℝ) 1 := by simpa using ht j₀ (mem_univ _)
      have h3 : one1 (t j₀) = 1 := by simp [one1, indicator_of_mem h2]
      have h4 : (Icc (0:ℝ) 1).indicator (1 : ℝ → ENNReal) (t i₀) = 1 := by
        simp [indicator_of_mem h1]
      have h5 : ∀ u, Function.update t i₀ u j₀ = t j₀ := fun u => by simp [hij.symm]
      simp only [Ψ, h4, h5, h3, one_mul]
      refine (ENNReal.ofReal_le_ofReal (hpt t ht)).trans ?_
      rw [ENNReal.ofReal_mul (sq_nonneg _)]
      gcongr
      refine (ofReal_integral_le fun u => integral_nonneg fun v => sq_nonneg _).trans ?_
      exact lintegral_mono fun u => ofReal_integral_le fun v => sq_nonneg _
    · rw [indicator_of_notMem ht]; exact zero_le
  have hfin : ∫⁻ t, Φ t ≠ ⊤ := hI.lintegral_lt_top.ne
  refine (integral_le_toReal fun t => sq_nonneg _).trans ?_
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hchain).trans ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun t => sq_nonneg _) hI.1]

end L

section concrete

/-- `g(u) = 1/(1+a u)` on `[0,R]`, zero elsewhere. -/
noncomputable def GG (a R u : ℝ) : ℝ := if 0 ≤ u ∧ u ≤ R then 1 / (1 + a * u) else 0

variable {a R : ℝ}

lemma GG_in {u : ℝ} (hu : u ∈ Icc 0 R) : GG a R u = 1 / (1 + a * u) := if_pos hu
lemma GG_out {u : ℝ} (hu : u ∉ Icc 0 R) : GG a R u = 0 := if_neg hu

lemma GG_wt (ha : 0 < a) : Wt (GG a R) R where
  meas := by
    unfold GG
    exact Measurable.ite (measurableSet_Icc (a := (0:ℝ)) (b := R)) (by fun_prop) measurable_const
  nn u := by
    unfold GG; split_ifs with h
    · have := mul_nonneg ha.le h.1; positivity
    · exact le_rfl
  le1 u := by
    unfold GG; split_ifs with h
    · have := mul_nonneg ha.le h.1
      rw [div_le_one (by linarith)]; linarith
    · simp
  supp u hu := GG_out hu

lemma GG_p (ha : 0 < a) (u : ℝ) : GG a R u = (1 + a * u) * GG a R u ^ 2 := by
  unfold GG; split_ifs with h
  · have := mul_nonneg ha.le h.1
    have : 1 + a * u ≠ 0 := by linarith
    field_simp
  · simp

lemma to_interval {h : ℝ → ℝ} (f : ℝ → ℝ) {r : ℝ} (hr : 0 ≤ r) (h1 : ∀ u ∈ Icc 0 r, h u = f u)
    (h2 : ∀ u ∉ Icc 0 r, h u = 0) : ∫ u, h u = ∫ u in (0:ℝ)..r, f u := by
  rw [intervalIntegral.integral_of_le hr, ← integral_Icc_eq_integral_Ioc,
    ← setIntegral_congr_fun measurableSet_Icc h1, setIntegral_eq_integral_of_forall_compl_eq_zero h2]

-- The three antiderivatives below are adapted from
-- AxiomMath/PrimeGapsLib (Apache 2.0): PrimeGapsTheory/Variational/M016Asymp/MuClosedForm.lean
lemma int0 (ha : 0 < a) {r : ℝ} (hr : 0 ≤ r) :
    ∫ u in (0:ℝ)..r, 1 / (1 + a * u) = Real.log (1 + a * r) / a := by
  have hpos : ∀ u ∈ uIcc 0 r, 0 < 1 + a * u := fun u hu => by
    rw [uIcc_of_le hr] at hu; have := mul_nonneg ha.le hu.1; linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => Real.log (1 + a * v) / a)]
  · simp
  · intro u hu
    have h1 : HasDerivAt (fun v => 1 + a * v) a u := by
      simpa using ((hasDerivAt_id u).const_mul a).const_add 1
    have h2 := (h1.log (hpos u hu).ne').div_const a
    rwa [div_right_comm, div_self ha.ne'] at h2
  · exact ContinuousOn.intervalIntegrable (ContinuousOn.div (by fun_prop) (by fun_prop)
      fun u hu => (hpos u hu).ne')

lemma int1 (ha : 0 < a) {r : ℝ} (hr : 0 ≤ r) :
    ∫ u in (0:ℝ)..r, (1 / (1 + a * u)) ^ 2 = r / (1 + a * r) := by
  have hpos : ∀ u ∈ uIcc 0 r, 0 < 1 + a * u := fun u hu => by
    rw [uIcc_of_le hr] at hu; have := mul_nonneg ha.le hu.1; linarith
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => v / (1 + a * v))]
  · simp
  · intro u hu
    have h1 : HasDerivAt (fun v => 1 + a * v) a u := by
      simpa using ((hasDerivAt_id u).const_mul a).const_add 1
    have := (hpos u hu).ne'
    refine HasDerivAt.congr_deriv (f := fun v => v / (1 + a * v)) ((hasDerivAt_id u).div h1 this) ?_
    show (1 * (1 + a * u) - u * a) / (1 + a * u) ^ 2 = (1 / (1 + a * u)) ^ 2
    rw [div_pow]; congr 1; ring
  · exact ContinuousOn.intervalIntegrable (ContinuousOn.pow (ContinuousOn.div (by fun_prop)
      (by fun_prop) fun u hu => (hpos u hu).ne') 2)

lemma GG_int0 (ha : 0 < a) (hR : 0 ≤ R) : ∫ u, GG a R u = Real.log (1 + a * R) / a := by
  rw [to_interval (fun u => 1 / (1 + a * u)) hR (fun u hu => GG_in hu) (fun u hu => GG_out hu),
    int0 ha hR]

lemma GG_int1 (ha : 0 < a) (hR : 0 ≤ R) : ∫ u, GG a R u ^ 2 = R / (1 + a * R) := by
  rw [to_interval (fun u => (1 / (1 + a * u)) ^ 2) hR (fun u hu => by rw [GG_in hu])
    (fun u hu => by rw [GG_out hu]; simp), int1 ha hR]

/-- first moment, from `a u G^2 = G - G^2` -/
lemma GG_int2 (ha : 0 < a) (hR : 0 ≤ R) :
    ∫ u, GG a R u ^ 2 * u = (Real.log (1 + a * R) / a - R / (1 + a * R)) / a := by
  have hw := GG_wt (R := R) ha
  have i1 : Integrable (GG a R) := integ hw.meas 1
    (fun u _ => by rw [abs_of_nonneg (hw.nn u)]; exact hw.le1 u) hw.supp
  have i2 : Integrable fun u => GG a R u ^ 2 := by
    simpa using cut_int hw 2 two_ne_zero (measurable_const (a := (1:ℝ))) 1 (by simp)
  rw [← GG_int0 ha hR, ← GG_int1 ha hR, ← integral_sub i1 i2, ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  show GG a R u ^ 2 * u = (GG a R u - GG a R u ^ 2) / a
  rw [eq_div_iff ha.ne']
  linear_combination - GG_p (R := R) ha u

lemma GG_moments (ha : 0 < a) (hR : 0 < R) (γ m : ℝ) (hγ : γ = R / (1 + a * R))
    (hm : m * γ = (Real.log (1 + a * R) / a - R / (1 + a * R)) / a) :
    ∫ u, GG a R u ^ 2 * (u - m) = 0 ∧
    ∫ u, GG a R u ^ 2 * (u - m) ^ 2 ≤ (R * m) * γ := by
  have hw := GG_wt (R := R) ha
  have i0 : Integrable fun u => GG a R u ^ 2 := by
    simpa using cut_int hw 2 two_ne_zero (measurable_const (a := (1:ℝ))) 1 (by simp)
  have i1 : Integrable fun u => GG a R u ^ 2 * u := by
    refine integ (R := R) ((hw.meas.pow_const 2).mul measurable_id) R (fun u hu => ?_)
      (fun u hu => by simp [hw.supp u hu])
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) hu.1)]
    exact (mul_le_of_le_one_left hu.1 (pow_le_one₀ (hw.nn u) (hw.le1 u))).trans hu.2
  have e0 := GG_int1 ha hR.le
  have e1 := GG_int2 ha hR.le
  rw [← hγ] at e0
  rw [← hm] at e1
  have h0 : ∫ u, GG a R u ^ 2 * (u - m) = 0 := by
    simp_rw [mul_sub]
    rw [integral_sub i1 (i0.mul_const _), integral_mul_const, e0, e1]; ring
  refine ⟨h0, ?_⟩
  have hγ0 : 0 ≤ γ := e0 ▸ integral_nonneg fun u => sq_nonneg _
  have j : Integrable fun u => GG a R u ^ 2 * ((R - 2 * m) * u + m ^ 2) := by
    have := (i1.mul_const (R - 2 * m)).add (i0.mul_const (m ^ 2))
    refine this.congr (Eventually.of_forall fun u => ?_)
    show GG a R u ^ 2 * u * (R - 2 * m) + GG a R u ^ 2 * m ^ 2 = _
    ring
  calc ∫ u, GG a R u ^ 2 * (u - m) ^ 2
      ≤ ∫ u, GG a R u ^ 2 * ((R - 2 * m) * u + m ^ 2) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun u => ?_) j
          (Eventually.of_forall fun u => ?_)
        · show 0 ≤ GG a R u ^ 2 * (u - m) ^ 2
          positivity
        · show GG a R u ^ 2 * (u - m) ^ 2 ≤ GG a R u ^ 2 * ((R - 2 * m) * u + m ^ 2)
          by_cases hu : u ∈ Icc 0 R
          · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
            nlinarith [mul_nonneg hu.1 (sub_nonneg.2 hu.2)]
          · simp [hw.supp u hu]
    _ = (R - 2 * m) * (m * γ) + m ^ 2 * γ := by
        have : ∀ u, GG a R u ^ 2 * ((R - 2 * m) * u + m ^ 2)
          = (R - 2 * m) * (GG a R u ^ 2 * u) + m ^ 2 * GG a R u ^ 2 := fun u => by ring
        simp_rw [this]
        rw [integral_add (i1.const_mul _) (i0.const_mul _), integral_const_mul, integral_const_mul,
          e0, e1]
    _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg m) hγ0]

/-- one-dimensional input of the `L` bound -/
lemma GG_cs (ha : 0 < a) (hR : 0 ≤ R) (Λ A : ℝ) (hA : 0 < A) (hE : 1 + a * R = Real.exp A)
    (hΛ : A ^ 2 ≤ Λ * a * (1 - Real.exp (-A))) (x : ℝ) :
    (∫ u, GG a R u * ct x u) ^ 2 ≤ Λ * ∫ u, GG a R u ^ 2 * ct x u := by
  rcases lt_or_ge x 0 with hx | hx
  · have : ∀ u, GG a R u * ct x u = 0 := fun u => by
      unfold GG ct
      split_ifs with h1 h2 <;> simp
      linarith [h1.1]
    have h2 : ∀ u, GG a R u ^ 2 * ct x u = 0 := fun u => by rw [sq, mul_assoc, this, mul_zero]
    simp [this, h2]
  · let r := min R x
    have hr : 0 ≤ r := le_min hR hx
    have hrR : r ≤ R := min_le_left _ _
    have hin : ∀ u ∈ Icc 0 r, GG a R u = 1 / (1 + a * u) ∧ ct x u = 1 := fun u hu =>
      ⟨if_pos ⟨hu.1, hu.2.trans hrR⟩, if_pos (hu.2.trans (min_le_right _ _))⟩
    have hout : ∀ u ∉ Icc 0 r, GG a R u * ct x u = 0 := fun u hu => by
      unfold GG ct
      split_ifs with h1 h2 <;> simp
      exact absurd ⟨h1.1, le_min h1.2 h2⟩ hu
    rw [to_interval (fun u => 1 / (1 + a * u)) hr (fun u hu => by rw [(hin u hu).1, (hin u hu).2, mul_one])
      hout, to_interval (fun u => (1 / (1 + a * u)) ^ 2) hr
      (fun u hu => by rw [(hin u hu).1, (hin u hu).2, mul_one])
      (fun u hu => by rw [sq, mul_assoc, hout u hu, mul_zero]), int0 ha hr, int1 ha hr]
    have har := mul_nonneg ha.le hr
    have hpos : 0 < 1 + a * r := by linarith
    set z := Real.log (1 + a * r)
    have hz0 : 0 ≤ z := Real.log_nonneg (by linarith)
    have hzA : z ≤ A := by
      rw [← Real.log_exp A, ← hE]
      exact Real.log_le_log hpos (by have := mul_le_mul_of_nonneg_left hrR ha.le; linarith)
    have hez : Real.exp (-z) = (1 + a * r)⁻¹ := by rw [Real.exp_neg, Real.exp_log hpos]
    have hconv : Real.exp (-z) ≤ 1 - (z / A) * (1 - Real.exp (-A)) := by
      have := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (-A)) 
        (show 0 ≤ 1 - z / A from sub_nonneg.2 ((div_le_one hA).2 hzA))
        (show 0 ≤ z / A by positivity) (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
      rw [show z / A * -A = -z by field_simp] at this
      linarith
    have hr2 : r / (1 + a * r) = (1 - Real.exp (-z)) / a := by
      rw [hez]; field_simp; ring
    rw [hr2]
    have hq : 0 < 1 - Real.exp (-A) := by
      have : Real.exp (-A) < 1 := by rw [Real.exp_lt_one_iff]; linarith
      linarith
    have hΛa : 0 ≤ Λ * a := by
      by_contra h
      have := mul_neg_of_neg_of_pos (not_le.1 h) hq
      have := pow_pos hA 2
      linarith
    have h1 : z ^ 2 ≤ Λ * a * (1 - Real.exp (-z)) := by
      calc z ^ 2 ≤ z * A := by nlinarith
        _ = z / A * A ^ 2 := by field_simp
        _ ≤ z / A * (Λ * a * (1 - Real.exp (-A))) := by gcongr
        _ = Λ * a * ((z / A) * (1 - Real.exp (-A))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hΛa
    rw [div_pow, div_le_iff₀ (by positivity)]
    calc _ ≤ _ := h1
      _ = _ := by field_simp

end concrete

section maynard

/-- `A = log k - 2 log log k` -/
noncomputable def Ak (k : ℕ) : ℝ := Real.log k - 2 * Real.log (Real.log k)
/-- `T = (e^A - 1)/A` -/
noncomputable def Tk (k : ℕ) : ℝ := (Real.exp (Ak k) - 1) / Ak k
/-- `g(t) = 1/(1+A t)` on `[0,T]`, zero elsewhere -/
noncomputable def gk (k : ℕ) (t : ℝ) : ℝ := if 0 ≤ t ∧ t ≤ Tk k then 1 / (1 + Ak k * t) else 0
/-- Maynard's function `F_k`. -/
noncomputable def Fk (k : ℕ) (t : Fin k → ℝ) : ℝ :=
  open Classical in if (∀ i, 0 ≤ t i) ∧ ∑ i, t i ≤ 1 then ∏ i, gk k (k * t i) else 0

noncomputable def Ik (k : ℕ) : ℝ := ∫ t in Set.univ.pi fun _ : Fin k => Set.Ici (0 : ℝ), Fk k t ^ 2

noncomputable def Jk (k : ℕ) (i₀ : Fin k) : ℝ :=
  ∫ t in Set.univ.pi fun i => if i = i₀ then Set.Icc (0 : ℝ) 1 else Set.Ici 0,
    (∫ u in Set.Ici (0 : ℝ), Fk k (Function.update t i₀ u)) ^ 2

noncomputable def Lk (k : ℕ) (i₀ j₀ : Fin k) : ℝ :=
  ∫ t in Set.univ.pi fun i => if i = i₀ ∨ i = j₀ then Set.Icc (0 : ℝ) 1 else Set.Ici 0,
    (∫ u in Set.Ici (0 : ℝ), ∫ v in Set.Ici (0 : ℝ),
      Fk k (Function.update (Function.update t i₀ u) j₀ v)) ^ 2

lemma Fk_eq {k : ℕ} (hk : 0 < k) : Fk k = FG (GG (Ak k * k) (Tk k / k)) := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have : ∀ u, gk k (k * u) = GG (Ak k * k) (Tk k / k) u := fun u => by
    unfold gk GG
    have e : (0 ≤ (k:ℝ) * u ∧ (k:ℝ) * u ≤ Tk k) ↔ (0 ≤ u ∧ u ≤ Tk k / k) := by
      rw [le_div_iff₀ hk', mul_comm u, mul_nonneg_iff_of_pos_left hk']
    simp only [e, mul_assoc]
  funext t
  simp only [Fk, FG, this]

lemma exp_Ak {k : ℕ} (hL : 0 < Real.log k) (hk : 0 < k) :
    Real.exp (-Ak k) = Real.log k ^ 2 / k := by
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  rw [Ak, neg_sub, Real.exp_sub, Real.exp_log hk', two_mul, Real.exp_add, Real.exp_log hL, sq]

lemma Ak_pos {k : ℕ} (hk : 8 ≤ k) : 0 < Ak k := by
  have hL : 0 < Real.log k := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have := Real.log_le_sub_one_of_pos (show 0 < Real.log k / 2 by linarith)
  rw [Real.log_div hL.ne' (by norm_num)] at this
  unfold Ak
  linarith [Real.log_two_lt_d9]

/-- **Companion bound** (BFM, proof of Lemma 4.6): exact, no error term. -/
theorem Lk_le {k : ℕ} (hk : 8 ≤ k) (i₀ j₀ : Fin k) (hij : i₀ ≠ j₀) :
    Lk k i₀ j₀ ≤ (Real.log k / k) ^ 2 * Ik k := by
  have hk0 : 0 < k := by omega
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have hL2 : 2 ≤ Real.log k := by
    have h1 : Real.log 8 ≤ Real.log k := Real.log_le_log (by norm_num) (by exact_mod_cast hk)
    have h2 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8:ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_gt_d9]
  set L := Real.log k with hLdef
  have hlog : Real.log 2 ≤ Real.log L := Real.log_le_log (by norm_num) hL2
  -- L^3/k ≤ 27/e^3
  have hcub : L ^ 3 / k ≤ 1.35 := by
    have h1 : L / 3 ≤ Real.exp (L / 3 - 1) := by linarith [Real.add_one_le_exp (L / 3 - 1)]
    have h2 := pow_le_pow_left₀ (by linarith) h1 3
    rw [← Real.exp_nat_mul, show ((3:ℕ):ℝ) * (L / 3 - 1) = L - 3 by push_cast; ring,
      Real.exp_sub, hLdef, Real.exp_log hk', ← hLdef] at h2
    have h3 : (20:ℝ) ≤ Real.exp 3 := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) * 1 by norm_num, Real.exp_nat_mul]
      have := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 3
      exact le_trans (by norm_num) this
    have h4 : (k:ℝ) / Real.exp 3 ≤ k / 20 := by gcongr
    rw [div_le_iff₀ hk']
    have : (L / 3) ^ 3 = L ^ 3 / 27 := by ring
    linarith
  have hexp : Real.exp (-Ak k) = L ^ 2 / k := exp_Ak (by linarith) hk0
  have hAdef : Ak k = L - 2 * Real.log L := rfl
  have hA : 0 < Ak k := Ak_pos hk
  have hT : 0 ≤ Tk k / k := by
    have : 1 ≤ Real.exp (Ak k) := Real.one_le_exp hA.le
    unfold Tk
    have : 0 ≤ Real.exp (Ak k) - 1 := by linarith
    positivity
  have ha : 0 < Ak k * k := mul_pos hA hk'
  have hE : 1 + Ak k * k * (Tk k / k) = Real.exp (Ak k) := by
    unfold Tk; field_simp; ring
  unfold Lk Ik
  rw [Fk_eq hk0]
  refine L_upper (GG_wt ha) _ ha (GG_p ha) (L / k) (by positivity)
    (GG_cs ha hT _ _ hA hE ?_) i₀ j₀ hij
  rw [hexp]
  have h1 : L / k * (Ak k * k) * (1 - L ^ 2 / k) = Ak k * (L - L ^ 3 / k) := by field_simp
  rw [h1, sq]
  refine mul_le_mul_of_nonneg_left ?_ hA.le
  rw [hAdef]; linarith [Real.log_two_gt_d9]

/-- Numerical facts used for `k` large. -/
lemma ev (τ : ℝ) (hτ : 0 < τ) : ∀ᶠ k : ℕ in atTop, 2 ≤ Real.log k ∧ 1 ≤ Ak k ∧ Ak k ≤ Real.log k ∧
    Real.log k ^ 3 / k ≤ 1 / 8 ∧ (1 - τ) * Real.log k ≤ Ak k * (1 - 4 / Real.log k) := by
  have hlog : Tendsto (fun k : ℕ => Real.log k) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
    simpa using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => 4 / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h3 : Tendsto (fun x : ℝ => x ^ 3 * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3
  have h4 : Tendsto (fun x : ℝ => (1 - 2 * (Real.log x / x)) * (1 - 4 / x)) atTop (𝓝 1) := by
    simpa using ((h1.const_mul 2).const_sub 1).mul (h2.const_sub 1)
  have e1 := h1.eventually_le_const (show (0:ℝ) < 1/4 by norm_num)
  have e3 := h3.eventually_le_const (show (0:ℝ) < 1/8 by norm_num)
  have e4 := h4.eventually_const_le (show 1 - τ < 1 by linarith)
  have := (eventually_ge_atTop (2:ℝ)).and (e1.and (e3.and e4))
  filter_upwards [hlog.eventually this, eventually_gt_atTop 0] with k hk hk0
  obtain ⟨a1, a2, a3, a4⟩ := hk
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  set L := Real.log k with hL
  have hL0 : 0 < L := by linarith
  have hA : Ak k = L - 2 * Real.log L := rfl
  rw [div_le_iff₀ hL0] at a2
  refine ⟨a1, by linarith, by linarith [Real.log_nonneg (show 1 ≤ L by linarith)], ?_, ?_⟩
  · rw [Real.exp_neg, hL, Real.exp_log hk', ← hL] at a3
    rwa [div_eq_mul_inv]
  · calc _ ≤ ((1 - 2 * (Real.log L / L)) * (1 - 4 / L)) * L := by gcongr
      _ = _ := by rw [hA]; field_simp

lemma num1 {A L R n m : ℝ} (hA : 0 < A) (hL : 0 < L) (hAL : A ≤ L) (hR : 0 ≤ R)
    (hRL : R ≤ 1 / (A * L ^ 2)) (hnm : n * m ≤ 1) : n * (R * m) / (1 / (2 * A)) ^ 2 ≤ 4 / L := by
  calc n * (R * m) / (1 / (2 * A)) ^ 2 = (R * (n * m)) * (4 * A ^ 2) := by field_simp; ring
    _ ≤ (1 / (A * L ^ 2) * 1) * (4 * A ^ 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (mul_le_mul_of_nonneg_left hnm hR).trans (mul_le_mul_of_nonneg_right hRL zero_le_one)
    _ = 4 / L * (A / L) := by field_simp
    _ ≤ 4 / L * 1 := mul_le_mul_of_nonneg_left ((div_le_one hL).2 hAL) (by positivity)
    _ = _ := mul_one _

lemma num2 {A L s k g : ℝ} (hA : 0 < A) (hk : 0 < k) :
    s * (L / k) * (g * (1 / (A * k))) = (1 / k) ^ 2 * (g * ((s * L) / A)) := by
  field_simp

lemma num3 {A L s τ k g I J γ e : ℝ} (hA : 0 < A) (hL : 2 ≤ L) (hk : 0 < k) (hs : s ≤ τ)
    (hs1 : s ≤ 1) (hfin : (1 - s) * L ≤ A * (1 - 4 / L)) (hI : 0 ≤ I) (hg : 0 ≤ g)
    (hIg : I ≤ g * γ) (hγ : γ ≤ 1 / (A * k)) (he : e ≤ 4 / L)
    (hJ : (1 / k) ^ 2 * (g * (1 - e)) ≤ J) : (1 - τ) * (L / k) * I ≤ J := by
  have h1 : 0 ≤ 1 - s := by linarith
  have h2 : 0 ≤ L / k := by positivity
  calc (1 - τ) * (L / k) * I ≤ (1 - s) * (L / k) * I := by gcongr
    _ ≤ (1 - s) * (L / k) * (g * (1 / (A * k))) :=
        mul_le_mul_of_nonneg_left (hIg.trans (mul_le_mul_of_nonneg_left hγ hg)) (mul_nonneg h1 h2)
    _ = (1 / k) ^ 2 * (g * (((1 - s) * L) / A)) := num2 hA hk
    _ ≤ (1 / k) ^ 2 * (g * (1 - e)) := by
        have : ((1 - s) * L) / A ≤ 1 - e := by rw [div_le_iff₀ hA]; nlinarith
        gcongr
    _ ≤ J := hJ

/-- **Maynard's bound** `J_k(F_k) ≥ (1 - o(1)) (log k / k) I_k(F_k)`, with `I_k(F_k) > 0`. -/
theorem Jk_ge (τ : ℝ) (hτ : 0 < τ) : ∃ k₁ : ℕ, ∀ k : ℕ, k₁ ≤ k →
    0 < Ik k ∧ ∀ i₀ : Fin k, (1 - τ) * (Real.log k / k) * Ik k ≤ Jk k i₀ := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((ev (min τ 1) (lt_min hτ one_pos)).and
    (eventually_ge_atTop 2))
  refine ⟨N, fun k hkN => ?_⟩
  obtain ⟨⟨hL2, hA1, hAL, hcub, hfin⟩, hk2⟩ := hN k hkN
  have hk0 : 0 < k := by omega
  have hk' : (0:ℝ) < k := by exact_mod_cast hk0
  have hexp := exp_Ak (show 0 < Real.log k by linarith) hk0
  set L := Real.log k with hLdef
  set A := Ak k with hAdef
  set q := Real.exp (-A) with hq
  have hA : 0 < A := by linarith
  have hq0 : 0 < q := Real.exp_pos _
  have hLq : L * q ≤ 1 / 8 := by
    rw [hexp]; calc _ = L ^ 3 / k := by ring
      _ ≤ _ := hcub
  have hAq : A * q ≤ 1 / 8 := (mul_le_mul_of_nonneg_right hAL hq0.le).trans hLq
  have hq8 : q ≤ 1 / 8 := (le_mul_of_one_le_left hq0.le hA1).trans hAq
  have hEq : Real.exp A = 1 / q := by rw [hq, Real.exp_neg]; simp
  let R := Tk k / k
  let a := A * k
  have ha : 0 < a := mul_pos hA hk'
  have hRe : R = (1 / q - 1) / (A * k) := by
    simp only [R, Tk, ← hAdef, hEq]; rw [div_div]
  have hq1 : 1 < 1 / q := by rw [lt_div_iff₀ hq0]; linarith
  have hR : 0 < R := by rw [hRe]; exact div_pos (by linarith) ha
  have hE : 1 + a * R = 1 / q := by simp only [a, hRe]; field_simp; ring
  have hlogE : Real.log (1 + a * R) = A := by rw [hE, ← hEq, Real.log_exp]
  let γ := (1 - q) / a
  have hγ : γ = R / (1 + a * R) := by
    rw [hE, hRe]; simp only [γ, a]; field_simp
  have hγ0 : 0 < γ := div_pos (by linarith) ha
  let m := (A - (1 - q)) / (a * (1 - q))
  have h1q : 0 < 1 - q := by linarith
  have hm : m * γ = (Real.log (1 + a * R) / a - R / (1 + a * R)) / a := by
    rw [hlogE, ← hγ]; simp only [m, γ]; field_simp
  obtain ⟨M1, M2⟩ := GG_moments ha hR γ m hγ hm
  have hw := GG_wt (R := R) ha
  have g1 : ∫ u, GG a R u ^ 2 = γ := by rw [GG_int1 ha hR.le, hγ]
  have g0 : ∫ u, GG a R u = 1 / k := by
    rw [GG_int0 ha hR.le, hlogE]; simp only [a]; field_simp
  obtain ⟨-, I1, I2⟩ := I_bounds (k := k) hw γ g1
  have hIk : Ik k = ∫ t : Fin k → ℝ, FG (GG a R) t ^ 2 := by
    unfold Ik; rw [Fk_eq hk0]; exact I1
  have hIpos : 0 < Ik k := by
    rw [hIk]
    refine I_pos hw hR fun u hu => ?_
    rw [GG_in hu]
    have := mul_nonneg ha.le hu.1
    positivity
  refine ⟨hIpos, fun i₀ => ?_⟩
  -- numerical bounds
  have hm0 : 0 ≤ m := div_nonneg (by linarith) (mul_pos ha h1q).le
  have hkm : k * m = 1 / (1 - q) - 1 / A := by simp only [m, a]; field_simp
  have hq2 : 1 / (1 - q) ≤ 1 + 2 * q := by
    rw [div_le_iff₀ h1q]; nlinarith
  have hqA : 2 * q ≤ 1 / (4 * A) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hRL : R ≤ 1 / (A * L ^ 2) := by
    calc R ≤ 1 / q / (A * k) := by rw [hRe]; gcongr; linarith
      _ = _ := by rw [hexp]; field_simp
  have hRA : R ≤ 1 / (4 * A) := hRL.trans (by
    rw [mul_comm 4 A]; gcongr; nlinarith)
  have hAinv : 1 / (4 * A) = (1 / A) / 4 := by field_simp
  have hAinv2 : 1 / (2 * A) = (1 / A) / 2 := by field_simp
  have hAi : 0 < 1 / A := by positivity
  have hkm1 : k * m ≤ 1 := by rw [hkm]; linarith
  have hkc : ((k - 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.sub_le k 1
  have hkm' : ((k - 1 : ℕ) : ℝ) * m ≤ k * m := mul_le_mul_of_nonneg_right hkc hm0
  have hJ := J_lower hw i₀ (1 / k) γ m (R * m) (1 / (2 * A)) g0 g1 M1 M2 (by positivity)
    (by linarith)
  have hJk : Jk k i₀ = ∫ t in Set.univ.pi fun i => if i = i₀ then Set.Icc (0 : ℝ) 1 else Set.Ici 0,
        (∫ u in Set.Ici (0 : ℝ), FG (GG a R) (Function.update t i₀ u)) ^ 2 := by
    unfold Jk; rw [Fk_eq hk0]
  rw [← hJk] at hJ
  have herr : ((k - 1 : ℕ) : ℝ) * (R * m) / (1 / (2 * A)) ^ 2 ≤ 4 / L := by
    exact num1 hA (by linarith) hAL hR.le hRL (hkm'.trans hkm1)
  have hkk : k = (k - 1) + 1 := by omega
  have hγle : γ ≤ 1 / (A * k) := div_le_div_of_nonneg_right (by linarith) ha.le
  rw [← hIk, hkk, pow_succ, ← hkk] at I2
  exact num3 hA hL2 hk' (min_le_left τ 1) (min_le_right τ 1) hfin hIpos.le
    (pow_nonneg hγ0.le _) I2 hγle herr hJ

end maynard

end MaynardVar

namespace H3A

theorem profile_input : ProfileInput := by
  intro ε hε
  obtain ⟨k₁, h₁⟩ := MaynardVar.Jk_ge ε hε
  refine ⟨max k₁ 8, fun k hk => ?_⟩
  have hk1 : k₁ ≤ k := (le_max_left _ _).trans hk
  have hk8 : 8 ≤ k := (le_max_right _ _).trans hk
  have hk0 : 0 < k := by omega
  obtain ⟨hI, hJ⟩ := h₁ k hk1
  have hA : 0 < MaynardVar.Ak k := MaynardVar.Ak_pos hk8
  have hw := MaynardVar.GG_wt (R := MaynardVar.Tk k / k)
    (mul_pos hA (show (0:ℝ) < k by exact_mod_cast hk0))
  refine ⟨MaynardVar.Fk k, 1, ?_, ?_, ?_, ?_, hI, hJ, fun i j hij => ?_⟩
  · rw [MaynardVar.Fk_eq hk0]; exact MaynardVar.FG_meas hw.meas k
  · intro t _
    rw [MaynardVar.Fk_eq hk0, MaynardVar.FG]
    split_ifs
    exacts [Finset.prod_nonneg fun i _ => hw.nn _, le_rfl]
  · intro t _
    rw [MaynardVar.Fk_eq hk0, MaynardVar.FG]
    split_ifs
    exacts [Finset.prod_le_one (fun i _ => hw.nn _) fun i _ => hw.le1 _, zero_le_one]
  · intro t _ ht
    by_contra h
    exact ht (by rw [MaynardVar.Fk, if_neg fun h' => h h'.2])
  · refine (MaynardVar.Lk_le hk8 i j hij).trans ?_
    have h0 : 0 ≤ (Real.log k / k) ^ 2 * MaynardVar.Ik k := mul_nonneg (sq_nonneg _) hI.le
    show _ ≤ (1 + ε) * (Real.log k / k) ^ 2 * MaynardVar.Ik k
    rw [mul_assoc]
    nlinarith

theorem H3_proved : H3 := H3_of_profile profile_input
end H3A

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1_H1_R1.H3 := H3A.H3_proved
