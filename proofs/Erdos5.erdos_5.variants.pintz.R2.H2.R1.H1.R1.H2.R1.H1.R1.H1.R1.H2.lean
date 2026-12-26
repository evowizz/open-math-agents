import OMAReductions.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Step Erdos5.erdos_5.variants.pintz.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos5.erdos_5.variants.pintz.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1
-- Credit: @evowizz
-- Sieve expansion for Banks-Freiberg-Maynard (arXiv:1404.5094) Lemma 4.5 (i): expand the square,
-- count each CRT class with error at most 1, and bound the error by a Rankin count.

open Filter Real Finset MeasureTheory
open scoped Classical Nat ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace Target2

def H2 : Prop :=
∀ c : ℝ, 0 < c → ∀ k : ℕ, 0 < k → ∀ δ : ℝ, 0 < δ → δ < 1 / 20 → ∀ (m:ℕ) (F : Fin m → Fin k → ℝ → ℝ),
(∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l) ∧ ∀ t, 0 ≤ F j l t) →
(∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ) →
∀ ε : ℝ, 0 < ε → ε < 1 / 2 → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ,
(Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
∀ (h : Fin k → ℕ) (b:ℕ), (∀ i, h i ≤ N) →
(∀ i j, i < j → ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p:ℝ) ≤ ε * log (N:ℝ)) →
(∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log (N:ℝ) → p ≠ Z → ∀ i, ¬ p ∣ b + h i) →
∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
∀ A : ℝ, A = N / W * (W / (φ W * log N)) ^ k →
∀ w : ℕ → ℝ, (∀ n, w n = if ∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p] then
(∑ d ∈ Fintype.piFinset fun i => (n + h i).divisors, if (∏ i, d i).Coprime Z then
(∏ i, (μ (d i) : ℝ)) * ∑ j, ∏ l, F j l (log (d l) / log N) else 0) ^ 2 else 0) →
∀ I : ℝ, I = (∫ t in Set.univ.pi fun _ => Set.Ici (0:ℝ), (∑ j, ∏ l, deriv (F j l) (t l)) ^ 2) →
∑ n ∈ Ioc N (2 * N), w n ≤ N / W *
(∑ d ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
(∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, ((d i).lcm (e i) : ℝ) else 0) + η * A * I

end Target2

namespace Target2


lemma one_le_top_aux : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
  exact_mod_cast le_top

lemma deriv_cont_cs {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    Continuous (deriv f) ∧ HasCompactSupport (deriv f) :=
  ⟨hf.continuous_deriv one_le_top_aux, hs.deriv⟩

lemma deriv_integrable {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) :
    Integrable (deriv f) :=
  (hf.continuous_deriv one_le_top_aux).integrable_of_hasCompactSupport hs.deriv

lemma ftc_Ioi {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hs : HasCompactSupport f) (a : ℝ) :
    ∫ s in Set.Ioi a, deriv f s = - f a := by
  have hd := hf.differentiable (by simp)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto (f := f) (f' := deriv f) (a := a) (m := 0)
    hf.continuous.continuousWithinAt (fun x _ => (hd x).hasDerivAt)
    (deriv_integrable hf hs).integrableOn
    (hs.is_zero_at_infty.mono_left atTop_le_cocompact)
  rw [h]; ring


lemma integral_box_prod {k : ℕ} (d : Fin k → ℝ → ℝ) (t : Fin k → ℝ) :
    ∫ s in Set.univ.pi (fun l => Set.Ioi (t l)), ∏ l, d l (s l) =
      ∏ l, ∫ x in Set.Ioi (t l), d l x := by
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

lemma integrable_prod_coord {k : ℕ} (d : Fin k → ℝ → ℝ) (hd : ∀ l, Integrable (d l)) :
    Integrable (fun t : Fin k → ℝ => ∏ l, d l (t l)) := by
  have h : Integrable (fun t : Fin k → ℝ => ∏ l, d l (t l)) (Measure.pi fun _ => volume) :=
    Integrable.fintype_prod hd
  rwa [← volume_pi] at h

lemma sq_sum_prod {k m : ℕ} (d : Fin m → Fin k → ℝ → ℝ) (t : Fin k → ℝ) :
    (∑ j, ∏ l, d j l (t l)) ^ 2 = ∑ j, ∑ j', ∏ l, (d j l (t l) * d j' l (t l)) := by
  rw [sq, Finset.sum_mul_sum]
  simp_rw [← Finset.prod_mul_distrib]

lemma integrable_sq_sum {k m : ℕ} (d : Fin m → Fin k → ℝ → ℝ)
    (hd : ∀ j l, Continuous (d j l) ∧ HasCompactSupport (d j l)) :
    Integrable (fun t : Fin k → ℝ => (∑ j, ∏ l, d j l (t l)) ^ 2) := by
  simp_rw [sq_sum_prod]
  refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => ?_
  refine integrable_prod_coord (fun l x => d j l x * d j' l x) fun l => ?_
  exact ((hd j l).1.mul (hd j' l).1).integrable_of_hasCompactSupport ((hd j l).2.mul_right)

theorem G_zero_of_I_zero {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ)
    (hF : ∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l) ∧ ∀ t, 0 ≤ F j l t)
    (hI : (∫ t in Set.univ.pi fun _ => Set.Ici (0:ℝ), (∑ j, ∏ l, deriv (F j l) (t l)) ^ 2) = 0) :
    ∀ t : Fin k → ℝ, (∀ l, 0 ≤ t l) → ∑ j, ∏ l, F j l (t l) = 0 := by
  intro t ht
  have hd : ∀ j l, Continuous (deriv (F j l)) ∧ HasCompactSupport (deriv (F j l)) :=
    fun j l => deriv_cont_cs (hF j l).1 (hF j l).2.1
  have hint := integrable_sq_sum (fun j l => deriv (F j l)) hd
  have hae := (setIntegral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ (fun _ => sq_nonneg _)) hint.integrableOn).1 hI
  have hsub : (Set.univ.pi fun l => Set.Ioi (t l)) ⊆ Set.univ.pi fun _ => Set.Ici (0:ℝ) :=
    Set.pi_mono fun l _ x hx => le_of_lt (lt_of_le_of_lt (ht l) hx)
  have hbox : (fun s : Fin k → ℝ => ∑ j, ∏ l, deriv (F j l) (s l)) =ᵐ[volume.restrict
      (Set.univ.pi fun l => Set.Ioi (t l))] 0 :=
    ae_restrict_of_ae_restrict_of_subset hsub (hae.mono fun s hs => by simpa using hs)
  have hG : ∑ j, ∏ l, F j l (t l) =
      (-1) ^ k * ∫ s in Set.univ.pi (fun l => Set.Ioi (t l)), ∑ j, ∏ l, deriv (F j l) (s l) := by
    calc ∑ j, ∏ l, F j l (t l)
        = ∑ j, ∏ l, ((-1) * ∫ x in Set.Ioi (t l), deriv (F j l) x) := by
          simp [ftc_Ioi (hF _ _).1 (hF _ _).2.1]
      _ = ∑ j, (-1) ^ k * ∫ s in Set.univ.pi (fun l => Set.Ioi (t l)),
            ∏ l, deriv (F j l) (s l) := by
          simp_rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            integral_box_prod]
      _ = _ := by
          rw [← Finset.mul_sum, integral_finsetSum]
          intro j _
          exact (integrable_prod_coord _ fun l =>
            (hd j l).1.integrable_of_hasCompactSupport (hd j l).2).integrableOn
  rw [hG, integral_eq_zero_of_ae hbox, mul_zero]



noncomputable def lam {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (N Z : ℕ) (d : Fin k → ℕ) : ℝ :=
  if (∏ i, d i).Coprime Z then
    (∏ i, (μ (d i) : ℝ)) * ∑ j, ∏ l, F j l (log (d l) / log N) else 0

theorem lam_support {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (δ : ℝ)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (N Z : ℕ) (hN : 2 ≤ N) (d : Fin k → ℕ) (hd : lam F N Z d ≠ 0) :
    (∀ i, 1 ≤ d i) ∧ (∏ i, (d i : ℝ)) ≤ (N : ℝ) ^ δ := by
  unfold lam at hd
  split_ifs at hd with hc
  · have h1 : ∏ i, (μ (d i) : ℝ) ≠ 0 := left_ne_zero_of_mul hd
    have h2 : ∑ j, ∏ l, F j l (log (d l) / log N) ≠ 0 := right_ne_zero_of_mul hd
    have hd1 : ∀ i, 1 ≤ d i := by
      intro i
      have := Finset.prod_ne_zero_iff.mp h1 i (mem_univ _)
      rcases Nat.eq_zero_or_pos (d i) with h | h
      · simp [h] at this
      · exact h
    refine ⟨hd1, ?_⟩
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
    have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
    have hlogN : 0 < log N := Real.log_pos hN1
    have hd1' : ∀ l, (1 : ℝ) ≤ d l := fun l => by exact_mod_cast hd1 l
    have ht : ∀ l, 0 ≤ log (d l) / log N := fun l =>
      div_nonneg (Real.log_nonneg (hd1' l)) hlogN.le
    have hs := hsupp j _ ht hj
    have hpos : 0 < ∏ i, (d i : ℝ) := Finset.prod_pos fun i _ => by linarith [hd1' i]
    rw [← Finset.sum_div, div_le_iff₀ hlogN,
      ← Real.log_prod (fun i _ => by linarith [hd1' i]),
      ← Real.log_rpow (by positivity)] at hs
    exact (Real.log_le_log_iff hpos (by positivity)).mp hs
  · exact absurd rfl hd

lemma abs_mu_real_le_one (n : ℕ) : |((μ n : ℤ) : ℝ)| ≤ 1 := by
  rw [← Int.cast_abs]
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

lemma lam_abs_le {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ j l t, |F j l t| ≤ M) (N Z : ℕ) (d : Fin k → ℕ) :
    |lam F N Z d| ≤ m * M ^ k := by
  have hC : 0 ≤ (m : ℝ) * M ^ k := by positivity
  unfold lam
  split_ifs
  · rw [abs_mul, Finset.abs_prod]
    have h1 : ∏ i, |((μ (d i) : ℤ) : ℝ)| ≤ 1 :=
      Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => abs_mu_real_le_one _)
    have h2 : |∑ j, ∏ l, F j l (log (d l) / log N)| ≤ m * M ^ k := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have : ∀ j ∈ (univ : Finset (Fin m)), |∏ l, F j l (log (d l) / log N)| ≤ M ^ k := by
        intro j _
        rw [Finset.abs_prod]
        calc ∏ l, |F j l (log (d l) / log N)| ≤ ∏ _l : Fin k, M :=
              Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun l _ => hM _ _ _)
          _ = M ^ k := by simp
      refine (Finset.sum_le_sum this).trans ?_
      simp
    calc (∏ i, |((μ (d i) : ℤ) : ℝ)|) * |∑ j, ∏ l, F j l (log (d l) / log N)|
        ≤ 1 * (m * M ^ k) := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
      _ = m * M ^ k := one_mul _
  · simpa using hC

lemma sum_inv_sq_le_two (N : ℕ) : ∑ n ∈ Icc 1 N, 1 / (n : ℝ) ^ 2 ≤ 2 := by
  have h := sum_Ioo_inv_sq_le (α := ℝ) 0 (N + 1)
  have he : Icc 1 N = Ioo 0 (N + 1) := by
    ext x; simp [Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  rw [he]
  simpa [one_div] using h

lemma sum_box_le (k N : ℕ) :
    ∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), ∏ i, 1 / (d i : ℝ) ^ 2 ≤ 2 ^ k := by
  rw [← sum_pow' (Icc 1 N) (fun n : ℕ => 1 / (n : ℝ) ^ 2) k]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) (sum_inv_sq_le_two N) k

lemma sum_lam_le {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (δ : ℝ)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (M : ℝ) (hM0 : 0 ≤ M) (hM : ∀ j l t, |F j l t| ≤ M) (N Z : ℕ) (hN : 2 ≤ N) :
    ∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), |lam F N Z d| ≤
      m * M ^ k * ((N : ℝ) ^ δ) ^ 2 * 2 ^ k := by
  set C : ℝ := m * M ^ k with hCdef
  set X : ℝ := (N : ℝ) ^ δ with hXdef
  have hC : 0 ≤ C := by positivity
  have hX : 0 ≤ X := by positivity
  have hterm : ∀ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N),
      |lam F N Z d| ≤ C * X ^ 2 * ∏ i, 1 / (d i : ℝ) ^ 2 := by
    intro d _
    by_cases h : lam F N Z d = 0
    · rw [h, abs_zero]
      exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity)
    · obtain ⟨hd1, hprod⟩ := lam_support F δ hsupp N Z hN d h
      have hpos : 0 < ∏ i, (d i : ℝ) :=
        Finset.prod_pos fun i _ => by exact_mod_cast hd1 i
      have he : ∏ i, 1 / (d i : ℝ) ^ 2 = 1 / (∏ i, (d i : ℝ)) ^ 2 := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one, Finset.prod_pow]
      have h1 : 1 ≤ X ^ 2 * ∏ i, 1 / (d i : ℝ) ^ 2 := by
        rw [he, mul_one_div, one_le_div (by positivity)]
        exact pow_le_pow_left₀ hpos.le hprod 2
      calc |lam F N Z d| ≤ C := lam_abs_le F M hM0 hM N Z d
        _ = C * 1 := (mul_one C).symm
        _ ≤ C * (X ^ 2 * ∏ i, 1 / (d i : ℝ) ^ 2) := mul_le_mul_of_nonneg_left h1 hC
        _ = C * X ^ 2 * ∏ i, 1 / (d i : ℝ) ^ 2 := (mul_assoc _ _ _).symm
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_box_le k N) (by positivity)

lemma W_le (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 2) (N : ℕ) (hN : 2 ≤ N) (W : ℕ)
    (hW : W ≤ primorial ⌊ε * log N⌋₊) : (W : ℝ) ≤ (N : ℝ) ^ (7 / 10 : ℝ) := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hL : 0 < log N := Real.log_pos hN1
  set X0 := ⌊ε * log N⌋₊ with hX0def
  have hX0 : (X0 : ℝ) ≤ ε * log N := Nat.floor_le (by positivity)
  have hlog4 : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h2 := Real.log_two_lt_d9
  have h2pos : 0 < log 2 := Real.log_pos (by norm_num)
  have key : (X0 : ℝ) * log 4 ≤ log N * (7 / 10) := by
    rw [hlog4]
    have a1 : (X0 : ℝ) * (2 * log 2) ≤ ε * log N * (2 * log 2) :=
      mul_le_mul_of_nonneg_right hX0 (by positivity)
    have a2 : 0 ≤ (1 / 2 - ε) * log N * log 2 := by
      have : 0 ≤ 1 / 2 - ε := by linarith
      positivity
    nlinarith
  calc (W : ℝ) ≤ ((4 ^ X0 : ℕ) : ℝ) := by exact_mod_cast hW.trans (primorial_le_four_pow _)
    _ = exp ((X0 : ℝ) * log 4) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]; push_cast; ring
    _ ≤ exp (log N * (7 / 10)) := Real.exp_le_exp.mpr key
    _ = (N : ℝ) ^ (7 / 10 : ℝ) := (Real.rpow_def_of_pos hNpos _).symm

lemma rhs_ge {k : ℕ} (η I : ℝ) (hη : 0 < η) (hI : 0 < I) (N W : ℕ) (hN : 2 ≤ N) (hW : 0 < W) :
    η * ((N : ℝ) / W * (1 / log N) ^ k) * I ≤
      η * ((N : ℝ) / W * (W / (φ W * log N)) ^ k) * I := by
  have hN1 : (1 : ℝ) < N := by exact_mod_cast hN
  have hL : 0 < log N := Real.log_pos hN1
  have hφ : 0 < (φ W : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  have hφW : (φ W : ℝ) ≤ W := by exact_mod_cast Nat.totient_le W
  have hWpos : (0 : ℝ) < W := by exact_mod_cast hW
  have h1 : 1 / log N ≤ W / (φ W * log N) := by
    calc 1 / log N = W / (W * log N) := by field_simp
      _ ≤ W / (φ W * log N) :=
        div_le_div_of_nonneg_left hWpos.le (by positivity)
          (mul_le_mul_of_nonneg_right hφW hL.le)
  have h2 : (1 / log N) ^ k ≤ (W / (φ W * log N)) ^ k :=
    pow_le_pow_left₀ (by positivity) h1 k
  have h3 : (0 : ℝ) ≤ N / W := by positivity
  gcongr

lemma eventually_log_pow (k : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (log N) ^ k ≤ c * (N : ℝ) ^ (1 / 20 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1 / 20)).bound hc
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 1))
  refine ⟨⌈x0⌉₊, fun N hN => ?_⟩
  have hx : x0 ≤ N := (Nat.le_ceil x0).trans (by exact_mod_cast hN)
  obtain ⟨h1, h2⟩ := hx0 N hx
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  exact (le_abs_self _).trans h1

theorem error_small {k m : ℕ} (hk : 0 < k) (F : Fin m → Fin k → ℝ → ℝ)
    (hF : ∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l) ∧ ∀ t, 0 ≤ F j l t)
    (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 20)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 2) (η I : ℝ) (hη : 0 < η) (hI : 0 < I) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → ∀ Z W : ℕ, 0 < W → W ≤ primorial ⌊ε * log N⌋₊ →
      (∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), |lam F N Z d|) ^ 2 ≤
        η * ((N : ℝ) / W * (W / (φ W * log N)) ^ k) * I := by
  have hB : ∀ j l, ∃ B : ℝ, ∀ t, ‖F j l t‖ ≤ B := fun j l =>
    (hF j l).1.continuous.bounded_above_of_compact_support (hF j l).2.1
  choose B hB using hB
  set M : ℝ := ∑ j, ∑ l, |B j l| with hMdef
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : ∀ j l t, |F j l t| ≤ M := by
    intro j l t
    calc |F j l t| ≤ B j l := by simpa [Real.norm_eq_abs] using hB j l t
      _ ≤ |B j l| := le_abs_self _
      _ ≤ ∑ l', |B j l'| :=
        Finset.single_le_sum (f := fun l' => |B j l'|) (fun _ _ => abs_nonneg _) (mem_univ l)
      _ ≤ M :=
        Finset.single_le_sum (f := fun j' => ∑ l', |B j' l'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ j)
  set C : ℝ := m * M ^ k with hCdef
  have hC : 0 ≤ C := by positivity
  set K : ℝ := C ^ 2 * 4 ^ k with hKdef
  have hK : 0 ≤ K := by positivity
  set c : ℝ := η * I / (K + 1) with hcdef
  have hc : 0 < c := by positivity
  have hcK : c * (K + 1) = η * I := by rw [hcdef]; field_simp
  obtain ⟨N1, hN1⟩ := eventually_log_pow k c hc
  refine ⟨max 2 N1, le_max_left _ _, ?_⟩
  intro N hN Z W hW0 hW
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hNN1 : N1 ≤ N := (le_max_right _ _).trans hN
  have hNr : (1 : ℝ) < N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hL : 0 < log N := Real.log_pos hNr
  set u : ℝ := (N : ℝ) ^ (1 / 20 : ℝ) with hudef
  have hu1 : 1 ≤ u := Real.one_le_rpow hNr.le (by norm_num)
  have hu0 : 0 < u := by linarith
  have hupow : ∀ n : ℕ, u ^ n = (N : ℝ) ^ ((1 / 20 : ℝ) * n) := by
    intro n
    rw [hudef, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
  have hNu : (N : ℝ) = u ^ 20 := by
    rw [hupow]; norm_num
  have hWu : (W : ℝ) ≤ u ^ 14 := by
    rw [hupow]; norm_num
    exact W_le ε hε0 hε N hN2 W hW
  have hWpos : (0 : ℝ) < W := by exact_mod_cast hW0
  -- LHS
  set S := ∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), |lam F N Z d| with hSdef
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hX : (N : ℝ) ^ δ ≤ u :=
    Real.rpow_le_rpow_of_exponent_le hNr.le hδ.le
  have hS : S ≤ C * u ^ 2 * 2 ^ k := by
    refine (sum_lam_le F δ hsupp M hM0 hM N Z hN2).trans ?_
    have : ((N : ℝ) ^ δ) ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ (by positivity) hX 2
    gcongr
  have hS2 : S ^ 2 ≤ K * u ^ 4 := by
    calc S ^ 2 ≤ (C * u ^ 2 * 2 ^ k) ^ 2 := pow_le_pow_left₀ hS0 hS 2
      _ = K * u ^ 4 := by
        rw [hKdef, show (4 : ℝ) ^ k = (2 ^ k) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
        ring
  -- RHS
  refine hS2.trans ?_
  refine le_trans ?_ (rhs_ge η I hη hI N W hN2 hW0)
  have hNW : u ^ 6 ≤ (N : ℝ) / W := by
    rw [le_div_iff₀ hWpos, hNu]
    calc u ^ 6 * W ≤ u ^ 6 * u ^ 14 := mul_le_mul_of_nonneg_left hWu (by positivity)
      _ = u ^ 20 := by ring
  have hlog := hN1 N hNN1
  have hLk : 0 < (log N) ^ k := by positivity
  have hmain : K * u ^ 4 * (log N) ^ k ≤ η * I * u ^ 6 := by
    calc K * u ^ 4 * (log N) ^ k ≤ K * u ^ 4 * (c * u) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ (K + 1) * u ^ 4 * (c * u) := by gcongr; linarith
      _ = c * (K + 1) * u ^ 5 := by ring
      _ = η * I * u ^ 5 := by rw [hcK]
      _ ≤ η * I * u ^ 6 := by
        gcongr
        · norm_num
  calc K * u ^ 4 ≤ η * I * u ^ 6 / (log N) ^ k := by rw [le_div_iff₀ hLk]; exact hmain
    _ = η * (u ^ 6 * (1 / log N) ^ k) * I := by rw [one_div_pow]; field_simp
    _ ≤ η * ((N : ℝ) / W * (1 / log N) ^ k) * I := by gcongr



lemma mem_P_iff {L : ℝ} (hL : 0 ≤ L) (Z p : ℕ) :
    p ∈ (range (⌊L⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z) ↔ p.Prime ∧ (p:ℝ) ≤ L ∧ p ≠ Z := by
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff, Nat.le_floor_iff hL]
  tauto

lemma star {k : ℕ} {L : ℝ} {Z b n p : ℕ} {h : Fin k → ℕ}
    (hb : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ L → p ≠ Z → ∀ i, ¬ p ∣ b + h i)
    (hn : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ L → p ≠ Z → n ≡ b [MOD p])
    (hp : p.Prime) (hpL : (p:ℝ) ≤ L) (hpZ : p ≠ Z) (i : Fin k) (hdiv : p ∣ n + h i) : False := by
  apply hb p hp hpL hpZ i
  exact Nat.modEq_zero_iff_dvd.1
    (((hn p hp hpL hpZ).add_right (h i)).symm.trans (Nat.modEq_zero_iff_dvd.2 hdiv))

lemma ne_Z {k : ℕ} {d e : Fin k → ℕ} {Z p : ℕ}
    (hdZ : (∏ i, d i).Coprime Z) (heZ : (∏ i, e i).Coprime Z) (hp : p.Prime) (i : Fin k)
    (hpi : p ∣ d i * e i) : p ≠ Z := by
  rintro rfl
  rcases (Nat.Prime.dvd_mul hp).1 hpi with h | h
  · have := Nat.Coprime.coprime_dvd_left (h.trans (Finset.dvd_prod_of_mem d (mem_univ i))) hdZ
    exact hp.one_lt.ne' ((Nat.coprime_self _).1 this)
  · have := Nat.Coprime.coprime_dvd_left (h.trans (Finset.dvd_prod_of_mem e (mem_univ i))) heZ
    exact hp.one_lt.ne' ((Nat.coprime_self _).1 this)

lemma dvd_of_dvd_de {p a b x : ℕ} (hp : p.Prime) (hpi : p ∣ a * b) (ha : a ∣ x) (hb : b ∣ x) :
    p ∣ x := by
  rcases (Nat.Prime.dvd_mul hp).1 hpi with h | h
  · exact h.trans ha
  · exact h.trans hb

lemma small_of_two {k : ℕ} {L : ℝ} {h : Fin k → ℕ}
    (hh : ∀ i j, i < j → ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p:ℝ) ≤ L)
    {p n : ℕ} (hp : p.Prime) {i j : Fin k} (hij : i ≠ j) (hi : p ∣ n + h i) (hj : p ∣ n + h j) :
    (p:ℝ) ≤ L := by
  have hi' : (p:ℤ) ∣ (n:ℤ) + h i := by exact_mod_cast hi
  have hj' : (p:ℤ) ∣ (n:ℤ) + h j := by exact_mod_cast hj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact hh i j hlt p hp (by have := dvd_sub hj' hi'; ring_nf at this ⊢; exact this)
  · exact hh j i hlt p hp (by have := dvd_sub hi' hj'; ring_nf at this ⊢; exact this)

lemma bad_case {k : ℕ} {L : ℝ} {Z b n W : ℕ} {P : Finset ℕ} {h d e : Fin k → ℕ}
    (hZ : Z = 1 ∨ Z.Prime)
    (hh : ∀ i j, i < j → ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p:ℝ) ≤ L)
    (hb : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ L → p ≠ Z → ∀ i, ¬ p ∣ b + h i)
    (hP : ∀ p, p ∈ P ↔ p.Prime ∧ (p:ℝ) ≤ L ∧ p ≠ Z) (hW : W = ∏ p ∈ P, p)
    (hdZ : (∏ i, d i).Coprime Z) (heZ : (∏ i, e i).Coprime Z)
    (hc : ¬ ((∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z)))
    (hn1 : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ L → p ≠ Z → n ≡ b [MOD p])
    (hn2 : ∀ i, d i ∣ n + h i) (hn3 : ∀ i, e i ∣ n + h i) : False := by
  rw [not_and_or] at hc
  rcases hc with hc | hc
  · push Not at hc
    obtain ⟨i, j, hij, hcop⟩ := hc
    obtain ⟨p, hp, hpi, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.1 hcop
    have hi := dvd_of_dvd_de hp hpi (hn2 i) (hn3 i)
    have hj := dvd_of_dvd_de hp hpj (hn2 j) (hn3 j)
    exact star hb hn1 hp (small_of_two hh hp hij hi hj) (ne_Z hdZ heZ hp i hpi) i hi
  · obtain ⟨p, hp, hp1, hp2⟩ := Nat.Prime.not_coprime_iff_dvd.1 hc
    obtain ⟨i, -, hpi⟩ := (Nat.Prime.prime hp).dvd_finsetProd_iff _ |>.1 hp1
    have hpZ := ne_Z hdZ heZ hp i hpi
    have hi := dvd_of_dvd_de hp hpi (hn2 i) (hn3 i)
    rcases (Nat.Prime.dvd_mul hp).1 hp2 with hW' | hZ'
    · rw [hW] at hW'
      obtain ⟨q, hq, hpq⟩ := (Nat.Prime.prime hp).dvd_finsetProd_iff _ |>.1 hW'
      have hqP := (hP q).1 hq
      rw [← (Nat.prime_dvd_prime_iff_eq hp hqP.1).1 hpq] at hqP
      exact star hb hn1 hp hqP.2.1 hpZ i hi
    · rcases hZ with rfl | hZp
      · exact hp.one_lt.ne' (Nat.dvd_one.1 hZ')
      · exact hpZ ((Nat.prime_dvd_prime_iff_eq hp hZp).1 hZ')


-- Adapted from AxiomMath/PrimeGapsLib (Apache 2.0): PrimeGapsTheory/Sieve/CRT.lean
theorem crt2 (a b : ℤ) (hab : IsCoprime a b) (r1 r2 : ℤ) :
    ∃ x : ℤ, x ≡ r1 [ZMOD a] ∧ x ≡ r2 [ZMOD b] := by
  obtain ⟨u, v, huv⟩ := hab
  refine ⟨r1 * (v * b) + r2 * (u * a), Int.modEq_iff_dvd.2 ⟨r1 * u - r2 * u, ?_⟩,
    Int.modEq_iff_dvd.2 ⟨r2 * v - r1 * v, ?_⟩⟩
  · linear_combination (-r1) * huv
  · linear_combination (-r2) * huv

-- Adapted from AxiomMath/PrimeGapsLib (Apache 2.0): PrimeGapsTheory/Sieve/CRT.lean
theorem crt2_equiv (a b : ℤ) (hab : IsCoprime a b) (x : ℤ) (p : ℤ) :
    (p ≡ x [ZMOD a] ∧ p ≡ x [ZMOD b]) ↔ p ≡ x [ZMOD a * b] := by
  rw [Int.modEq_iff_dvd, Int.modEq_iff_dvd, Int.modEq_iff_dvd]
  exact ⟨fun h ↦ hab.mul_dvd h.1 h.2,
    fun h ↦ ⟨(dvd_mul_right a b).trans h, (dvd_mul_left b a).trans h⟩⟩

-- Adapted from AxiomMath/PrimeGapsLib (Apache 2.0): PrimeGapsTheory/Sieve/CRT.lean
theorem crt_equiv {ι : Type*} (s : Finset ι) (M R : ι → ℤ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (M i) (M j)) :
    ∃ x : ℤ, ∀ p, (∀ i ∈ s, p ≡ R i [ZMOD M i]) ↔ p ≡ x [ZMOD ∏ i ∈ s, M i] := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, fun p ↦ by simp [Int.ModEq]⟩
  | @insert a s ha ih =>
    obtain ⟨x, hx⟩ := ih fun i hi j hj hij ↦
      hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    have hcopP : IsCoprime (M a) (∏ i ∈ s, M i) := IsCoprime.prod_right fun i hi ↦
      hcop a (mem_insert_self a s) i (mem_insert_of_mem hi) (by rintro rfl; exact ha hi)
    obtain ⟨y, hy1, hy2⟩ := crt2 (M a) (∏ i ∈ s, M i) hcopP (R a) x
    refine ⟨y, fun p ↦ ?_⟩
    rw [Finset.prod_insert ha, ← crt2_equiv (M a) (∏ i ∈ s, M i) hcopP y p]
    refine ⟨fun hp ↦ ⟨(hp a (mem_insert_self a s)).trans hy1.symm,
      ((hx p).mp fun i hi ↦ hp i (mem_insert_of_mem hi)).trans hy2.symm⟩, ?_⟩
    rintro ⟨hpa, hps⟩ i hi
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hpa.trans hy1
    · exact (hx p).mpr (hps.trans hy2) i hi'

lemma forall_disjSum {α β : Type*} {s : Finset α} {t : Finset β} (Q : α ⊕ β → Prop) :
    (∀ x ∈ s.disjSum t, Q x) ↔ (∀ a ∈ s, Q (Sum.inl a)) ∧ (∀ b ∈ t, Q (Sum.inr b)) := by
  constructor
  · intro H
    exact ⟨fun a ha => H _ (inl_mem_disjSum.2 ha), fun b hb => H _ (inr_mem_disjSum.2 hb)⟩
  · rintro ⟨H1, H2⟩ x hx
    rcases x with a | b
    · exact H1 a (inl_mem_disjSum.1 hx)
    · exact H2 b (inr_mem_disjSum.1 hx)

lemma lcm_dvd_de (a b : ℕ) : a.lcm b ∣ a * b :=
  Nat.lcm_dvd (dvd_mul_right a b) (dvd_mul_left b a)

lemma prime_coprime_lcm {k : ℕ} {P : Finset ℕ} {W p : ℕ} {d e : Fin k → ℕ}
    (hW : W = ∏ p ∈ P, p) (c2 : (∏ i, d i * e i).Coprime W) (hp : p.Prime) (hpP : p ∈ P)
    (i : Fin k) : p.Coprime ((d i).lcm (e i)) := by
  refine (Nat.Prime.coprime_iff_not_dvd hp).2 fun hpl => ?_
  have h1 : p ∣ ∏ i, d i * e i :=
    (hpl.trans (lcm_dvd_de _ _)).trans (Finset.dvd_prod_of_mem (fun i => d i * e i) (mem_univ i))
  have h2 : p ∣ W := hW ▸ Finset.dvd_prod_of_mem (fun p => p) hpP
  have := Nat.Coprime.coprime_dvd_left h1 (Nat.Coprime.coprime_dvd_right h2 c2)
  exact hp.one_lt.ne' ((Nat.coprime_self _).1 this)

lemma moduli_coprime {k : ℕ} {P : Finset ℕ} {W : ℕ} {d e : Fin k → ℕ}
    (hPp : ∀ p ∈ P, p.Prime) (hW : W = ∏ p ∈ P, p)
    (c1 : ∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) (c2 : (∏ i, d i * e i).Coprime W) :
    ∀ x ∈ P.disjSum (univ : Finset (Fin k)), ∀ y ∈ P.disjSum (univ : Finset (Fin k)), x ≠ y →
      IsCoprime ((Sum.elim id (fun i => (d i).lcm (e i)) x : ℕ) : ℤ)
        ((Sum.elim id (fun i => (d i).lcm (e i)) y : ℕ) : ℤ) := by
  intro x hx y hy hxy
  rw [Nat.isCoprime_iff_coprime]
  rcases x with p | i <;> rcases y with p' | j
  · simp only [Sum.elim_inl, id]
    exact (Nat.coprime_primes (hPp p (inl_mem_disjSum.1 hx)) (hPp p' (inl_mem_disjSum.1 hy))).2
      (fun h => hxy (h ▸ rfl))
  · exact prime_coprime_lcm hW c2 (hPp p (inl_mem_disjSum.1 hx)) (inl_mem_disjSum.1 hx) j
  · exact (prime_coprime_lcm hW c2 (hPp p' (inl_mem_disjSum.1 hy)) (inl_mem_disjSum.1 hy) i).symm
  · simp only [Sum.elim_inr]
    have hij : i ≠ j := fun h => hxy (h ▸ rfl)
    exact Nat.Coprime.coprime_dvd_right (lcm_dvd_de _ _)
      (Nat.Coprime.coprime_dvd_left (lcm_dvd_de _ _) (c1 i j hij))

lemma lcm_part {d e m h : ℕ} : (d ∣ m + h ∧ e ∣ m + h) ↔
    (m : ℤ) ≡ -(h : ℤ) [ZMOD ((d.lcm e : ℕ) : ℤ)] := by
  rw [← Nat.lcm_dvd_iff, Int.modEq_iff_dvd, show -(h : ℤ) - m = -((m + h : ℕ) : ℤ) by push_cast; ring,
    dvd_neg, Int.natCast_dvd_natCast]

lemma pred_iff {k : ℕ} {L : ℝ} {Z b n : ℕ} {P : Finset ℕ} {h d e : Fin k → ℕ}
    (hP : ∀ p, p ∈ P ↔ p.Prime ∧ (p:ℝ) ≤ L ∧ p ≠ Z) :
    ((∀ p : ℕ, p.Prime → (p:ℝ) ≤ L → p ≠ Z → n ≡ b [MOD p]) ∧
        (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)) ↔
      ∀ x ∈ P.disjSum (univ : Finset (Fin k)),
        (n:ℤ) ≡ (Sum.elim (fun _ => (b:ℤ)) (fun i => -(h i:ℤ)) x)
          [ZMOD ((Sum.elim id (fun i => (d i).lcm (e i)) x : ℕ) : ℤ)] := by
  rw [forall_disjSum]
  simp only [Sum.elim_inl, Sum.elim_inr, id, Int.natCast_modEq_iff, mem_univ, true_implies,
    ← lcm_part, forall_and]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro H p hp
    obtain ⟨h1, h2, h3⟩ := (hP p).1 hp
    exact H p h1 h2 h3
  · intro H p h1 h2 h3
    exact H p ((hP p).2 ⟨h1, h2, h3⟩)

lemma count_bound (N q r : ℕ) (hq : 0 < q) :
    |(#{x ∈ Ioc N (2*N) | x ≡ r [MOD q]} : ℝ) - N / q| ≤ 1 := by
  have h := Nat.Ioc_filter_modEq_card N (2*N) hq r
  set A : ℚ := ((N:ℚ) - r) / q with hA
  set B : ℚ := ((2*N:ℚ) - r) / q with hB
  have hq' : (0:ℚ) < q := by exact_mod_cast hq
  have hAB : B - A = N / q := by rw [hA, hB]; field_simp; ring
  have hAB' : A ≤ B := by rw [hA, hB]; gcongr; linarith [(Nat.cast_nonneg N : (0:ℚ) ≤ N)]
  have h2 : (#{x ∈ Ioc N (2*N) | x ≡ r [MOD q]} : ℤ) = ⌊B⌋ - ⌊A⌋ := by
    rw [h]; push_cast; rw [← hB]
    exact max_eq_left (by linarith [Int.floor_le_floor hAB'])
  have h3 : (#{x ∈ Ioc N (2*N) | x ≡ r [MOD q]} : ℚ) = ((⌊B⌋ - ⌊A⌋ : ℤ) : ℚ) := by
    exact_mod_cast h2
  have h4 : |(#{x ∈ Ioc N (2*N) | x ≡ r [MOD q]} : ℚ) - N / q| ≤ 1 := by
    rw [h3, ← hAB, abs_le]; push_cast
    have := Int.floor_le A; have := Int.floor_le B
    have := Int.lt_floor_add_one A; have := Int.lt_floor_add_one B
    constructor <;> linarith
  have h5 : ((|(#{x ∈ Ioc N (2*N) | x ≡ r [MOD q]} : ℚ) - N / q| : ℚ) : ℝ) ≤ 1 := by
    exact_mod_cast h4
  push_cast at h5
  exact h5

lemma good_count {k : ℕ} {L : ℝ} (N Z b W : ℕ) (P : Finset ℕ) (h d e : Fin k → ℕ)
    (hP : ∀ p, p ∈ P ↔ p.Prime ∧ (p:ℝ) ≤ L ∧ p ≠ Z) (hW : W = ∏ p ∈ P, p)
    (hd : ∀ i, 1 ≤ d i) (he : ∀ i, 1 ≤ e i)
    (c1 : ∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) (c2 : (∏ i, d i * e i).Coprime W) :
    |(#{n ∈ Ioc N (2 * N) | (∀ p : ℕ, p.Prime → (p:ℝ) ≤ L → p ≠ Z → n ≡ b [MOD p]) ∧
        (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)} : ℝ) -
      (N : ℝ) / (W * ∏ i, ((d i).lcm (e i) : ℝ))| ≤ 1 := by
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => ((hP p).1 hp).1
  obtain ⟨x, hx⟩ := crt_equiv (P.disjSum (univ : Finset (Fin k)))
    (fun a => ((Sum.elim id (fun i => (d i).lcm (e i)) a : ℕ) : ℤ))
    (Sum.elim (fun _ => (b:ℤ)) (fun i => -(h i:ℤ))) (moduli_coprime hPp hW c1 c2)
  set q : ℕ := W * ∏ i, (d i).lcm (e i) with hq
  have hprod : ∏ a ∈ P.disjSum (univ : Finset (Fin k)),
      ((Sum.elim id (fun i => (d i).lcm (e i)) a : ℕ) : ℤ) = (q : ℤ) := by
    rw [Finset.prod_disjSum, hq, hW]; push_cast; rfl
  have hqpos : 0 < q := Nat.mul_pos (hW ▸ Finset.prod_pos fun p hp => (hPp p hp).pos)
    (Finset.prod_pos fun i _ => Nat.lcm_pos (hd i) (he i))
  have hxq : x ≡ ((x % (q:ℤ)).toNat : ℤ) [ZMOD q] := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hqpos.ne'))]
    exact (Int.mod_modEq x q).symm
  have hiff : ∀ n : ℕ, ((∀ p : ℕ, p.Prime → (p:ℝ) ≤ L → p ≠ Z → n ≡ b [MOD p]) ∧
        (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)) ↔ n ≡ (x % (q:ℤ)).toNat [MOD q] := by
    intro n
    rw [pred_iff hP, hx, hprod, ← Int.natCast_modEq_iff]
    exact ⟨fun H => H.trans hxq, fun H => H.trans hxq.symm⟩
  rw [Finset.filter_congr (fun n _ => hiff n)]
  have := count_bound N q (x % (q:ℤ)).toNat hqpos
  have hqr : (q:ℝ) = W * ∏ i, ((d i).lcm (e i) : ℝ) := by rw [hq]; push_cast; rfl
  rwa [hqr] at this


theorem pair_count {k : ℕ} (N Z : ℕ) (hN : 2 ≤ N) (hZ : Z = 1 ∨ Z.Prime) (ε : ℝ) (hε : 0 < ε)
    (h : Fin k → ℕ) (b : ℕ)
    (hh : ∀ i j, i < j → ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p:ℝ) ≤ ε * log (N:ℝ))
    (hb : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log (N:ℝ) → p ≠ Z → ∀ i, ¬ p ∣ b + h i)
    (W : ℕ) (hW : W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p)
    (d e : Fin k → ℕ) (hd : ∀ i, 1 ≤ d i) (he : ∀ i, 1 ≤ e i)
    (hdZ : (∏ i, d i).Coprime Z) (heZ : (∏ i, e i).Coprime Z) :
    |(#{n ∈ Ioc N (2 * N) | (∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p]) ∧
        (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)} : ℝ) -
      (if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z)
        then (N : ℝ) / (W * ∏ i, ((d i).lcm (e i) : ℝ)) else 0)| ≤ 1 := by
  have hL : 0 ≤ ε * log (N:ℝ) :=
    mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  have hP := fun p => mem_P_iff hL Z p
  split_ifs with hc
  · exact good_count N Z b W _ h d e hP hW hd he hc.1
      (Nat.Coprime.coprime_dvd_right (dvd_mul_right W Z) hc.2)
  · rw [Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun n _ hn =>
      bad_case hZ hh hb hP hW hdZ heZ hc hn.1 hn.2.1 hn.2.2)]
    simp


theorem lam_mem_box {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (δ : ℝ) (hδ1 : δ ≤ 1)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (N Z : ℕ) (hN : 2 ≤ N) (d : Fin k → ℕ) (hd : lam F N Z d ≠ 0) :
    d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N) := by
  obtain ⟨h1, hp⟩ := lam_support F δ hsupp N Z hN d hd
  rw [Fintype.mem_piFinset]
  intro i
  refine Finset.mem_Icc.2 ⟨h1 i, ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hi0 : d i ≤ ∏ j, d j :=
    Finset.single_le_prod' (f := d) (fun j _ => h1 j) (Finset.mem_univ i)
  have hi : (d i : ℝ) ≤ ∏ j, (d j : ℝ) := by exact_mod_cast hi0
  have : (N : ℝ) ^ δ ≤ N := by
    calc (N : ℝ) ^ δ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hδ1
      _ = N := Real.rpow_one _
  exact_mod_cast hi.trans (hp.trans this)

theorem lam_coprime {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (N Z : ℕ) (d : Fin k → ℕ)
    (hd : lam F N Z d ≠ 0) : (∏ i, d i).Coprime Z := by
  by_contra hc
  exact hd (by simp [lam, hc])

theorem ite_mul_ite' (P Q : Prop) [Decidable P] [Decidable Q] (a b : ℝ) :
    (if P then a else 0) * (if Q then b else 0) = if P ∧ Q then a * b else 0 := by
  split_ifs <;> simp_all

theorem sum_ite_card {α : Type*} (s : Finset α) (Q : α → Prop) [DecidablePred Q] (c : ℝ) :
    ∑ n ∈ s, (if Q n then c else 0) = c * (#{n ∈ s | Q n} : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem inner_eq {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (δ : ℝ) (hδ1 : δ ≤ 1)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (N Z : ℕ) (hN : 2 ≤ N) (h : Fin k → ℕ) (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ Fintype.piFinset (fun i => (n + h i).divisors), lam F N Z d =
      ∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N),
        (if ∀ i, d i ∣ n + h i then lam F N Z d else 0) := by
  rw [← Finset.sum_filter]
  symm
  apply Finset.sum_subset
  · intro d hd
    rw [Finset.mem_filter] at hd
    rw [Fintype.mem_piFinset]
    intro i
    exact Nat.mem_divisors.2 ⟨hd.2 i, by omega⟩
  · intro d hd hnot
    by_contra hne
    apply hnot
    rw [Finset.mem_filter]
    refine ⟨lam_mem_box F δ hδ1 hsupp N Z hN d hne, fun i => ?_⟩
    rw [Fintype.mem_piFinset] at hd
    exact Nat.dvd_of_mem_divisors (hd i)

theorem main_ineq {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (δ : ℝ) (hδ1 : δ ≤ 1)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : 2 ≤ N) (Z : ℕ) (hZ : Z = 1 ∨ Z.Prime)
    (h : Fin k → ℕ) (b : ℕ)
    (hh : ∀ i j, i < j → ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p:ℝ) ≤ ε * log (N:ℝ))
    (hb : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log (N:ℝ) → p ≠ Z → ∀ i, ¬ p ∣ b + h i)
    (W : ℕ) (hW : W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p)
    (w : ℕ → ℝ) (hw : ∀ n, w n = if ∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p] then
      (∑ d ∈ Fintype.piFinset fun i => (n + h i).divisors, if (∏ i, d i).Coprime Z then
      (∏ i, (μ (d i) : ℝ)) * ∑ j, ∏ l, F j l (log (d l) / log N) else 0) ^ 2 else 0) :
    ∑ n ∈ Ioc N (2 * N), w n ≤ N / W *
      (∑ d ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
      if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, ((d i).lcm (e i) : ℝ) else 0) +
      (∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), |lam F N Z d|) ^ 2 := by
  set K := Fintype.piFinset (fun _ : Fin k => Icc 1 N) with hK
  set L := lam F N Z with hL
  -- the congruence condition and the count
  set cnt : (Fin k → ℕ) → (Fin k → ℕ) → ℝ := fun d e =>
    (#{n ∈ Ioc N (2 * N) | (∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p]) ∧
        (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)} : ℝ) with hcnt
  set T : (Fin k → ℕ) → (Fin k → ℕ) → ℝ := fun d e =>
    if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z)
        then (N : ℝ) / (W * ∏ i, ((d i).lcm (e i) : ℝ)) else 0 with hT
  -- Step 1: expand the sum of weights
  have hsum : ∑ n ∈ Ioc N (2 * N), w n = ∑ d ∈ K, ∑ e ∈ K, L d * L e * cnt d e := by
    have hpt : ∀ n ∈ Ioc N (2 * N), w n = ∑ d ∈ K, ∑ e ∈ K,
        (if (∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p]) ∧
          (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i) then L d * L e else 0) := by
      intro n hn
      have hn0 : 0 < n := by rw [Finset.mem_Ioc] at hn; omega
      rw [hw n]
      have hinner := inner_eq F δ hδ1 hsupp N Z hN h n hn0
      simp only [lam] at hinner
      rw [hinner]
      split_ifs with hc
      · rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
        rw [ite_mul_ite']
        exact if_congr ⟨fun h => ⟨hc, h⟩, fun h => h.2⟩ rfl rfl
      · simp [hc]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [sum_ite_card]
  -- Step 2: the main term
  have hmain : (N : ℝ) / W *
      (∑ d ∈ K, ∑ e ∈ K,
      if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, ((d i).lcm (e i) : ℝ) else 0) =
      ∑ d ∈ K, ∑ e ∈ K, L d * L e * T d e := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [hT]
    split_ifs with hc
    · have hde : ∀ x y : Fin k → ℕ, (∏ i, x i * y i).Coprime (W * Z) → (∏ i, x i).Coprime Z := by
        intro x y hxy
        have h1 : (∏ i, x i) ∣ ∏ i, x i * y i := by
          rw [Finset.prod_mul_distrib]; exact dvd_mul_right _ _
        exact Nat.Coprime.coprime_dvd_right (dvd_mul_left Z W) (Nat.Coprime.coprime_dvd_left h1 hxy)
      have hdZ := hde d e hc.2
      have heZ : (∏ i, e i).Coprime Z := by
        apply hde e d
        have : (∏ i, e i * d i) = ∏ i, d i * e i := by
          refine Finset.prod_congr rfl fun i _ => mul_comm _ _
        rw [this]; exact hc.2
      simp only [hL, lam, if_pos hdZ, if_pos heZ]
      ring
    · ring
  rw [hsum, hmain]
  -- Step 3: error bound
  have hdiff : |∑ d ∈ K, ∑ e ∈ K, L d * L e * cnt d e - ∑ d ∈ K, ∑ e ∈ K, L d * L e * T d e|
      ≤ (∑ d ∈ K, |L d|) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_le_sum fun d _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← mul_sub, abs_mul, abs_mul]
    by_cases hd : L d = 0
    · simp [hd]
    by_cases he : L e = 0
    · simp [he]
    have hpc := pair_count N Z hN hZ ε hε h b hh hb W hW d e
      (lam_support F δ hsupp N Z hN d hd).1 (lam_support F δ hsupp N Z hN e he).1
      (lam_coprime F N Z d hd) (lam_coprime F N Z e he)
    have := mul_le_mul_of_nonneg_left hpc (mul_nonneg (abs_nonneg (L d)) (abs_nonneg (L e)))
    simpa [hcnt, hT] using this
  have := (abs_le.1 hdiff).2
  linarith

theorem W_pos_le (ε : ℝ) (N Z W : ℕ)
    (hW : W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p) :
    0 < W ∧ W ≤ primorial ⌊ε * log N⌋₊ := by
  subst hW
  refine ⟨Finset.prod_pos fun p hp => (Finset.mem_filter.1 hp).2.1.pos, ?_⟩
  unfold primorial
  apply Finset.prod_le_prod_of_subset_of_one_le'
  · intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  · intro p hp _
    exact (Finset.mem_filter.1 hp).2.one_lt.le

theorem I_nonneg {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) :
    0 ≤ (∫ t in Set.univ.pi fun _ => Set.Ici (0:ℝ), (∑ j, ∏ l, deriv (F j l) (t l)) ^ 2) :=
  MeasureTheory.integral_nonneg fun _ => sq_nonneg _

theorem lam_zero_of_I_zero {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ)
    (hF : ∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l) ∧ ∀ t, 0 ≤ F j l t)
    (hI : (∫ t in Set.univ.pi fun _ => Set.Ici (0:ℝ), (∑ j, ∏ l, deriv (F j l) (t l)) ^ 2) = 0)
    (N Z : ℕ) (d : Fin k → ℕ) : lam F N Z d = 0 := by
  have hG := G_zero_of_I_zero F hF hI (fun l => log (d l) / log N)
    (fun l => div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _))
  simp only [lam]
  rw [hG]
  simp

theorem solution : H2 := by
  intro c hc k hk δ hδ0 hδ m F hF hsupp ε hε0 hε η hη
  have hδ1 : δ ≤ 1 := by linarith
  rcases (I_nonneg F).lt_or_eq with hIpos | hI0
  · obtain ⟨N₀, hN₀, hbig⟩ := error_small hk F hF δ hδ0 hδ hsupp ε hε0 hε η _ hη hIpos
    refine ⟨N₀, fun N hN Z hZ h b _ hh hb W hW A hA w hw I hI => ?_⟩
    have hN2 : 2 ≤ N := le_trans hN₀ hN
    obtain ⟨hW0, hWle⟩ := W_pos_le ε N Z W hW
    have hmain := main_ineq F δ hδ1 hsupp ε hε0 N hN2 Z (hZ.imp_right And.left) h b hh hb W hW w hw
    have herr := hbig N hN Z W hW0 hWle
    rw [hA, hI]
    linarith
  · refine ⟨2, fun N hN Z hZ h b _ hh hb W hW A hA w hw I hI => ?_⟩
    have hmain := main_ineq F δ hδ1 hsupp ε hε0 N hN Z (hZ.imp_right And.left) h b hh hb W hW w hw
    have h0 : ∀ d, lam F N Z d = 0 := lam_zero_of_I_zero F hF hI0.symm N Z
    simp only [h0, abs_zero, Finset.sum_const_zero] at hmain
    rw [hI, ← hI0]
    simpa using hmain

end Target2


theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := Target2.solution
