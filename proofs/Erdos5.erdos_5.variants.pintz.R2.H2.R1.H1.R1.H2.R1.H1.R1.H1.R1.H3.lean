import OMAReductions.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1

-- Step Erdos5.erdos_5.variants.pintz.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H3: hypothesis H3 of reduction Erdos5.erdos_5.variants.pintz.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1
-- Credit: @evowizz
-- Expansion for Banks-Freiberg-Maynard (arXiv:1404.5094) Lemma 4.5 (ii), with a self-contained proof
-- of the prime number theorem (Laplace transform, Fejer kernel, Tauberian step), the CRT expansion
-- into primes in progressions, the Bombieri-Vinogradov error, and S_phi >= 0 as an average of squares.

open Filter Real Finset MeasureTheory
open scoped Classical Nat ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace Target3

def H3 : Prop :=
∀ k : ℕ, ∀ δ : ℝ, 0 < δ → δ < 1 / 20 → ∀ (m:ℕ) (F : Fin m → Fin k → ℝ → ℝ),
(∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l) ∧ ∀ t, 0 ≤ F j l t) →
(∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ) →
∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
∀ K η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ, (Z = 1 ∨ Z.Prime) →
(∀ q₀ : ℕ, Squarefree q₀ → (q₀:ℝ) < (N:ℝ) ^ (2 * ε) →
(∀ p ∈ q₀.primeFactors, (p:ℝ) < (N:ℝ) ^ ((2 * ε) / log (log N))) →
∀ x : ℕ, N ≤ x → x ≤ 3 * N → ∃ M : ℕ → ℝ,
(∀ q ∈ (range ⌈(N:ℝ) ^ ((1:ℝ) / 2 - δ)⌉₊).filter (fun q => 0 < q ∧ q₀ ∣ q ∧ q.Coprime Z),
∀ a : ℕ, a.Coprime q →
|(∑ n ∈ (Icc 1 x).filter (fun n => n % q = a % q), Λ n) - (∑ n ∈ Icc 1 x, Λ n) / (φ q : ℝ)| ≤ M q) ∧
(∑ q ∈ (range ⌈(N:ℝ) ^ ((1:ℝ) / 2 - δ)⌉₊).filter (fun q => 0 < q ∧ q₀ ∣ q ∧ q.Coprime Z),
M q) ≤ K * N / (φ q₀ * log N ^ C)) →
∀ (h : Fin k → ℕ) b, (∀ i, h i ≤ N) →
(∀ i j, i < j → ∀ p : ℕ, p.Prime → (p:ℤ) ∣ h j - h i → (p:ℝ) ≤ ε * log N) →
(∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → ∀ i, ¬ p ∣ b + h i) →
∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
∀ w : ℕ → ℝ, (∀ n, w n = if ∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p] then
(∑ d ∈ Fintype.piFinset fun i => (n + h i).divisors, if (∏ i, d i).Coprime Z then
(∏ i, (μ (d i) : ℝ)) * ∑ j, ∏ l, F j l (log (d l) / log N) else 0) ^ 2 else 0) →
∀ i₀, (1 - η) * (N / (φ W * log N) *
∑ d ∈ Fintype.piFinset fun _ => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ => Icc 1 N,
if d i₀ = 1 ∧ e i₀ = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
(∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) ≤
(∑ n ∈ Ioc N (2 * N), if (n + h i₀).Prime then w n else 0) + η * (N / W * (W / (φ W * log N)) ^ k)


noncomputable def E (t : ℝ) : ℝ := Chebyshev.psi (exp t) * exp (-t) - 1

lemma E_meas : Measurable E := by
  have : Measurable Chebyshev.psi := Chebyshev.psi_mono.measurable
  unfold E; fun_prop

lemma E_bound : ∃ B : ℝ, 1 ≤ B ∧ ∀ t, |E t| ≤ B := by
  refine ⟨log 4 + 5, by linarith [Real.log_pos (by norm_num : (1:ℝ) < 4)], fun t => ?_⟩
  have h1 := Chebyshev.psi_le_const_mul_self (exp_pos t).le
  have h0 := Chebyshev.psi_nonneg (exp t)
  have h2 : Chebyshev.psi (exp t) * exp (-t) ≤ log 4 + 4 := by
    calc _ ≤ (log 4 + 4) * exp t * exp (-t) := by gcongr
      _ = _ := by rw [mul_assoc, ← exp_add]; simp
  have h3 : 0 ≤ Chebyshev.psi (exp t) * exp (-t) := by positivity
  have h4 := Real.log_pos (by norm_num : (1:ℝ) < 4)
  unfold E
  rw [abs_le]; constructor <;> linarith

lemma E_slow {s t : ℝ} (h : s ≤ t) : exp (s - t) * (E s + 1) ≤ E t + 1 := by
  have := Chebyshev.psi_mono (exp_le_exp.2 h)
  have h1 : exp (s - t) * exp (-s) = exp (-t) := by rw [← exp_add]; ring_nf
  unfold E
  calc _ = Chebyshev.psi (exp s) * (exp (s - t) * exp (-s)) := by ring
    _ ≤ Chebyshev.psi (exp t) * exp (-t) := by rw [h1]; gcongr
    _ = _ := by ring

/-- continuous extension of the Laplace transform -/
noncomputable def g (z : ℂ) : ℂ :=
  (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (1 : ZMod 1) (1 + z) - 1) / (1 + z)

lemma g_cont : ContinuousOn g {z | 0 ≤ z.re} := by
  unfold g
  refine ContinuousOn.div (ContinuousOn.sub ?_ continuousOn_const) (by fun_prop) ?_
  · refine (ArithmeticFunction.vonMangoldt.continuousOn_LFunctionResidueClassAux (1 : ZMod 1)).comp
      (by fun_prop) ?_
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz ⊢
    simpa using hz
  · intro z hz h
    simp only [Set.mem_ofPred_eq] at hz
    have := congrArg Complex.re h
    simp at this; linarith

lemma laplace_int {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => Complex.exp (-z * t)) (Set.Ioi 0) := by
  have := integrableOn_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0
  exact this

lemma laplace_E_int {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (E t : ℂ) * Complex.exp (-z * t)) (Set.Ioi 0) := by
  obtain ⟨B, -, hB⟩ := E_bound
  refine (laplace_int hz).bdd_mul (c := B) ?_ ?_
  · exact (Complex.measurable_ofReal.comp E_meas).aestronglyMeasurable
  · exact ae_of_all _ fun t => by simpa using hB t

lemma residue_one : (ArithmeticFunction.vonMangoldt.residueClass (1 : ZMod 1)) = fun n => Λ n := by
  ext n
  simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply]
  rw [if_pos]
  exact Subsingleton.elim _ _

lemma laplace_E {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0:ℝ), (E t : ℂ) * Complex.exp (-z * t) = g z := by
  have hz0 : z ≠ 0 := fun h => by simp [h] at hz
  have h1z : 1 + z ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hs : 1 < (1 + z).re := by simpa using hz
  have hO : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, Λ k) =O[atTop] fun n ↦ ((n : ℝ)) ^ (1:ℝ) := by
    refine Asymptotics.IsBigO.of_bound (log 4 + 4) (Eventually.of_forall fun n => ?_)
    have h := Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg (α := ℝ) n)
    have h0 := Chebyshev.psi_nonneg n
    have : Chebyshev.psi n = ∑ k ∈ Icc 1 n, Λ k := by
      unfold Chebyshev.psi; rw [Nat.floor_natCast]; rfl
    rw [← this, Real.norm_of_nonneg h0, rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact h
  have hL := LSeries_eq_mul_integral_of_nonneg (fun n => Λ n) zero_le_one hs hO
    (fun n => ArithmeticFunction.vonMangoldt_nonneg)
  have hA := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux
    (a := (1 : ZMod 1)) isUnit_one hs
  simp only [residue_one] at hA
  -- substitution
  have hsub : ∫ t in Set.Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, (Λ k : ℂ)) * (t:ℂ) ^ (-((1 + z) + 1)) =
      ∫ t in Set.Ioi (0:ℝ), ((E t : ℂ) + 1) * Complex.exp (-z * t) := by
    have himg : Set.Ioi (1:ℝ) = Real.exp '' Set.Ioi 0 := by
      ext x; constructor
      · intro hx
        have hx : 1 < x := hx
        exact ⟨log x, Real.log_pos hx, Real.exp_log (by linarith)⟩
      · rintro ⟨y, hy, rfl⟩
        exact Real.one_lt_exp_iff.2 hy
    rw [himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) Real.exp_injective.injOn]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    have h1 : (∑ k ∈ Icc 1 ⌊exp t⌋₊, (Λ k : ℂ)) = (Chebyshev.psi (exp t) : ℂ) := by
      unfold Chebyshev.psi; push_cast; rfl
    have h2 : ((exp t : ℝ) : ℂ) ^ (-((1 + z) + 1)) = Complex.exp (-(1 + z + 1) * t) := by
      rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (exp_pos t).ne'), ← Complex.ofReal_log
        (exp_pos t).le, Real.log_exp]
      ring_nf
    simp only [h1, h2, E, abs_of_pos (exp_pos t), Complex.real_smul]
    push_cast
    rw [sub_add_cancel, show -(1 + z + 1) * (t:ℂ) = -t + (-t + -z * t) by ring, Complex.exp_add,
      Complex.exp_add]
    have : Complex.exp t * Complex.exp (-t) = 1 := by rw [← Complex.exp_add]; simp
    linear_combination (Chebyshev.psi (exp t) : ℂ) * Complex.exp (-t) * Complex.exp (-z * t) * this
  have hsplit : ∫ t in Set.Ioi (0:ℝ), ((E t : ℂ) + 1) * Complex.exp (-z * t) =
      (∫ t in Set.Ioi (0:ℝ), (E t : ℂ) * Complex.exp (-z * t)) + 1 / z := by
    simp_rw [add_mul, one_mul]
    rw [integral_add (laplace_E_int hz) (laplace_int hz)]
    congr 1
    have := integral_exp_mul_complex_Ioi (a := -z) (by simpa using hz) 0
    rw [this]; simp
  unfold g
  rw [hA]
  simp only [Nat.totient_one, Nat.cast_one, inv_one, add_sub_cancel_left]
  rw [hL, hsub, hsplit]
  field_simp
  ring


noncomputable def kk (l t : ℝ) : ℝ := 2 * (1 - cos (l * t)) / t ^ 2

lemma kk_nonneg (l t : ℝ) : 0 ≤ kk l t := by
  unfold kk; have := Real.cos_le_one (l * t); positivity [sub_nonneg.2 this]

lemma kk_meas (l : ℝ) : Measurable (kk l) := by unfold kk; fun_prop

lemma kk_le (l t : ℝ) : kk l t ≤ (l ^ 2 + 4) * (1 + t ^ 2)⁻¹ := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [kk]; positivity
  have ht2 : 0 < t ^ 2 := by positivity
  have h1 := Real.one_sub_sq_div_two_le_cos (x := l * t)
  have h2 := Real.neg_one_le_cos (l * t)
  unfold kk
  rw [← div_eq_mul_inv, div_le_div_iff₀ ht2 (by positivity)]
  nlinarith

lemma kk_int (l u : ℝ) : Integrable (fun t => kk l (u - t)) := by
  have h : Integrable (kk l) := by
    refine Integrable.mono' (integrable_inv_one_add_sq.const_mul (l ^ 2 + 4))
      (kk_meas l).aestronglyMeasurable (ae_of_all _ fun t => ?_)
    rw [Real.norm_of_nonneg (kk_nonneg _ _)]; exact kk_le l t
  exact h.comp_sub_left u

lemma kk_fourier {l t : ℝ} (hl : 0 ≤ l) (ht : t ≠ 0) :
    ∫ y in Set.Icc (-l) l, ((l - |y| : ℝ) : ℂ) * Complex.exp (Complex.I * y * t) = kk l t := by
  have hT : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  have hI : Complex.I * (t:ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero hT
  have hcont : Continuous fun y : ℝ =>
      ((l - |y| : ℝ) : ℂ) * Complex.exp (Complex.I * y * t) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hexp : ∀ y : ℝ, HasDerivAt (fun y : ℝ => Complex.exp (Complex.I * y * t))
      (Complex.exp (Complex.I * y * t) * (Complex.I * t)) y := by
    intro y
    have := ((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I).mul_const (t:ℂ)
    simpa using this.cexp
  have hid : ∀ y : ℝ, HasDerivAt (fun y : ℝ => (y:ℂ)) 1 y := fun y => by
    simpa using (hasDerivAt_id y).ofReal_comp
  have h1 : ∫ y in (-l)..0, ((l - |y| : ℝ) : ℂ) * Complex.exp (Complex.I * y * t) =
      ((l + (0:ℝ)) * Complex.exp (Complex.I * (0:ℝ) * t) / (Complex.I * t) -
        Complex.exp (Complex.I * (0:ℝ) * t) / (Complex.I * t) ^ 2) -
      ((l + (-l:ℝ)) * Complex.exp (Complex.I * (-l:ℝ) * t) / (Complex.I * t) -
        Complex.exp (Complex.I * (-l:ℝ) * t) / (Complex.I * t) ^ 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => (l + y) * Complex.exp (Complex.I * y * t) / (Complex.I * t) -
        Complex.exp (Complex.I * y * t) / (Complex.I * t) ^ 2) ?_ (hcont.intervalIntegrable _ _)
    intro y hy
    rw [Set.uIcc_of_le (by linarith)] at hy
    rw [abs_of_nonpos hy.2]
    convert! ((((hid y).const_add (l:ℂ)).mul (hexp y)).div_const (Complex.I * t)).sub
      ((hexp y).div_const ((Complex.I * t) ^ 2)) using 1
    push_cast; field_simp; ring
  have h2 : ∫ y in (0:ℝ)..l, ((l - |y| : ℝ) : ℂ) * Complex.exp (Complex.I * y * t) =
      ((l - (l:ℝ)) * Complex.exp (Complex.I * (l:ℝ) * t) / (Complex.I * t) +
        Complex.exp (Complex.I * (l:ℝ) * t) / (Complex.I * t) ^ 2) -
      ((l - (0:ℝ)) * Complex.exp (Complex.I * (0:ℝ) * t) / (Complex.I * t) +
        Complex.exp (Complex.I * (0:ℝ) * t) / (Complex.I * t) ^ 2) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ => (l - y) * Complex.exp (Complex.I * y * t) / (Complex.I * t) +
        Complex.exp (Complex.I * y * t) / (Complex.I * t) ^ 2) ?_ (hcont.intervalIntegrable _ _)
    intro y hy
    rw [Set.uIcc_of_le hl] at hy
    rw [abs_of_nonneg hy.1]
    convert! ((((hid y).const_sub (l:ℂ)).mul (hexp y)).div_const (Complex.I * t)).add
      ((hexp y).div_const ((Complex.I * t) ^ 2)) using 1
    push_cast; field_simp; ring
  rw [h1, h2]
  have hc : (Complex.exp (Complex.I * l * t) + Complex.exp (Complex.I * (-l:ℝ) * t)) =
      2 * Complex.cos (l * t) := by
    rw [Complex.two_cos]; push_cast; ring_nf
  unfold kk
  push_cast at hc ⊢
  have hI2 : (Complex.I * (t:ℂ)) ^ 2 = - (t:ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
  rw [hI2]
  simp only [mul_zero, zero_mul, Complex.exp_zero, sub_self, add_neg_cancel, zero_div]
  have hI3 : Complex.I ≠ 0 := Complex.I_ne_zero
  generalize Complex.exp (Complex.I * l * t) = a at *
  generalize Complex.exp (Complex.I * -l * t) = b at *
  generalize Complex.cos (l * t) = c at *
  field_simp
  linear_combination (-Complex.I) * hc

lemma fubini {l : ℝ} (hl : 0 ≤ l) (u : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ t in Set.Ioi (0:ℝ), (E t : ℂ) * Complex.exp (-σ * t) * kk l (u - t) =
    ∫ y in Set.Icc (-l) l, ((l - |y| : ℝ) : ℂ) * Complex.exp (Complex.I * y * u) *
      g (σ + Complex.I * y) := by
  obtain ⟨B, -, hB⟩ := E_bound
  have hne : ∀ᵐ t : ℝ, t ≠ u := compl_mem_ae_iff.2 (measure_singleton u)
  have h1 : ∫ t in Set.Ioi (0:ℝ), (E t : ℂ) * Complex.exp (-σ * t) * kk l (u - t) =
      ∫ t in Set.Ioi (0:ℝ), ∫ y in Set.Icc (-l) l, (E t : ℂ) * Complex.exp (-σ * t) *
        (((l - |y| : ℝ) : ℂ) * Complex.exp (Complex.I * y * (u - t : ℝ))) := by
    refine integral_congr_ae ((ae_restrict_of_ae hne).mono fun t ht => ?_)
    simp only
    rw [integral_const_mul, kk_fourier hl (sub_ne_zero.2 (Ne.symm ht))]
  rw [h1, integral_integral_swap]
  · refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [← laplace_E (z := σ + Complex.I * y) (by simpa using hσ), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only
    have : Complex.exp (-σ * t) * Complex.exp (Complex.I * y * (u - t : ℝ)) =
        Complex.exp (Complex.I * y * u) * Complex.exp (-(σ + Complex.I * y) * t) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; push_cast; ring_nf
    linear_combination (E t : ℂ) * ((l - |y| : ℝ) : ℂ) * this
  · have hf : Integrable (fun t : ℝ => (E t : ℂ) * Complex.exp (-σ * t))
        (volume.restrict (Set.Ioi 0)) := laplace_E_int (z := σ) (by simpa using hσ)
    have hg : Integrable (fun y : ℝ => ((l - |y| : ℝ) : ℂ)) (volume.restrict (Set.Icc (-l) l)) :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc
    have hp := hf.mul_prod hg
    refine (hp.mul_bdd (c := 1) (g := fun p : ℝ × ℝ =>
      Complex.exp (Complex.I * p.2 * (u - p.1 : ℝ))) (Continuous.aestronglyMeasurable
        (by fun_prop)) (ae_of_all _ fun p => ?_)).congr (ae_of_all _ fun p => ?_)
    · rw [Complex.norm_exp]; simp
    · simp only [Function.uncurry]; ring

lemma limit_id {l : ℝ} (hl : 0 ≤ l) (u : ℝ) :
    ∫ t in Set.Ioi (0:ℝ), (E t : ℂ) * kk l (u - t) =
    ∫ y in Set.Icc (-l) l, ((l - |y| : ℝ) : ℂ) * Complex.exp (Complex.I * y * u) *
      g (Complex.I * y) := by
  obtain ⟨B, hB1, hB⟩ := E_bound
  have hL : Tendsto (fun σ : ℝ => ∫ t in Set.Ioi (0:ℝ), (E t : ℂ) * Complex.exp (-σ * t) *
      kk l (u - t)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ t in Set.Ioi (0:ℝ), (E t : ℂ) * kk l (u - t))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t => B * kk l (u - t))
      (Eventually.of_forall fun σ => ?_) ?_ ((kk_int l u).integrableOn.const_mul B)
      (ae_of_all _ fun t => ?_)
    · have h1 := Complex.measurable_ofReal.comp E_meas
      have h2 := Complex.measurable_ofReal.comp ((kk_meas l).comp (measurable_const.sub
        measurable_id : Measurable fun t : ℝ => u - t))
      have h3 : Measurable fun t : ℝ => Complex.exp (-σ * t) := by fun_prop
      exact ((h1.mul h3).mul h2).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      refine (ae_restrict_mem measurableSet_Ioi).mono fun t ht => ?_
      have hσ : 0 < σ := hσ
      have ht : 0 < t := ht
      have h1 : ‖Complex.exp (-σ * t)‖ ≤ 1 := by
        rw [Complex.norm_exp]; simp; positivity
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (kk_nonneg _ _)]
      refine mul_le_mul_of_nonneg_right ?_ (kk_nonneg _ _)
      calc _ ≤ B * 1 := mul_le_mul (hB t) h1 (norm_nonneg _) (by linarith)
        _ = B := mul_one _
    · have : Tendsto (fun σ : ℝ => (E t : ℂ) * Complex.exp (-σ * t) * kk l (u - t)) (nhds 0)
          (nhds ((E t : ℂ) * Complex.exp (-(0:ℝ) * t) * kk l (u - t))) :=
        (Continuous.tendsto (by fun_prop) 0)
      simpa using this.mono_left nhdsWithin_le_nhds
  have hK : IsCompact ((fun p : ℝ × ℝ => (p.1 : ℂ) + Complex.I * p.2) ''
      (Set.Icc 0 1 ×ˢ Set.Icc (-l) l)) :=
    (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (g_cont.mono (by
    rintro _ ⟨p, hp, rfl⟩
    simpa using hp.1.1))
  have hgy : ∀ σ : ℝ, 0 ≤ σ → Continuous (fun y : ℝ => g (σ + Complex.I * y)) := by
    intro σ hσ
    exact g_cont.comp_continuous (by fun_prop) (fun y => by simpa using hσ)
  have hR : Tendsto (fun σ : ℝ => ∫ y in Set.Icc (-l) l, ((l - |y| : ℝ) : ℂ) *
      Complex.exp (Complex.I * y * u) * g (σ + Complex.I * y)) (nhdsWithin 0 (Set.Ioi 0))
      (nhds (∫ y in Set.Icc (-l) l, ((l - |y| : ℝ) : ℂ) * Complex.exp (Complex.I * y * u) *
      g (Complex.I * y))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun y => l * M) ?_ ?_
      (integrable_const _) (ae_of_all _ fun y => ?_)
    · filter_upwards [self_mem_nhdsWithin] with σ hσ
      have := hgy σ (le_of_lt hσ)
      exact Continuous.aestronglyMeasurable (by fun_prop)
    · filter_upwards [Ioc_mem_nhdsGT (zero_lt_one' ℝ)] with σ hσ
      refine (ae_restrict_mem measurableSet_Icc).mono fun y hy => ?_
      have h1 : ‖Complex.exp (Complex.I * y * u)‖ = 1 := by rw [Complex.norm_exp]; simp
      rw [norm_mul, norm_mul, h1, mul_one, Complex.norm_real]
      have h2 := hM _ ⟨(σ, y), ⟨⟨hσ.1.le, hσ.2⟩, hy⟩, rfl⟩
      have h3 : |y| ≤ l := abs_le.2 hy
      have h4 : ‖l - |y|‖ ≤ l := by
        rw [Real.norm_of_nonneg (by linarith)]; linarith [abs_nonneg y]
      exact mul_le_mul h4 h2 (norm_nonneg _) hl
    · refine Tendsto.const_mul _ ?_
      have h1 := (g_cont (Complex.I * y) (by simp)).tendsto
      refine h1.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : Tendsto (fun σ : ℝ => (σ:ℂ) + Complex.I * y) (nhds 0)
            (nhds (((0:ℝ):ℂ) + Complex.I * y)) := Continuous.tendsto (by fun_prop) 0
        simpa using this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with σ hσ
        simpa using le_of_lt hσ
  refine tendsto_nhds_unique hL (hR.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (fubini hl u hσ).symm

lemma J_tendsto {l : ℝ} (hl : 0 ≤ l) :
    Tendsto (fun u => ∫ t in Set.Ioi (0:ℝ), E t * kk l (u - t)) atTop (nhds 0) := by
  have hRL := Real.tendsto_integral_exp_smul_cocompact (fun y : ℝ =>
    (Set.Icc (-l) l).indicator (fun y : ℝ => ((l - |y| : ℝ) : ℂ) * g (Complex.I * y)) y)
  have ht : Tendsto (fun u : ℝ => -(u / (2 * π))) atTop (cocompact ℝ) := by
    refine Tendsto.mono_right ?_ atBot_le_cocompact
    exact tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by positivity))
  have h := hRL.comp ht
  have key : ∀ u : ℝ, ((∫ t in Set.Ioi (0:ℝ), E t * kk l (u - t) : ℝ) : ℂ) =
      ∫ y : ℝ, Real.fourierChar (-(y * (-(u / (2 * π))))) •
        (Set.Icc (-l) l).indicator (fun y : ℝ => ((l - |y| : ℝ) : ℂ) * g (Complex.I * y)) y := by
    intro u
    rw [← integral_complex_ofReal]
    push_cast
    rw [limit_id hl u, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [Set.indicator_apply]
    split_ifs
    · rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
      have : (((2 * π * -(y * (-(u / (2 * π)))) : ℝ) : ℂ) * Complex.I) = Complex.I * y * u := by
        have : (2 * π * -(y * (-(u / (2 * π)))) : ℝ) = y * u := by field_simp
        rw [this]; push_cast; ring
      rw [this]; push_cast; ring
    · simp
  have h2 : Tendsto (fun u => ((∫ t in Set.Ioi (0:ℝ), E t * kk l (u - t) : ℝ) : ℂ)) atTop
      (nhds ((0:ℝ):ℂ)) := by
    refine (h.congr fun u => ?_).trans (by simp)
    rw [key u]; rfl
  exact (Complex.continuous_re.tendsto _).comp h2

/-- Tauberian step -/
lemma no_window (G : ℝ → ℝ) (hGm : Measurable G) (B : ℝ) (hB1 : 1 ≤ B) (hB : ∀ t, |G t| ≤ B)
    (hJ : ∀ l : ℝ, 0 ≤ l → Tendsto (fun u => ∫ t in Set.Ioi (0:ℝ), G t * kk l (u - t)) atTop
      (nhds 0)) (ε h : ℝ) (hε : 0 < ε) (hh : 0 < h) (hh1 : h ≤ 1) :
    ∀ᶠ v in atTop, ¬ ∀ t ∈ Set.Icc (v - h) (v + h), ε ≤ G t := by
  set D := 8 * B / h ^ 2 with hD
  have hD0 : 0 < D := by positivity
  set l := max (1 / h) ((D * π + 1) / ε) with hl
  have hl0 : 0 < l := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hlh : 1 / l ≤ h := by
    rw [div_le_iff₀ hl0]
    have : 1 / h ≤ l := le_max_left _ _
    rwa [div_le_iff₀ hh, mul_comm] at this
  have hle : D * π + 1 ≤ ε * l := by
    have : (D * π + 1) / ε ≤ l := le_max_right _ _
    rw [div_le_iff₀ hε] at this; linarith [mul_comm l ε]
  have hev := (hJ l hl0.le).eventually (gt_mem_nhds (zero_lt_one' ℝ))
  filter_upwards [hev, eventually_gt_atTop 1] with v hv hv1 hcon
  refine absurd hv (not_lt.2 ?_)
  -- pointwise lower bound
  have hpt : ∀ t, t ≠ v → (Set.Icc (v - 1 / l) (v + 1 / l)).indicator (fun _ => ε * l ^ 2 / 2) t -
      D * (1 + (v - t) ^ 2)⁻¹ ≤ G t * kk l (v - t) := by
    intro t htv
    have hD1 : 0 ≤ D * (1 + (v - t) ^ 2)⁻¹ := by positivity
    have hne : v - t ≠ 0 := sub_ne_zero.2 (Ne.symm htv)
    by_cases h1 : t ∈ Set.Icc (v - 1 / l) (v + 1 / l)
    · rw [Set.indicator_of_mem h1]
      have hG := hcon t ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hk : l ^ 2 / 2 ≤ kk l (v - t) := by
        have hx : |l * (v - t)| ≤ 1 := by
          rw [abs_mul, abs_of_pos hl0, mul_comm, ← le_div_iff₀ hl0, abs_le]
          constructor <;> linarith [h1.1, h1.2]
        have hcb := Real.cos_bound hx
        have hsq : (l * (v-t)) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx
        have h4 : |l * (v - t)| ^ 4 = ((l * (v-t)) ^ 2) ^ 2 := by
          rw [← sq_abs (l * (v-t))]; ring
        rw [h4] at hcb
        have := (abs_le.1 hcb).2
        unfold kk
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (l * (v - t))]
      nlinarith [kk_nonneg l (v - t), mul_le_mul hG hk (by positivity) (by linarith)]
    · rw [Set.indicator_of_notMem h1, zero_sub]
      by_cases h2 : t ∈ Set.Icc (v - h) (v + h)
      · have := mul_nonneg (hε.le.trans (hcon t h2)) (kk_nonneg l (v - t))
        linarith
      · have hsq : h ^ 2 ≤ (v - t) ^ 2 := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at h2
          rcases h2 with h2 | h2 <;> nlinarith
        have hkb : kk l (v - t) ≤ 8 / h ^ 2 * (1 + (v - t) ^ 2)⁻¹ := by
          unfold kk
          rw [← div_eq_mul_inv, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have h3 := Real.neg_one_le_cos (l * (v - t))
          have h4 : 2 * (1 - cos (l * (v - t))) ≤ 4 := by linarith
          have h5 : h ^ 2 ≤ 1 := pow_le_one₀ hh.le hh1
          calc _ ≤ 4 * (h ^ 2 * (1 + (v - t) ^ 2)) := by gcongr
            _ ≤ _ := by nlinarith [sq_nonneg (v - t)]
        have hGl := (abs_le.1 (hB t)).1
        calc -(D * (1 + (v - t) ^ 2)⁻¹) = -B * (8 / h ^ 2 * (1 + (v - t) ^ 2)⁻¹) := by
              rw [hD]; ring
          _ ≤ -B * kk l (v - t) := by nlinarith
          _ ≤ _ := mul_le_mul_of_nonneg_right hGl (kk_nonneg _ _)
  have hint1 : Integrable (fun t : ℝ => D * (1 + (v - t) ^ 2)⁻¹) :=
    (integrable_inv_one_add_sq.comp_sub_left v).const_mul D
  have hint2 : Integrable ((Set.Icc (v - 1 / l) (v + 1 / l)).indicator
      (fun _ : ℝ => ε * l ^ 2 / 2)) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (by simp))
  have hint3 : Integrable (fun t => G t * kk l (v - t)) :=
    (kk_int l v).bdd_mul (c := B) hGm.aestronglyMeasurable (ae_of_all _ hB)
  have hne : ∀ᵐ t : ℝ, t ≠ v := compl_mem_ae_iff.2 (measure_singleton v)
  have hmono := integral_mono_ae
    ((hint2.sub hint1).integrableOn (s := Set.Ioi (0:ℝ))) hint3.integrableOn
    ((ae_restrict_of_ae hne).mono fun t ht => hpt t ht)
  refine le_trans ?_ hmono
  simp only [Pi.sub_apply]
  rw [integral_sub hint2.integrableOn hint1.integrableOn]
  have ha : ∫ t in Set.Ioi (0:ℝ), D * (1 + (v - t) ^ 2)⁻¹ ≤ D * π := by
    calc _ ≤ ∫ t : ℝ, D * (1 + (v - t) ^ 2)⁻¹ :=
          setIntegral_le_integral hint1 (ae_of_all _ fun t => by positivity)
      _ = D * π := by
          rw [integral_const_mul, integral_sub_left_eq_self (fun s : ℝ => (1 + s ^ 2)⁻¹) volume v,
            integral_univ_inv_one_add_sq]
  have hsub : Set.Icc (v - 1 / l) (v + 1 / l) ⊆ Set.Ioi 0 := by
    intro t ht
    have : 0 < t := by linarith [ht.1]
    exact this
  have hb : ∫ t in Set.Ioi (0:ℝ), (Set.Icc (v - 1 / l) (v + 1 / l)).indicator
      (fun _ : ℝ => ε * l ^ 2 / 2) t = ε * l := by
    rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_self_of_subset_right hsub,
      setIntegral_const, Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by
        have : 0 < 1 / l := by positivity
        linarith)]
    simp only [smul_eq_mul]
    field_simp
    ring
  rw [hb]
  linarith

lemma E_tendsto : Tendsto E atTop (nhds 0) := by
  obtain ⟨B, hB1, hB⟩ := E_bound
  rw [Metric.tendsto_nhds]
  intro ε₀ hε₀
  set ε := min ε₀ 1 / 2 with hεd
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := by rw [hεd]; linarith [min_le_right ε₀ 1]
  have hεε : ε < ε₀ := by rw [hεd]; linarith [min_le_left ε₀ 1, (by positivity : 0 < min ε₀ 1)]
  have h1 := no_window E E_meas B hB1 hB (fun l hl => J_tendsto hl) (ε / 2) (ε / 8)
    (by positivity) (by positivity) (by linarith)
  have h2 := no_window (fun t => - E t) E_meas.neg B hB1 (fun t => by rw [abs_neg]; exact hB t)
    (fun l hl => by
      have := (J_tendsto hl).neg
      simpa [neg_mul, integral_neg] using this) (ε / 2) (ε / 8)
    (by positivity) (by positivity) (by linarith)
  have h1' := (tendsto_atTop_add_const_right atTop (ε / 8) tendsto_id).eventually h1
  have h2' := (tendsto_atTop_add_const_right atTop (-(ε / 8)) tendsto_id).eventually h2
  filter_upwards [h1', h2'] with u hu1 hu2
  simp only [id] at hu1 hu2
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt ?_ hεε
  rw [abs_le]
  constructor
  · by_contra hc
    push Not at hc
    refine hu2 fun t ht => ?_
    have hs := E_slow (s := t) (t := u) (by linarith [ht.2])
    have he := Real.add_one_le_exp (t - u)
    have : 1 - ε / 4 ≤ exp (t - u) := by linarith [ht.1]
    by_contra hc2
    push Not at hc2
    have h3 : 1 - ε / 2 ≤ E t + 1 := by linarith
    have := mul_le_mul this h3 (by linarith) (exp_pos _).le
    nlinarith
  · by_contra hc
    push Not at hc
    refine hu1 fun t ht => ?_
    have hs := E_slow (s := u) (t := t) (by linarith [ht.1])
    have he := Real.add_one_le_exp (u - t)
    have : 1 - ε / 4 ≤ exp (u - t) := by linarith [ht.2]
    have := mul_le_mul this (by linarith : 1 + ε ≤ E u + 1) (by linarith) (exp_pos _).le
    nlinarith

theorem psi_pnt : Tendsto (fun x : ℝ => Chebyshev.psi x / x) atTop (nhds 1) := by
  have h := (E_tendsto.comp Real.tendsto_log_atTop).add_const 1
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp, E]
  rw [Real.exp_neg, Real.exp_log hx]
  field_simp
  ring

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


lemma card_filter_pi (s : Finset ℕ) (t : ℕ → Finset ℕ) (R : ℕ → ℕ → Prop) :
    #((s.pi t).filter (fun u => ∀ a (h : a ∈ s), R a (u a h))) =
      ∏ a ∈ s, #((t a).filter (R a)) := by
  rw [← Finset.card_pi]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_pi]
  constructor
  · rintro ⟨h1, h2⟩ a ha
    exact ⟨h1 a ha, h2 a ha⟩
  · intro h
    exact ⟨fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩

lemma count_none (p : ℕ) {k : ℕ} (D : Fin k → ℕ) (h : ∀ i, ¬ p ∣ D i) :
    #((Icc 1 (p-1)).filter (fun v => ∀ i : Fin k, p ∣ D i → v = i.val + 1)) = p - 1 := by
  rw [Finset.filter_true_of_mem (fun v _ i hi => absurd hi (h i))]
  simp

lemma count_one (p : ℕ) {k : ℕ} (D : Fin k → ℕ) (i : Fin k) (hi : p ∣ D i) (hk : k < p)
    (huniq : ∀ j, p ∣ D j → j = i) :
    #((Icc 1 (p-1)).filter (fun v => ∀ j : Fin k, p ∣ D j → v = j.val + 1)) = 1 := by
  rw [Finset.card_eq_one]
  refine ⟨i.val + 1, ?_⟩
  ext v
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
  constructor
  · rintro ⟨_, h⟩
    exact h i hi
  · rintro rfl
    refine ⟨⟨by omega, by have := i.isLt; omega⟩, fun j hj => by rw [huniq j hj]⟩

lemma count_two (p : ℕ) {k : ℕ} (D : Fin k → ℕ) (i j : Fin k) (hij : i ≠ j)
    (hi : p ∣ D i) (hj : p ∣ D j) :
    #((Icc 1 (p-1)).filter (fun v => ∀ j : Fin k, p ∣ D j → v = j.val + 1)) = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v _ h
  have h1 := h i hi
  have h2 := h j hj
  exact hij (Fin.ext (by omega))

lemma squarefree_lcm' {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (a.lcm b) := by
  have ha0 := ha.ne_zero
  have hb0 := hb.ne_zero
  rw [Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero ha0 hb0)]
  rw [Nat.squarefree_iff_factorization_le_one ha0] at ha
  rw [Nat.squarefree_iff_factorization_le_one hb0] at hb
  intro p
  rw [Nat.factorization_lcm ha0 hb0]
  simp only [Finsupp.sup_apply]
  exact sup_le (ha p) (hb p)

lemma primeFactors_lcm' {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (a.lcm b).primeFactors = (a * b).primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hd, -⟩
    exact ⟨hp, hd.trans (Nat.lcm_dvd_mul a b), mul_ne_zero ha hb⟩
  · rintro ⟨hp, hd, -⟩
    refine ⟨hp, ?_, Nat.lcm_ne_zero ha hb⟩
    rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
    · exact h.trans (Nat.dvd_lcm_left a b)
    · exact h.trans (Nat.dvd_lcm_right a b)

lemma totient_lcm' {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    φ (a.lcm b) = ∏ p ∈ (a * b).primeFactors, (p - 1) := by
  have hs := squarefree_lcm' ha hb
  have hn : a.lcm b ≠ 0 := Nat.lcm_ne_zero ha.ne_zero hb.ne_zero
  have h1 := Nat.totient_mul_prod_primeFactors (a.lcm b)
  rw [Nat.prod_primeFactors_of_squarefree hs] at h1
  rw [← primeFactors_lcm' ha.ne_zero hb.ne_zero]
  rw [mul_comm] at h1
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hn) h1

lemma pair_cond {k : ℕ} (P0 : Finset ℕ) (hP0 : ∀ p ∈ P0, p.Prime) (d e : Fin k → ℕ)
    (hd : ∀ i, Squarefree (d i) ∧ ∀ p, p.Prime → p ∣ d i → k < p)
    (he : ∀ i, Squarefree (e i) ∧ ∀ p, p.Prime → p ∣ e i → k < p)
    (hsd : ∀ i p, p.Prime → p ∣ d i → p ∈ P0) (hse : ∀ i p, p.Prime → p ∣ e i → p ∈ P0)
    (hc : ∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) :
    (∏ p ∈ P0, #((Icc 1 (p-1)).filter (fun v => ∀ j : Fin k, p ∣ d j * e j → v = j.val + 1))) *
      ∏ i, φ ((d i).lcm (e i)) = ∏ p ∈ P0, (p - 1) := by
  have hne : ∀ i, d i * e i ≠ 0 := fun i => mul_ne_zero (hd i).1.ne_zero (he i).1.ne_zero
  have hQ' : P0.filter (fun p => ∃ i, p ∣ d i * e i) =
      univ.biUnion (fun i => (d i * e i).primeFactors) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, i, hi⟩
      exact ⟨i, hP0 p hp, hi, hne i⟩
    · rintro ⟨i, hp, hi, -⟩
      refine ⟨?_, i, hi⟩
      rcases (Nat.Prime.dvd_mul hp).1 hi with h | h
      · exact hsd i p hp h
      · exact hse i p hp h
  have hphi : ∏ i, φ ((d i).lcm (e i)) =
      ∏ p ∈ P0.filter (fun p => ∃ i, p ∣ d i * e i), (p - 1) := by
    rw [hQ', Finset.prod_biUnion]
    · exact Finset.prod_congr rfl (fun i _ => totient_lcm' (hd i).1 (he i).1)
    · intro i _ j _ hij
      exact Nat.Coprime.disjoint_primeFactors (hc i j hij)
  have hcnt : ∀ p ∈ P0,
      #((Icc 1 (p-1)).filter (fun v => ∀ j : Fin k, p ∣ d j * e j → v = j.val + 1))
      = if (∃ i, p ∣ d i * e i) then 1 else p - 1 := by
    intro p hp
    split_ifs with h
    · obtain ⟨i, hi⟩ := h
      apply count_one p _ i hi
      · rcases (Nat.Prime.dvd_mul (hP0 p hp)).1 hi with h | h
        · exact (hd i).2 p (hP0 p hp) h
        · exact (he i).2 p (hP0 p hp) h
      · intro j hj
        by_contra hji
        exact (Nat.Prime.not_coprime_iff_dvd.2 ⟨p, hP0 p hp, hj, hi⟩) (hc j i hji)
    · push Not at h
      exact count_none p _ h
  rw [Finset.prod_congr rfl hcnt, hphi, Finset.prod_ite, Finset.prod_const_one, one_mul,
    mul_comm]
  exact Finset.prod_filter_mul_prod_filter_not P0 _ _

lemma pair_not {k : ℕ} (P0 : Finset ℕ) (d e : Fin k → ℕ)
    (hsd : ∀ i p, p.Prime → p ∣ d i → p ∈ P0) (hse : ∀ i p, p.Prime → p ∣ e i → p ∈ P0)
    (hc : ¬ ∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) :
    ∏ p ∈ P0, #((Icc 1 (p-1)).filter (fun v => ∀ j : Fin k, p ∣ d j * e j → v = j.val + 1))
      = 0 := by
  push Not at hc
  obtain ⟨i, j, hij, hnc⟩ := hc
  obtain ⟨p, hp, hpi, hpj⟩ := Nat.Prime.not_coprime_iff_dvd.1 hnc
  apply Finset.prod_eq_zero (i := p)
  · rcases (Nat.Prime.dvd_mul hp).1 hpi with h | h
    · exact hsd i p hp h
    · exact hse i p hp h
  · exact count_two p _ i j hij hpi hpj

lemma sum_sq_expand {α β : Type*} (B : Finset α) (U : Finset β) (x : α → ℝ)
    (f : β → α → ℝ) :
    ∑ d ∈ B, ∑ e ∈ B, x d * x e * ∑ u ∈ U, f u d * f u e =
      ∑ u ∈ U, (∑ d ∈ B, x d * f u d)^2 := by
  rw [eq_comm]
  simp_rw [sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  ring

theorem S_nonneg {k : ℕ} (B : Finset (Fin k → ℕ)) (lam : (Fin k → ℕ) → ℝ)
    (hlam : ∀ d ∈ B, lam d ≠ 0 → ∀ i, Squarefree (d i) ∧ ∀ p, p.Prime → p ∣ d i → k < p) :
    0 ≤ ∑ d ∈ B, ∑ e ∈ B, if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) then
      lam d * lam e / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0 := by
  set P0 : Finset ℕ := B.biUnion (fun d => univ.biUnion (fun i => (d i).primeFactors))
    with hP0def
  have hP0 : ∀ p ∈ P0, p.Prime := by
    intro p hp
    simp only [hP0def, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Nat.mem_primeFactors] at hp
    obtain ⟨_, _, _, h, _⟩ := hp
    exact h
  have hsub : ∀ d ∈ B, (∀ i, d i ≠ 0) → ∀ i p, p.Prime → p ∣ d i → p ∈ P0 := by
    intro d hd hne i p hp hpd
    simp only [hP0def, Finset.mem_biUnion, Finset.mem_univ, true_and, Nat.mem_primeFactors]
    exact ⟨d, hd, i, hp, hpd, hne i⟩
  set U := P0.pi (fun p => Icc 1 (p - 1)) with hU
  let chi : (Fin k → ℕ) → ((a : ℕ) → a ∈ P0 → ℕ) → Prop :=
    fun d u => ∀ p (h : p ∈ P0), ∀ i : Fin k, p ∣ d i → u p h = i.val + 1
  have hUcard : #U = ∏ p ∈ P0, (p - 1) := by
    rw [hU, Finset.card_pi]
    refine Finset.prod_congr rfl (fun p _ => ?_)
    simp
  have hN : (0 : ℝ) < (#U : ℝ) := by
    rw [hUcard]
    exact_mod_cast Finset.prod_pos (fun p hp => by have := (hP0 p hp).two_le; omega)
  have key : ∀ d ∈ B, ∀ e ∈ B, (#U : ℝ) *
      (if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) then
        lam d * lam e / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) =
      lam d * lam e * ∑ u ∈ U,
        ((if chi d u then (1:ℝ) else 0) * (if chi e u then (1:ℝ) else 0)) := by
    intro d hd e he
    by_cases hl : lam d = 0 ∨ lam e = 0
    · rcases hl with h | h <;> rw [h] <;>
        simp only [zero_mul, mul_zero, zero_div, ite_self]
    push Not at hl
    obtain ⟨hld, hle⟩ := hl
    have hd' := hlam d hd hld
    have he' := hlam e he hle
    have hsd := hsub d hd (fun i => (hd' i).1.ne_zero)
    have hse := hsub e he (fun i => (he' i).1.ne_zero)
    have hiff : ∀ u, (chi d u ∧ chi e u) ↔ ∀ a (h : a ∈ P0),
        (fun a v => ∀ j : Fin k, a ∣ d j * e j → v = j.val + 1) a (u a h) := by
      intro u
      constructor
      · rintro ⟨h1, h2⟩ a ha j hj
        rcases (Nat.Prime.dvd_mul (hP0 a ha)).1 hj with h | h
        · exact h1 a ha j h
        · exact h2 a ha j h
      · intro h
        exact ⟨fun a ha j hj => h a ha j (dvd_mul_of_dvd_left hj _),
          fun a ha j hj => h a ha j (dvd_mul_of_dvd_right hj _)⟩
    have hcount : ∑ u ∈ U,
        ((if chi d u then (1:ℝ) else 0) * (if chi e u then (1:ℝ) else 0)) =
        ((∏ p ∈ P0, #((Icc 1 (p-1)).filter
          (fun v => ∀ j : Fin k, p ∣ d j * e j → v = j.val + 1)) : ℕ) : ℝ) := by
      have hcf := card_filter_pi P0 (fun p => Icc 1 (p-1))
        (fun a v => ∀ j : Fin k, a ∣ d j * e j → v = j.val + 1)
      have h2 : (∑ u ∈ U,
          ((if chi d u then (1:ℝ) else 0) * (if chi e u then (1:ℝ) else 0))) =
          ((#((P0.pi fun p => Icc 1 (p - 1)).filter (fun u => ∀ (a : ℕ) (h : a ∈ P0) (j : Fin k),
            a ∣ d j * e j → u a h = j.val + 1)) : ℕ) : ℝ) := by
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl (fun u _ => ?_)
        by_cases h : ∀ a (h : a ∈ P0), ∀ j : Fin k, a ∣ d j * e j → u a h = j.val + 1
        · have h' := (hiff u).2 h
          rw [if_pos h, if_pos h'.1, if_pos h'.2]
          norm_num
        · rw [if_neg h]
          by_cases h1 : chi d u
          · have h2 : ¬ chi e u := fun h2 => h ((hiff u).1 ⟨h1, h2⟩)
            rw [if_neg h2]
            norm_num
          · rw [if_neg h1]
            norm_num
      rw [h2]
      congr 1
      convert hcf using 4
    rw [hcount]
    split_ifs with hc
    · have hpc := pair_cond P0 hP0 d e hd' he' hsd hse hc
      have hpos : (∏ i, (φ ((d i).lcm (e i)) : ℝ)) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro i _
        exact_mod_cast (Nat.totient_pos.2 (Nat.pos_of_ne_zero
          (Nat.lcm_ne_zero (hd' i).1.ne_zero (he' i).1.ne_zero))).ne'
      have hY : ((∏ i, φ ((d i).lcm (e i)) : ℕ) : ℝ) = ∏ i, (φ ((d i).lcm (e i)) : ℝ) :=
        Nat.cast_prod _ _
      rw [hUcard, ← hpc, Nat.cast_mul, hY]
      generalize (∏ i, (φ ((d i).lcm (e i)) : ℝ)) = Y at hpos ⊢
      generalize ((∏ p ∈ P0, #((Icc 1 (p-1)).filter
          (fun v => ∀ j : Fin k, p ∣ d j * e j → v = j.val + 1)) : ℕ) : ℝ) = X
      rw [mul_div_assoc', div_eq_iff hpos]
      ring
    · rw [pair_not P0 d e hsd hse hc, Nat.cast_zero, mul_zero, mul_zero]
  have hS : (#U : ℝ) * (∑ d ∈ B, ∑ e ∈ B,
      if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) then
        lam d * lam e / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) =
      ∑ u ∈ U, (∑ d ∈ B, lam d * (if chi d u then (1:ℝ) else 0))^2 := by
    rw [← sum_sq_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun e he => key d hd e he)
  have h0 : 0 ≤ (#U : ℝ) * (∑ d ∈ B, ∑ e ∈ B,
      if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) then
        lam d * lam e / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) := by
    rw [hS]
    exact Finset.sum_nonneg (fun u _ => sq_nonneg _)
  exact (mul_nonneg_iff_of_pos_left hN).1 h0


theorem card_divisors_mul_le' (a b : ℕ) :
    (a * b).divisors.card ≤ a.divisors.card * b.divisors.card := by
  rw [Nat.divisors_mul]
  exact Finset.card_mul_le

lemma two_pow_card_primeFactors_le (r : ℕ) (hr : r ≠ 0) :
    2 ^ r.primeFactors.card ≤ r.divisors.card := by
  rw [Nat.card_divisors hr, ← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro p hp
  have : 1 ≤ r.factorization p := by
    have := Nat.support_factorization r ▸ hp
    exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp this)
  omega

theorem le_card_divisors_mul_totient (r : ℕ) : r ≤ r.divisors.card * φ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  have key := Nat.totient_mul_prod_primeFactors r
  set P := ∏ p ∈ r.primeFactors, (p - 1) with hP
  have hPpos : 0 < P := by
    apply Finset.prod_pos
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have h2 : ∏ p ∈ r.primeFactors, p ≤ 2 ^ r.primeFactors.card * P := by
    rw [hP, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod'
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).two_le
    omega
  have h3 : r * P ≤ (2 ^ r.primeFactors.card * φ r) * P := by
    rw [← key]
    calc φ r * ∏ p ∈ r.primeFactors, p ≤ φ r * (2 ^ r.primeFactors.card * P) :=
          Nat.mul_le_mul_left _ h2
      _ = (2 ^ r.primeFactors.card * φ r) * P := by ring
  have h4 : r ≤ 2 ^ r.primeFactors.card * φ r := Nat.le_of_mul_le_mul_right h3 hPpos
  calc r ≤ 2 ^ r.primeFactors.card * φ r := h4
    _ ≤ r.divisors.card * φ r :=
        Nat.mul_le_mul_right _ (two_pow_card_primeFactors_le r hr.ne')

/-- f b n = tau(n)^b / n -/
noncomputable def f (b n : ℕ) : ℝ := ((n.divisors.card : ℝ) ^ b) / n

lemma f_nonneg (b n : ℕ) : 0 ≤ f b n := by
  unfold f; positivity

lemma step (b N : ℕ) :
    ∑ r ∈ Icc 1 N, f (b + 1) r ≤ (∑ r ∈ Icc 1 N, f b r) ^ 2 := by
  -- pointwise bound
  have hpt : ∀ r ∈ Icc 1 N, f (b + 1) r ≤ ∑ d ∈ r.divisors, f b d * f b (r / d) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have e1 : f (b + 1) r = ∑ d ∈ r.divisors, ((r.divisors.card : ℝ) ^ b) / r := by
      rw [Finset.sum_const, nsmul_eq_mul, f, pow_succ]
      ring
    rw [e1]
    apply Finset.sum_le_sum
    intro d hd
    have hdr : d ∣ r := Nat.dvd_of_mem_divisors hd
    obtain ⟨e, rfl⟩ := hdr
    have hd0 : d ≠ 0 := by rintro rfl; simp at hr1
    have he0 : e ≠ 0 := by rintro rfl; simp at hr1
    rw [Nat.mul_div_cancel_left e (Nat.pos_of_ne_zero hd0), f, f, div_mul_div_comm,
      ← mul_pow]
    push_cast
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast card_divisors_mul_le' d e
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.sum_sigma (Icc 1 N) (fun r => r.divisors) (fun x => f b x.2 * f b (x.1 / x.2))]
  set g : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2) with hg
  have hinj : Set.InjOn g ((Icc 1 N).sigma fun r => r.divisors) := by
    rintro ⟨r1, d1⟩ h1 ⟨r2, d2⟩ h2 heq
    simp only [Finset.mem_coe, Finset.mem_sigma, Nat.mem_divisors] at h1 h2
    simp only [hg, Prod.mk.injEq] at heq
    obtain ⟨rfl, he⟩ := heq
    have : r1 = r2 := by
      rw [← Nat.div_mul_cancel h1.2.1, ← Nat.div_mul_cancel h2.2.1, he]
    subst this; rfl
  have himg := Finset.sum_image (f := fun y : ℕ × ℕ => f b y.1 * f b y.2) hinj
  simp only [hg] at himg
  rw [← himg]
  have hsub : ((Icc 1 N).sigma fun r => r.divisors).image g ⊆ Icc 1 N ×ˢ Icc 1 N := by
    intro y hy
    simp only [Finset.mem_image, Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hy
    obtain ⟨⟨r, d⟩, ⟨⟨hr1, hrN⟩, hdr, -⟩, rfl⟩ := hy
    simp only [hg, Finset.mem_product, Finset.mem_Icc]
    dsimp only at hr1 hrN hdr ⊢
    obtain ⟨e, rfl⟩ := hdr
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hr1)
    have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hr1)
    rw [Nat.mul_div_cancel_left e hd0]
    refine ⟨⟨hd0, ?_⟩, ⟨he0, ?_⟩⟩
    · exact le_trans (Nat.le_mul_of_pos_right d he0) hrN
    · exact le_trans (Nat.le_mul_of_pos_left e hd0) hrN
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun y _ _ => mul_nonneg (f_nonneg b y.1) (f_nonneg b y.2))).trans ?_
  rw [Finset.sum_product, sq, Finset.sum_mul_sum]

theorem sum_tau_pow_div_le (b N : ℕ) :
    ∑ r ∈ Icc 1 N, ((r.divisors.card : ℝ) ^ b) / r ≤ (1 + Real.log N) ^ (2 ^ b) := by
  change ∑ r ∈ Icc 1 N, f b r ≤ _
  induction b with
  | zero =>
    have h := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa [f] using h
  | succ b ih =>
    have h0 : 0 ≤ ∑ r ∈ Icc 1 N, f b r := Finset.sum_nonneg (fun r _ => f_nonneg b r)
    calc ∑ r ∈ Icc 1 N, f (b + 1) r ≤ (∑ r ∈ Icc 1 N, f b r) ^ 2 := step b N
      _ ≤ ((1 + Real.log N) ^ (2 ^ b)) ^ 2 := pow_le_pow_left₀ h0 ih 2
      _ = (1 + Real.log N) ^ (2 ^ (b + 1)) := by rw [← pow_mul, pow_succ]

theorem sum_tau_pow_div_totient_le (b N : ℕ) :
    ∑ r ∈ Icc 1 N, ((r.divisors.card : ℝ) ^ b) / (φ r : ℝ) ≤ (1 + Real.log N) ^ (2 ^ (b + 1)) := by
  refine le_trans ?_ (sum_tau_pow_div_le (b + 1) N)
  apply Finset.sum_le_sum
  intro r hr
  have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
  have hphi : (0 : ℝ) < φ r := by exact_mod_cast Nat.totient_pos.mpr hr1
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  rw [div_le_div_iff₀ hphi hrpos, pow_succ, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast le_card_divisors_mul_totient r


theorem psi_interval (η : ℝ) (hη : 0 < η) : ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N → ∀ h : ℕ, h ≤ N →
    (1 - η) * N ≤ Chebyshev.psi ((2*N+h : ℕ) : ℝ) - Chebyshev.psi ((N+h : ℕ):ℝ) := by
  obtain ⟨x0, hx0⟩ := (Metric.tendsto_atTop.1 psi_pnt) (η/6) (by positivity)
  refine ⟨⌈x0⌉₊ + 1, fun N hN h hh => ?_⟩
  have hc := Nat.le_ceil x0
  have hNr : ((⌈x0⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
  push_cast at hNr
  have key : ∀ x : ℕ, N ≤ x → |Chebyshev.psi x - x| ≤ η/6 * x := by
    intro x hx
    have hxr : (N:ℝ) ≤ x := by exact_mod_cast hx
    have hxpos : (0:ℝ) < x := by linarith [(Nat.cast_nonneg ⌈x0⌉₊ : (0:ℝ) ≤ _)]
    have := hx0 x (by linarith)
    rw [Real.dist_eq] at this
    have e : Chebyshev.psi x - x = x * (Chebyshev.psi x / x - 1) := by field_simp
    rw [e, abs_mul, abs_of_pos hxpos]
    nlinarith [abs_nonneg (Chebyshev.psi x / x - 1)]
  have k1 := key (N+h) (by omega)
  have k2 := key (2*N+h) (by omega)
  have hhr : (h:ℝ) ≤ N := by exact_mod_cast hh
  push_cast at k1 k2 ⊢
  rw [abs_le] at k1 k2
  have := mul_le_mul_of_nonneg_left hhr hη.le
  nlinarith

theorem pp_sum_le (X : ℕ) (hX : 1 ≤ X) :
    ∑ m ∈ Ioc 0 X, (if ¬ m.Prime then Λ m else 0) ≤ 2 * √(X:ℝ) * log X := by
  have := Chebyshev.psi_sub_theta_le (x := X) (by exact_mod_cast hX)
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_filter] at this
  exact this

lemma min_le_split {D M T s m : ℝ} (hs : 0 < s) (hm : 0 < m) (hM : D ≤ M) (hT : D ≤ T)
    (hM0 : 0 ≤ M) (hT0 : 0 ≤ T) : D ≤ s * (M / m) + (1 / s) * (m * T) := by
  rcases le_or_gt s m with h | h
  · have h1 : T ≤ (1 / s) * (m * T) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hs]; nlinarith
    have h2 : 0 ≤ s * (M / m) := by positivity
    linarith
  · have h1 : M ≤ s * (M / m) := by
      rw [mul_div_assoc', le_div_iff₀ hm]; nlinarith
    have h2 : 0 ≤ (1 / s) * (m * T) := by positivity
    linarith

theorem agg {α : Type*} (G : Finset α) (r : α → ℕ) (D : α → ℝ) (M T : ℕ → ℝ) (s : ℝ) (hs : 0 < s)
    (hD : ∀ P ∈ G, D P ≤ M (r P)) (hDT : ∀ P ∈ G, D P ≤ T (r P))
    (hM0 : ∀ P ∈ G, 0 ≤ M (r P)) (hT0 : ∀ P ∈ G, 0 ≤ T (r P)) :
    ∑ P ∈ G, D P ≤ s * ∑ x ∈ G.image r, M x +
      (1 / s) * ∑ P ∈ G, (#{P' ∈ G | r P' = r P} : ℝ) * T (r P) := by
  have hm : ∀ P ∈ G, (0:ℝ) < #{P' ∈ G | r P' = r P} := fun P hP => by
    have : 0 < #{P' ∈ G | r P' = r P} := Finset.card_pos.2 ⟨P, Finset.mem_filter.2 ⟨hP, rfl⟩⟩
    exact_mod_cast this
  have h1 : ∑ P ∈ G, D P ≤ ∑ P ∈ G, (s * (M (r P) / #{P' ∈ G | r P' = r P}) +
      (1 / s) * (#{P' ∈ G | r P' = r P} * T (r P))) :=
    Finset.sum_le_sum fun P hP => min_le_split hs (hm P hP) (hD P hP) (hDT P hP) (hM0 P hP) (hT0 P hP)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  have h2 : ∑ P ∈ G, M (r P) / (#{P' ∈ G | r P' = r P} : ℝ) = ∑ x ∈ G.image r, M x := by
    rw [Finset.sum_comp (fun x => M x / (#{P' ∈ G | r P' = x} : ℝ)) r]
    refine Finset.sum_congr rfl fun x hx => ?_
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hx
    rw [nsmul_eq_mul, mul_div_cancel₀]
    exact (hm P hP).ne'
  rw [h2] at h1
  exact h1

theorem fiber_card_le {k : ℕ} (G : Finset ((Fin k → ℕ) × (Fin k → ℕ))) (R : ℕ) (hR : R ≠ 0) :
    #{P' ∈ G | ∏ i, (P'.1 i).lcm (P'.2 i) = R} ≤ R.divisors.card ^ (2 * k) := by
  have hsub : G.filter (fun P' => ∏ i, (P'.1 i).lcm (P'.2 i) = R) ⊆
      Fintype.piFinset (fun _ : Fin k => R.divisors) ×ˢ Fintype.piFinset (fun _ : Fin k => R.divisors) := by
    intro P' hP'
    rw [Finset.mem_filter] at hP'
    have hdv : ∀ i, (P'.1 i).lcm (P'.2 i) ∣ R := fun i => hP'.2 ▸
      Finset.dvd_prod_of_mem (fun i => (P'.1 i).lcm (P'.2 i)) (mem_univ i)
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset]
    exact ⟨fun i => Nat.mem_divisors.2 ⟨(Nat.dvd_lcm_left _ _).trans (hdv i), hR⟩,
      fun i => Nat.mem_divisors.2 ⟨(Nat.dvd_lcm_right _ _).trans (hdv i), hR⟩⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, Fintype.card_piFinset]
  simp [two_mul, pow_add]

theorem class_exists {k : ℕ} {L : ℝ} (Z b W : ℕ) (P : Finset ℕ) (h d e : Fin k → ℕ) (i0 : Fin k)
    (hh : ∀ i j, i < j → ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p:ℝ) ≤ L)
    (hb : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ L → p ≠ Z → ∀ i, ¬ p ∣ b + h i)
    (hP : ∀ p, p ∈ P ↔ p.Prime ∧ (p:ℝ) ≤ L ∧ p ≠ Z) (hW : W = ∏ p ∈ P, p)
    (hd : ∀ i, 1 ≤ d i) (he : ∀ i, 1 ≤ e i) (hd0 : d i0 = 1) (he0 : e i0 = 1)
    (hdZ : (∏ i, d i).Coprime Z) (heZ : (∏ i, e i).Coprime Z)
    (c1 : ∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) (c2 : (∏ i, d i * e i).Coprime W) :
    ∃ n0 : ℕ, (∀ n : ℕ, ((∀ p : ℕ, p.Prime → (p:ℝ) ≤ L → p ≠ Z → n ≡ b [MOD p]) ∧
        (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i)) ↔ n ≡ n0 [MOD W * ∏ i, (d i).lcm (e i)]) ∧
      (n0 + h i0).Coprime (W * ∏ i, (d i).lcm (e i)) := by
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
  refine ⟨_, hiff, ?_⟩
  obtain ⟨hn1, hn2, hn3⟩ := (hiff _).2 (Nat.ModEq.refl _)
  apply Nat.coprime_of_dvd
  intro p hp hpm hpq
  rcases (Nat.Prime.dvd_mul hp).1 hpq with hW' | hl
  · rw [hW] at hW'
    obtain ⟨q', hq', hpq'⟩ := (Nat.Prime.prime hp).dvd_finsetProd_iff _ |>.1 hW'
    have hqP := (hP q').1 hq'
    rw [← (Nat.prime_dvd_prime_iff_eq hp hqP.1).1 hpq'] at hqP
    exact star hb hn1 hp hqP.2.1 hqP.2.2 i0 hpm
  · obtain ⟨i, -, hpi⟩ := (Nat.Prime.prime hp).dvd_finsetProd_iff _ |>.1 hl
    have hpi' : p ∣ d i * e i := hpi.trans (lcm_dvd_de _ _)
    have hpn := dvd_of_dvd_de hp hpi' (hn2 i) (hn3 i)
    by_cases hii : i = i0
    · subst hii
      rw [hd0, he0, Nat.lcm_one_left] at hpi
      exact hp.one_lt.ne' (Nat.dvd_one.1 hpi)
    · exact star hb hn1 hp (small_of_two hh hp hii hpn hpm) (ne_Z hdZ heZ hp i hpi') i0 hpm

theorem Icc_one_eq (x : ℕ) : Icc 1 x = Ioc 0 x := by ext n; simp; omega

theorem psi_nat (x : ℕ) : Chebyshev.psi (x:ℝ) = ∑ n ∈ Icc 1 x, Λ n := by
  rw [Chebyshev.psi, Nat.floor_natCast, Icc_one_eq]

theorem shift_sum (N q n0 h0 : ℕ) :
    ∑ n ∈ Ioc N (2 * N), (if n ≡ n0 [MOD q] then Λ (n + h0) else 0) =
      (∑ n ∈ (Icc 1 (2*N + h0)).filter (fun n => n % q = (n0 + h0) % q), Λ n) -
      ∑ n ∈ (Icc 1 (N + h0)).filter (fun n => n % q = (n0 + h0) % q), Λ n := by
  rw [Finset.sum_filter, Finset.sum_filter, Icc_one_eq, Icc_one_eq,
    ← Finset.sum_Ioc_consecutive _ (Nat.zero_le (N + h0)) (by omega : N + h0 ≤ 2 * N + h0),
    add_sub_cancel_left]
  have hmap : Ioc (N + h0) (2 * N + h0) = (Ioc N (2 * N)).map (addRightEmbedding h0) := by
    rw [Finset.map_add_right_Ioc]
  rw [hmap, Finset.sum_map]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [addRightEmbedding_apply]
  have : n ≡ n0 [MOD q] ↔ (n + h0) % q = (n0 + h0) % q :=
    ⟨fun H => H.add_right h0, fun H => Nat.ModEq.add_right_cancel' h0 H⟩
  exact if_congr this rfl rfl

theorem inner_le (N q n0 h0 : ℕ) (hq : 0 < q) (hh : h0 ≤ N) :
    ∑ n ∈ Ioc N (2 * N), (if n ≡ n0 [MOD q] then Λ (n + h0) else 0) ≤
      log (3 * N) * (N / q + 1) := by
  have h1 : ∀ n ∈ Ioc N (2 * N), (if n ≡ n0 [MOD q] then Λ (n + h0) else 0) ≤
      (if n ≡ n0 [MOD q] then log (3 * N) else 0) := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    split_ifs
    · refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
      apply Real.log_le_log (by exact_mod_cast (by omega : 0 < n + h0))
      exact_mod_cast (by omega : n + h0 ≤ 3 * N)
    · rfl
  refine (Finset.sum_le_sum h1).trans ?_
  rw [sum_ite_card]
  have hc := count_bound N q n0 hq
  rw [abs_le] at hc
  have hl : 0 ≤ log (3 * (N:ℝ)) := by
    rcases Nat.eq_zero_or_pos N with h0' | h0'
    · simp [h0']
    · have : (1:ℝ) ≤ N := by exact_mod_cast h0'
      exact Real.log_nonneg (by linarith)
  exact mul_le_mul_of_nonneg_left (by linarith [hc.2]) hl

theorem inner_nonneg (N q n0 h0 : ℕ) :
    0 ≤ ∑ n ∈ Ioc N (2 * N), (if n ≡ n0 [MOD q] then Λ (n + h0) else 0) :=
  Finset.sum_nonneg fun n _ => by split_ifs; exact ArithmeticFunction.vonMangoldt_nonneg; rfl

theorem lower_Y {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (δ : ℝ) (hδ1 : δ ≤ 1)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (ε : ℝ) (N : ℕ) (hN : 2 ≤ N) (Z : ℕ) (h : Fin k → ℕ) (b : ℕ) (i0 : Fin k) (hh0 : h i0 ≤ N)
    (w : ℕ → ℝ) (hw : ∀ n, w n = if ∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p] then
      (∑ d ∈ Fintype.piFinset fun i => (n + h i).divisors, if (∏ i, d i).Coprime Z then
      (∏ i, (μ (d i) : ℝ)) * ∑ j, ∏ l, F j l (log (d l) / log N) else 0) ^ 2 else 0) :
    (∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), ∑ e ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N),
      (if d i0 = 1 ∧ e i0 = 1 then lam F N Z d * lam F N Z e *
        ∑ n ∈ Ioc N (2 * N), (if (∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p]) ∧
          (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i) then Λ (n + h i0) else 0) else 0)) -
      (∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), |lam F N Z d|) ^ 2 *
        ∑ m ∈ Ioc 0 (3 * N), (if ¬ m.Prime then Λ m else 0) ≤
      log (3 * N) * ∑ n ∈ Ioc N (2 * N), (if (n + h i0).Prime then w n else 0) := by
  set K := Fintype.piFinset (fun _ : Fin k => Icc 1 N) with hK
  set L := lam F N Z with hL
  set S := ∑ d ∈ K, |L d| with hS
  set V : ℕ → ℝ := fun n => ∑ d ∈ K, if d i0 = 1 ∧ (∀ i, d i ∣ n + h i) then L d else 0 with hV
  set w' : ℕ → ℝ := fun n => if (∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p]) then
    V n ^ 2 else 0 with hw'
  have hVS : ∀ n, |V n| ≤ S := by
    intro n
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
    split_ifs <;> simp
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hw'0 : ∀ n, 0 ≤ w' n := fun n => by simp only [hw']; split_ifs <;> positivity
  have hw'S : ∀ n, w' n ≤ S ^ 2 := by
    intro n; simp only [hw']
    split_ifs
    · exact sq_le_sq' (abs_le.1 (hVS n)).1 (abs_le.1 (hVS n)).2
    · positivity
  -- step i
  have hstep1 : ∀ n ∈ Ioc N (2 * N), (n + h i0).Prime → w n = w' n := by
    intro n hn hp
    have hn0 : 0 < n := by rw [Finset.mem_Ioc] at hn; omega
    rw [hw n]
    have hinner := inner_eq F δ hδ1 hsupp N Z hN h n hn0
    simp only [lam] at hinner
    rw [hinner]
    simp only [hw']
    congr 2
    refine Finset.sum_congr rfl fun d _ => ?_
    have e1 : (if (∏ i, d i).Coprime Z then
        (∏ i, (μ (d i) : ℝ)) * ∑ j, ∏ l, F j l (log (d l) / log N) else 0) = L d := by
      simp only [hL, lam]
    rw [e1]
    by_cases hLd : L d = 0
    · simp [hLd]
    by_cases hdv : ∀ i, d i ∣ n + h i
    · have hd1 : d i0 = 1 := by
        rcases (Nat.dvd_prime hp).1 (hdv i0) with h1 | h1
        · exact h1
        · exfalso
          obtain ⟨hpos, hprod⟩ := lam_support F δ hsupp N Z hN d hLd
          have hi0 : d i0 ≤ ∏ j, d j := Finset.single_le_prod' (f := d) (fun j _ => hpos j) (mem_univ i0)
          have hi0r : (d i0 : ℝ) ≤ ∏ j, (d j : ℝ) := by exact_mod_cast hi0
          have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
          have : (N : ℝ) ^ δ ≤ N := by
            calc (N : ℝ) ^ δ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hδ1
              _ = N := Real.rpow_one _
          have h2 : (d i0 : ℝ) ≤ N := hi0r.trans (hprod.trans this)
          rw [h1] at h2
          have h3 : N < n + h i0 := by rw [Finset.mem_Ioc] at hn; omega
          have : ((n + h i0 : ℕ) : ℝ) > N := by exact_mod_cast h3
          linarith
      simp [hdv, hd1]
    · simp [hdv]
  -- step ii
  have hstep2 : ∀ n, Λ (n + h i0) * w' n = ∑ d ∈ K, ∑ e ∈ K,
      (if d i0 = 1 ∧ e i0 = 1 then L d * L e *
        (if (∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p]) ∧
          (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i) then Λ (n + h i0) else 0) else 0) := by
    intro n
    simp only [hw']
    split_ifs with hc
    · have hcT : (∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p]) ↔ True :=
        iff_true_intro hc
      simp only [hcT, true_and]
      simp only [hV]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases h1 : d i0 = 1 <;> by_cases h2 : e i0 = 1 <;>
        by_cases h3 : (∀ i, d i ∣ n + h i) <;> by_cases h4 : (∀ i, e i ∣ n + h i) <;>
        simp [h1, h2, h3, h4] <;> ring
    · simp only [mul_zero]
      symm
      refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun e _ => ?_
      simp [hc]
  have hsum2 : ∑ n ∈ Ioc N (2 * N), Λ (n + h i0) * w' n = ∑ d ∈ K, ∑ e ∈ K,
      (if d i0 = 1 ∧ e i0 = 1 then L d * L e *
        ∑ n ∈ Ioc N (2 * N), (if (∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p]) ∧
          (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i) then Λ (n + h i0) else 0) else 0) := by
    rw [Finset.sum_congr rfl fun n _ => hstep2 n, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs
    · rw [Finset.mul_sum]
    · simp
  -- step iii
  have hstep3 : ∀ n ∈ Ioc N (2 * N), Λ (n + h i0) * w' n -
      S ^ 2 * (if ¬ (n + h i0).Prime then Λ (n + h i0) else 0) ≤
      log (3 * N) * (if (n + h i0).Prime then w n else 0) := by
    intro n hn
    by_cases hp : (n + h i0).Prime
    · rw [if_pos hp, if_neg (not_not.2 hp), hstep1 n hn hp, mul_zero, sub_zero]
      refine mul_le_mul_of_nonneg_right ?_ (hw'0 n)
      refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
      rw [Finset.mem_Ioc] at hn
      apply Real.log_le_log (by exact_mod_cast (by omega : 0 < n + h i0))
      exact_mod_cast (by omega : n + h i0 ≤ 3 * N)
    · rw [if_neg hp, if_pos hp, mul_zero, sub_nonpos, mul_comm]
      exact mul_le_mul_of_nonneg_right (hw'S n) ArithmeticFunction.vonMangoldt_nonneg
  -- step iv
  have hstep4 : ∑ n ∈ Ioc N (2 * N), (if ¬ (n + h i0).Prime then Λ (n + h i0) else 0) ≤
      ∑ m ∈ Ioc 0 (3 * N), (if ¬ m.Prime then Λ m else 0) := by
    have : ∑ n ∈ Ioc N (2 * N), (if ¬ (n + h i0).Prime then Λ (n + h i0) else 0) =
        ∑ m ∈ (Ioc N (2 * N)).map (addRightEmbedding (h i0)), (if ¬ m.Prime then Λ m else 0) := by
      rw [Finset.sum_map]; rfl
    rw [this]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨n, hn, rfl⟩ := hx
      rw [Finset.mem_Ioc] at hn ⊢
      simp only [addRightEmbedding_apply]
      omega
    · intro x _ _
      split_ifs <;> first | exact le_refl _ | exact ArithmeticFunction.vonMangoldt_nonneg
  have hfin := Finset.sum_le_sum hstep3
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsum2] at hfin
  have := mul_le_mul_of_nonneg_left hstep4 (sq_nonneg S)
  linarith

noncomputable def Inn (ε : ℝ) (N Z b : ℕ) {k : ℕ} (h : Fin k → ℕ) (i0 : Fin k) (d e : Fin k → ℕ) : ℝ :=
  ∑ n ∈ Ioc N (2 * N), (if (∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p]) ∧
    (∀ i, d i ∣ n + h i) ∧ (∀ i, e i ∣ n + h i) then Λ (n + h i0) else 0)

noncomputable def psiN (x : ℕ) : ℝ := ∑ n ∈ Icc 1 x, Λ n

noncomputable def Err (ε : ℝ) (N Z b : ℕ) {k : ℕ} (h : Fin k → ℕ) (i0 : Fin k) (W : ℕ)
    (d e : Fin k → ℕ) : ℝ :=
  Inn ε N Z b h i0 d e - (psiN (2 * N + h i0) - psiN (N + h i0)) / (φ (W * ∏ i, (d i).lcm (e i)) : ℝ)

theorem psiN_mono {x y : ℕ} (hxy : x ≤ y) : psiN x ≤ psiN y :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hxy)
    fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg

theorem psiN_le (x : ℕ) : psiN x ≤ 6 * x := by
  have h1 := Chebyshev.psi_le_const_mul_self (x := (x:ℝ)) (Nat.cast_nonneg _)
  rw [psi_nat] at h1
  have h4 : log 4 < 2 := by
    have := Real.log_two_lt_d9
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have : (0:ℝ) ≤ x := Nat.cast_nonneg _
  unfold psiN; nlinarith

theorem pair_err {k : ℕ} {L : ℝ} (N Z b W : ℕ) (ε : ℝ) (hL : L = ε * log N) (P : Finset ℕ)
    (h d e : Fin k → ℕ) (i0 : Fin k) (hN : 1 ≤ N) (hh0 : h i0 ≤ N)
    (hh : ∀ i j, i < j → ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p:ℝ) ≤ L)
    (hb : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ L → p ≠ Z → ∀ i, ¬ p ∣ b + h i)
    (hP : ∀ p, p ∈ P ↔ p.Prime ∧ (p:ℝ) ≤ L ∧ p ≠ Z) (hW : W = ∏ p ∈ P, p)
    (hd : ∀ i, 1 ≤ d i) (he : ∀ i, 1 ≤ e i) (hd0 : d i0 = 1) (he0 : e i0 = 1)
    (hdZ : (∏ i, d i).Coprime Z) (heZ : (∏ i, e i).Coprime Z)
    (c1 : ∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) (c2 : (∏ i, d i * e i).Coprime W)
    (q : ℕ) (hq : q = W * ∏ i, (d i).lcm (e i)) (hqN : q ≤ N) (M1 M2 : ℝ)
    (hM1 : ∀ a : ℕ, a.Coprime q → |(∑ n ∈ (Icc 1 (N + h i0)).filter (fun n => n % q = a % q), Λ n) -
      (∑ n ∈ Icc 1 (N + h i0), Λ n) / (φ q : ℝ)| ≤ M1)
    (hM2 : ∀ a : ℕ, a.Coprime q → |(∑ n ∈ (Icc 1 (2 * N + h i0)).filter (fun n => n % q = a % q), Λ n) -
      (∑ n ∈ Icc 1 (2 * N + h i0), Λ n) / (φ q : ℝ)| ≤ M2) :
    |Err ε N Z b h i0 W d e| ≤ M1 + M2 ∧
      |Err ε N Z b h i0 W d e| ≤ (2 * log (3 * N) + 18) * N / (φ q : ℝ) := by
  subst hL
  obtain ⟨n0, hiff, hcop⟩ := class_exists Z b W P h d e i0 hh hb hP hW hd he hd0 he0 hdZ heZ c1 c2
  rw [← hq] at hiff hcop
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => ((hP p).1 hp).1
  have hqpos : 0 < q := hq ▸ Nat.mul_pos (hW ▸ Finset.prod_pos fun p hp => (hPp p hp).pos)
    (Finset.prod_pos fun i _ => Nat.lcm_pos (hd i) (he i))
  have hI : Inn ε N Z b h i0 d e =
      ∑ n ∈ Ioc N (2 * N), (if n ≡ n0 [MOD q] then Λ (n + h i0) else 0) :=
    Finset.sum_congr rfl fun n _ => if_congr (hiff n) rfl rfl
  have hE : Err ε N Z b h i0 W d e = Inn ε N Z b h i0 d e -
      (psiN (2 * N + h i0) - psiN (N + h i0)) / (φ q : ℝ) := by
    rw [Err, ← hq]
  have hφ : (0:ℝ) < φ q := by exact_mod_cast Nat.totient_pos.2 hqpos
  constructor
  · rw [hE, hI, shift_sum]
    have a1 := hM1 (n0 + h i0) hcop
    have a2 := hM2 (n0 + h i0) hcop
    unfold psiN
    rw [abs_le] at a1 a2 ⊢
    constructor
    · have : ((∑ n ∈ Icc 1 (2 * N + h i0), Λ n) - ∑ n ∈ Icc 1 (N + h i0), Λ n) / (φ q : ℝ) =
          (∑ n ∈ Icc 1 (2 * N + h i0), Λ n) / (φ q : ℝ) - (∑ n ∈ Icc 1 (N + h i0), Λ n) / (φ q : ℝ) :=
        sub_div _ _ _
      rw [this]; linarith [a1.1, a1.2, a2.1, a2.2]
    · have : ((∑ n ∈ Icc 1 (2 * N + h i0), Λ n) - ∑ n ∈ Icc 1 (N + h i0), Λ n) / (φ q : ℝ) =
          (∑ n ∈ Icc 1 (2 * N + h i0), Λ n) / (φ q : ℝ) - (∑ n ∈ Icc 1 (N + h i0), Λ n) / (φ q : ℝ) :=
        sub_div _ _ _
      rw [this]; linarith [a1.1, a1.2, a2.1, a2.2]
  · rw [hE]
    have i1 := inner_le N q n0 (h i0) hqpos hh0
    have i0' := inner_nonneg N q n0 (h i0)
    rw [← hI] at i1 i0'
    have p1 : 0 ≤ psiN (2 * N + h i0) - psiN (N + h i0) := sub_nonneg.2 (psiN_mono (by omega))
    have p2 : psiN (2 * N + h i0) - psiN (N + h i0) ≤ 18 * N := by
      have := psiN_le (2 * N + h i0)
      have h0 : 0 ≤ psiN (N + h i0) := Finset.sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg
      have : ((2 * N + h i0 : ℕ) : ℝ) ≤ 3 * N := by exact_mod_cast (by omega : 2 * N + h i0 ≤ 3 * N)
      linarith
    have hqr : (q:ℝ) ≤ N := by exact_mod_cast hqN
    have hφq : (φ q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
    have hlog : 0 ≤ log (3 * (N:ℝ)) := Real.log_nonneg (by linarith)
    have t1 : (N:ℝ) / q + 1 ≤ 2 * N / φ q := by
      rw [div_add_one (by linarith), div_le_div_iff₀ (by linarith) hφ]
      nlinarith
    have t2 : (psiN (2 * N + h i0) - psiN (N + h i0)) / (φ q : ℝ) ≤ 18 * N / φ q :=
      div_le_div_of_nonneg_right p2 hφ.le
    have t3 : 0 ≤ (psiN (2 * N + h i0) - psiN (N + h i0)) / (φ q : ℝ) := div_nonneg p1 hφ.le
    have t4 : Inn ε N Z b h i0 d e ≤ log (3 * N) * (2 * N / φ q) :=
      i1.trans (mul_le_mul_of_nonneg_left t1 hlog)
    have e1 : (2 * log (3 * N) + 18) * N / (φ q : ℝ) = log (3 * N) * (2 * N / φ q) + 18 * N / φ q := by
      ring
    rw [e1, abs_le]
    have : 0 ≤ log (3 * N) * (2 * N / φ q) := by positivity
    constructor <;> linarith

theorem totient_fin_prod {k : ℕ} (f : Fin k → ℕ) (hf : ∀ i j, i ≠ j → (f i).Coprime (f j)) :
    φ (∏ i, f i) = ∏ i, φ (f i) := by
  have key : ∀ s : Finset (Fin k), φ (∏ i ∈ s, f i) = ∏ i ∈ s, φ (f i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [prod_insert ha, prod_insert ha,
        Nat.totient_mul (Nat.Coprime.prod_right fun i hi => hf a i (fun h => ha (h ▸ hi))), ih]
  exact key univ

theorem totient_q {k : ℕ} (W : ℕ) (d e : Fin k → ℕ)
    (c1 : ∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) (c2 : (∏ i, d i * e i).Coprime W) :
    (φ (W * ∏ i, (d i).lcm (e i)) : ℝ) = φ W * ∏ i, (φ ((d i).lcm (e i)) : ℝ) := by
  have hc : (∏ i, (d i).lcm (e i)).Coprime W :=
    Nat.Coprime.coprime_dvd_left (Finset.prod_dvd_prod_of_dvd _ _ fun i _ => lcm_dvd_de _ _) c2
  rw [Nat.totient_mul hc.symm, totient_fin_prod]
  · push_cast; rfl
  · intro i j hij
    exact Nat.Coprime.coprime_dvd_right (lcm_dvd_de _ _)
      (Nat.Coprime.coprime_dvd_left (lcm_dvd_de _ _) (c1 i j hij))

noncomputable def Gset {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (N Z W : ℕ) (i0 : Fin k) :
    Finset ((Fin k → ℕ) × (Fin k → ℕ)) :=
  (Fintype.piFinset (fun _ : Fin k => Icc 1 N) ×ˢ Fintype.piFinset (fun _ : Fin k => Icc 1 N)).filter
    (fun P => (P.1 i0 = 1 ∧ P.2 i0 = 1 ∧ (∀ i j, i ≠ j → (P.1 i * P.2 i).Coprime (P.1 j * P.2 j)) ∧
      (∏ i, P.1 i * P.2 i).Coprime (W * Z)) ∧ lam F N Z P.1 ≠ 0 ∧ lam F N Z P.2 ≠ 0)

theorem coprime_Z_of {k : ℕ} {W Z : ℕ} (x y : Fin k → ℕ) (hxy : (∏ i, x i * y i).Coprime (W * Z)) :
    (∏ i, x i).Coprime Z := by
  have h1 : (∏ i, x i) ∣ ∏ i, x i * y i := by
    rw [Finset.prod_mul_distrib]; exact dvd_mul_right _ _
  exact Nat.Coprime.coprime_dvd_right (dvd_mul_left Z W) (Nat.Coprime.coprime_dvd_left h1 hxy)

theorem expansion {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (δ : ℝ)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (ε : ℝ) (hε : 0 < ε) (N : ℕ) (hN : 2 ≤ N) (Z : ℕ) (hZ : Z = 1 ∨ Z.Prime)
    (h : Fin k → ℕ) (b : ℕ)
    (hh : ∀ i j, i < j → ∀ p : ℕ, p.Prime → (p:ℤ) ∣ (h j : ℤ) - (h i : ℤ) → (p:ℝ) ≤ ε * log (N:ℝ))
    (hb : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ ε * log (N:ℝ) → p ≠ Z → ∀ i, ¬ p ∣ b + h i)
    (W : ℕ) (hW : W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p)
    (i0 : Fin k) (C0 : ℝ) (hC0 : ∀ d, |lam F N Z d| ≤ C0) :
    (psiN (2 * N + h i0) - psiN (N + h i0)) / φ W *
      (∑ d ∈ Fintype.piFinset fun _ => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ => Icc 1 N,
      if d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) -
      C0 ^ 2 * ∑ P ∈ Gset F N Z W i0, |Err ε N Z b h i0 W P.1 P.2| ≤
    ∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), ∑ e ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N),
      (if d i0 = 1 ∧ e i0 = 1 then lam F N Z d * lam F N Z e * Inn ε N Z b h i0 d e else 0) := by
  set K := Fintype.piFinset (fun _ : Fin k => Icc 1 N) with hK
  set L := lam F N Z with hLdef
  set ψd := psiN (2 * N + h i0) - psiN (N + h i0) with hψd
  have hLge : 0 ≤ ε * log (N:ℝ) :=
    mul_nonneg hε.le (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N)))
  have hP := fun p => mem_P_iff hLge Z p
  have hPp : ∀ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p.Prime :=
    fun p hp => ((hP p).1 hp).1
  have hWpos : 0 < W := hW ▸ Finset.prod_pos fun p hp => (hPp p hp).pos
  have hφW : (0:ℝ) < φ W := by exact_mod_cast Nat.totient_pos.2 hWpos
  -- termwise identity
  have hterm : ∀ d ∈ K, ∀ e ∈ K,
      (if d i0 = 1 ∧ e i0 = 1 then L d * L e * Inn ε N Z b h i0 d e else 0) =
      ψd / φ W * (if d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z) then
        (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
        ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) +
      (if (d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z)) ∧ L d ≠ 0 ∧ L e ≠ 0 then
        L d * L e * Err ε N Z b h i0 W d e else 0) := by
    intro d _ e _
    by_cases hG : d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z)
    · have hdZ := coprime_Z_of d e hG.2.2.2
      have heZ : (∏ i, e i).Coprime Z := coprime_Z_of e d (by
        have : (∏ i, e i * d i) = ∏ i, d i * e i := Finset.prod_congr rfl fun i _ => mul_comm _ _
        rw [this]; exact hG.2.2.2)
      have hS : (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
          ∑ j, ∏ l, F j l (log (e l) / log N)) = L d * L e := by
        simp only [hLdef, lam, if_pos hdZ, if_pos heZ]
      rw [if_pos ⟨hG.1, hG.2.1⟩, if_pos hG, hS]
      have hq := totient_q W d e hG.2.2.1 (Nat.Coprime.coprime_dvd_right (dvd_mul_right W Z) hG.2.2.2)
      by_cases hl : L d ≠ 0 ∧ L e ≠ 0
      · rw [if_pos ⟨hG, hl⟩]
        have hE : Inn ε N Z b h i0 d e = ψd / (φ (W * ∏ i, (d i).lcm (e i)) : ℝ) +
            Err ε N Z b h i0 W d e := by rw [Err]; ring
        rw [hE, hq]
        have hpos : (0:ℝ) < ∏ i, (φ ((d i).lcm (e i)) : ℝ) := by
          refine Finset.prod_pos fun i _ => ?_
          have h1 := (lam_support F δ hsupp N Z hN d hl.1).1 i
          have h2 := (lam_support F δ hsupp N Z hN e hl.2).1 i
          exact_mod_cast Nat.totient_pos.2 (Nat.lcm_pos h1 h2)
        field_simp
      · rw [if_neg (fun H => hl H.2)]
        rcases not_and_or.1 hl with h1 | h1 <;> (push Not at h1; simp [h1])
    · have hn2 : ¬ ((d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
          (∏ i, d i * e i).Coprime (W * Z)) ∧ L d ≠ 0 ∧ L e ≠ 0) := fun H => hG H.1
      rw [if_neg hG, if_neg hn2, mul_zero, zero_add]
      by_cases hi : d i0 = 1 ∧ e i0 = 1
      · rw [if_pos hi]
        by_cases hl : L d ≠ 0 ∧ L e ≠ 0
        · have hdZ := lam_coprime F N Z d hl.1
          have heZ := lam_coprime F N Z e hl.2
          have hc : ¬ ((∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
              (∏ i, d i * e i).Coprime (W * Z)) := fun H => hG ⟨hi.1, hi.2, H⟩
          have h0 : Inn ε N Z b h i0 d e = 0 := Finset.sum_eq_zero fun n _ =>
            if_neg (fun hn => bad_case hZ hh hb hP hW hdZ heZ hc hn.1 hn.2.1 hn.2.2)
          rw [h0, mul_zero]
        · rcases not_and_or.1 hl with h1 | h1 <;> (push Not at h1; simp [h1])
      · rw [if_neg hi]
  rw [Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => hterm d hd e he]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  -- error part
  have herr : -(C0 ^ 2 * ∑ P ∈ Gset F N Z W i0, |Err ε N Z b h i0 W P.1 P.2|) ≤
      ∑ d ∈ K, ∑ e ∈ K, (if (d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z)) ∧ L d ≠ 0 ∧ L e ≠ 0 then
        L d * L e * Err ε N Z b h i0 W d e else 0) := by
    rw [← Finset.sum_product' (f := fun d e => (if (d i0 = 1 ∧ e i0 = 1 ∧
        (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z)) ∧ L d ≠ 0 ∧ L e ≠ 0 then
        L d * L e * Err ε N Z b h i0 W d e else 0)), ← Finset.sum_filter, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun P _ => ?_
    have h1 : |L P.1 * L P.2 * Err ε N Z b h i0 W P.1 P.2| ≤ C0 ^ 2 * |Err ε N Z b h i0 W P.1 P.2| := by
      rw [abs_mul, abs_mul, sq]
      have := hC0 P.1; have := hC0 P.2
      have : 0 ≤ C0 := (abs_nonneg _).trans (hC0 P.1)
      gcongr
    exact (neg_le_neg h1).trans (neg_abs_le _)
  linarith

theorem fib_sum_le {k : ℕ} (G : Finset ((Fin k → ℕ) × (Fin k → ℕ))) (N : ℕ)
    (hG : ∀ P ∈ G, 1 ≤ ∏ i, (P.1 i).lcm (P.2 i) ∧ ∏ i, (P.1 i).lcm (P.2 i) ≤ N) :
    ∑ P ∈ G, (#{P' ∈ G | ∏ i, (P'.1 i).lcm (P'.2 i) = ∏ i, (P.1 i).lcm (P.2 i)} : ℝ) /
      (φ (∏ i, (P.1 i).lcm (P.2 i)) : ℝ) ≤ (1 + log N) ^ (2 ^ (4 * k + 1)) := by
  set r : (Fin k → ℕ) × (Fin k → ℕ) → ℕ := fun P => ∏ i, (P.1 i).lcm (P.2 i) with hr
  have hfib : ∀ x, x ≠ 0 → (#{P' ∈ G | r P' = x} : ℝ) ≤ ((x.divisors.card : ℝ)) ^ (2 * k) := by
    intro x hx
    exact_mod_cast fiber_card_le G x hx
  have h1 : ∑ P ∈ G, (#{P' ∈ G | r P' = r P} : ℝ) / (φ (r P) : ℝ) ≤
      ∑ P ∈ G, ((r P).divisors.card : ℝ) ^ (2 * k) / (φ (r P) : ℝ) := by
    refine Finset.sum_le_sum fun P hP => ?_
    exact div_le_div_of_nonneg_right (hfib (r P) (by have := (hG P hP).1; simp only [hr]; omega))
      (Nat.cast_nonneg _)
  refine h1.trans ?_
  rw [Finset.sum_comp (fun x => ((x.divisors.card : ℝ)) ^ (2 * k) / (φ x : ℝ)) r]
  have h2 : ∑ x ∈ G.image r, #{P ∈ G | r P = x} • (((x.divisors.card : ℝ)) ^ (2 * k) / (φ x : ℝ)) ≤
      ∑ x ∈ G.image r, ((x.divisors.card : ℝ)) ^ (4 * k) / (φ x : ℝ) := by
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hx
    rw [nsmul_eq_mul, show 4 * k = 2 * k + 2 * k by ring, pow_add, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (hfib (r P) (by have := (hG P hP).1; simp only [hr]; omega))
      (by positivity)
  refine h2.trans ?_
  have h3 : ∑ x ∈ G.image r, ((x.divisors.card : ℝ)) ^ (4 * k) / (φ x : ℝ) ≤
      ∑ x ∈ Icc 1 N, ((x.divisors.card : ℝ)) ^ (4 * k) / (φ x : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro x hx
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_Icc.2 (hG P hP)
    · intro x _ _; positivity
  exact h3.trans (sum_tau_pow_div_totient_le (4 * k) N)

theorem err_sum_bound {k : ℕ} (G : Finset ((Fin k → ℕ) × (Fin k → ℕ)))
    (D : (Fin k → ℕ) × (Fin k → ℕ) → ℝ) (W N : ℕ) (hW : 0 < W) (Qset : Finset ℕ)
    (M1 M2 : ℕ → ℝ) (c B s : ℝ) (hs : 0 < s) (hc : 0 ≤ c)
    (hG : ∀ P ∈ G, 1 ≤ ∏ i, (P.1 i).lcm (P.2 i) ∧ ∏ i, (P.1 i).lcm (P.2 i) ≤ N ∧
      W * ∏ i, (P.1 i).lcm (P.2 i) ∈ Qset ∧ (∏ i, (P.1 i).lcm (P.2 i)).Coprime W)
    (hD1 : ∀ P ∈ G, D P ≤ M1 (W * ∏ i, (P.1 i).lcm (P.2 i)) + M2 (W * ∏ i, (P.1 i).lcm (P.2 i)))
    (hD2 : ∀ P ∈ G, D P ≤ c * N / (φ (W * ∏ i, (P.1 i).lcm (P.2 i)) : ℝ))
    (hM0 : ∀ q ∈ Qset, 0 ≤ M1 q ∧ 0 ≤ M2 q)
    (hB1 : ∑ q ∈ Qset, M1 q ≤ B) (hB2 : ∑ q ∈ Qset, M2 q ≤ B) :
    ∑ P ∈ G, D P ≤ s * (2 * B) + (1 / s) * (c * N / φ W * (1 + log N) ^ (2 ^ (4 * k + 1))) := by
  set r : (Fin k → ℕ) × (Fin k → ℕ) → ℕ := fun P => ∏ i, (P.1 i).lcm (P.2 i) with hr
  have hφW : (0:ℝ) < φ W := by exact_mod_cast Nat.totient_pos.2 hW
  have hag := agg G r D (fun x => M1 (W * x) + M2 (W * x)) (fun x => c * N / (φ (W * x) : ℝ)) s hs
    hD1 hD2 (fun P hP => add_nonneg (hM0 _ (hG P hP).2.2.1).1 (hM0 _ (hG P hP).2.2.1).2)
    (fun P _ => by positivity)
  refine hag.trans ?_
  have hi : ∑ x ∈ G.image r, (M1 (W * x) + M2 (W * x)) ≤ 2 * B := by
    have hinj : Set.InjOn (fun x => W * x) (G.image r : Set ℕ) :=
      fun x _ y _ hxy => Nat.eq_of_mul_eq_mul_left hW hxy
    rw [← Finset.sum_image (f := fun q => M1 q + M2 q) hinj]
    have hsub : (G.image r).image (fun x => W * x) ⊆ Qset := by
      intro q hq
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hx
      exact (hG P hP).2.2.1
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun q hq _ => add_nonneg (hM0 q hq).1 (hM0 q hq).2).trans ?_
    rw [Finset.sum_add_distrib]; linarith
  have hii : ∑ P ∈ G, (#{P' ∈ G | r P' = r P} : ℝ) * (c * N / (φ (W * r P) : ℝ)) ≤
      c * N / φ W * (1 + log N) ^ (2 ^ (4 * k + 1)) := by
    have he : ∀ P ∈ G, (#{P' ∈ G | r P' = r P} : ℝ) * (c * N / (φ (W * r P) : ℝ)) =
        c * N / φ W * ((#{P' ∈ G | r P' = r P} : ℝ) / (φ (r P) : ℝ)) := by
      intro P hP
      rw [Nat.totient_mul (hG P hP).2.2.2.symm]
      push_cast
      have : (0:ℝ) < φ (r P) := by exact_mod_cast Nat.totient_pos.2 (hG P hP).1
      simp only [hr] at this ⊢
      field_simp
    rw [Finset.sum_congr rfl he, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (fib_sum_le G N fun P hP => ⟨(hG P hP).1, (hG P hP).2.1⟩)
      (by positivity)
  have : 0 ≤ 1 / s := by positivity
  nlinarith


theorem wf_W_pos_le (ε : ℝ) (N Z W : ℕ)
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

/-- eventually (log x)^2 <= eps * x -/
theorem wf_ev (ε : ℝ) (hε0 : 0 < ε) : ∀ᶠ x : ℝ in atTop, log x ^ 2 ≤ ε * x := by
  have := (Real.isLittleO_pow_log_id_atTop (n := 2)).bound hε0
  filter_upwards [this, eventually_ge_atTop 0] with x hx hx0
  simp only [id, Real.norm_eq_abs, abs_of_nonneg hx0] at hx
  calc log x ^ 2 ≤ |log x ^ 2| := le_abs_self _
    _ ≤ ε * x := hx

theorem wf_log4 : log (4:ℝ) < 1.39 := by
  have h : log (4:ℝ) = 2 * log 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h]
  have := Real.log_two_lt_d9
  linarith

theorem W_facts (ε : ℝ) (hε0 : 0 < ε) (hε : ε < 1 / 5) : ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N → ∀ Z W : ℕ,
    W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
    Squarefree W ∧ (W:ℝ) < (N:ℝ) ^ (2 * ε) ∧
    (∀ p ∈ W.primeFactors, (p:ℝ) < (N:ℝ) ^ ((2 * ε) / log (log N))) ∧
    (W:ℝ) ≤ (N:ℝ) ^ ((7:ℝ) / 25) := by
  have hT : Tendsto (fun N : ℕ => log (N:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev := (hT.eventually ((wf_ev ε hε0).and (eventually_gt_atTop 1))).and
    (eventually_ge_atTop 2)
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hev
  refine ⟨N1, fun N hN Z W hW => ?_⟩
  obtain ⟨⟨hsq, hL1⟩, hN2⟩ := hN1 N hN
  set L := log (N:ℝ) with hLdef
  have hNr : (1:ℝ) < N := by exact_mod_cast hN2
  have hNpos : (0:ℝ) < N := by linarith
  have hLpos : 0 < L := by linarith
  have hlogL : 0 < log L := Real.log_pos hL1
  obtain ⟨hWpos, hWle⟩ := wf_W_pos_le ε N Z W hW
  set M := ⌊ε * L⌋₊ with hM
  have hεL : 0 ≤ ε * L := by positivity
  have hMle : (M:ℝ) ≤ ε * L := Nat.floor_le hεL
  -- W <= N^(eps * log 4)
  have hW4 : (W:ℝ) ≤ (N:ℝ) ^ (ε * log 4) := by
    have h1 : (W:ℝ) ≤ (4:ℝ) ^ (M:ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hWle.trans (primorial_le_four_pow M)
    have h2 : (4:ℝ) ^ (M:ℝ) ≤ (4:ℝ) ^ (ε * L) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hMle
    have h3 : (4:ℝ) ^ (ε * L) = (N:ℝ) ^ (ε * log 4) := by
      rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hNpos]
      congr 1
      ring
    linarith
  have hl4 := wf_log4
  have hl4pos : 0 < log (4:ℝ) := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hW]
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro a ha b hb hab
      exact Nat.coprime_iff_isRelPrime.mp <| (Nat.coprime_primes (Finset.mem_filter.1 ha).2.1
        (Finset.mem_filter.1 hb).2.1).2 hab
    · intro p hp
      exact (Finset.mem_filter.1 hp).2.1.squarefree
  · refine lt_of_le_of_lt hW4 ?_
    apply Real.rpow_lt_rpow_of_exponent_lt hNr
    nlinarith
  · intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hpd : p ∣ W := Nat.dvd_of_mem_primeFactors hp
    have hpM : p ≤ M := by
      rw [hW] at hpd
      obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hpp.prime _).1 hpd
      have hqm := Finset.mem_filter.1 hq
      have : p = q := (Nat.prime_dvd_prime_iff_eq hpp hqm.2.1).1 hpq
      subst this
      exact Nat.lt_succ_iff.1 (Finset.mem_range.1 hqm.1)
    have hpr : (p:ℝ) ≤ ε * L := le_trans (by exact_mod_cast hpM) hMle
    have hp2 : (2:ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hppos : (0:ℝ) < p := by linarith
    -- log p < log L
    have hlp : log (p:ℝ) < log L := by
      apply Real.log_lt_log hppos
      nlinarith
    -- log L <= 2 eps L / log L
    have hkey : log L ≤ L * (2 * ε / log L) := by
      rw [mul_div_assoc', le_div_iff₀ hlogL]
      nlinarith
    rw [Real.rpow_def_of_pos hNpos, ← hLdef]
    rw [← Real.log_lt_iff_lt_exp hppos]
    linarith
  · refine hW4.trans ?_
    apply Real.rpow_le_rpow_of_exponent_le hNr.le
    nlinarith


lemma as_log_pow (k : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (log N) ^ k ≤ c * (N : ℝ) ^ (1 / 50 : ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1 / 50)).bound hc
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 1))
  refine ⟨⌈x0⌉₊, fun N hN => ?_⟩
  have hx : x0 ≤ N := (Nat.le_ceil x0).trans (by exact_mod_cast hN)
  obtain ⟨h1, h2⟩ := hx0 N hx
  rw [Real.rpow_natCast, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h1
  exact (le_abs_self _).trans h1

lemma as_log_ge (L : ℝ) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → L ≤ log N ∧ (3:ℝ) ≤ N := by
  refine ⟨max 3 ⌈exp L⌉₊, fun N hN => ?_⟩
  have h3 : (3:ℝ) ≤ N := by exact_mod_cast (le_max_left _ _).trans hN
  have he : exp L ≤ N := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hN)
  refine ⟨?_, h3⟩
  calc L = log (exp L) := (log_exp L).symm
    _ ≤ log N := log_le_log (exp_pos L) he

lemma as_rhs (N W P l : ℝ) (k : ℕ) (hk : 1 ≤ k) (hN : 0 ≤ N) (hW : 0 < W) (hP : 0 < P)
    (hPW : P ≤ W) (hl : 0 < l) : N / P / l ^ k ≤ N / W * (W / (P * l)) ^ k := by
  have h1 : 1 ≤ W / P := (one_le_div hP).mpr hPW
  have h2 : W / P ≤ (W / P) ^ k := le_self_pow₀ h1 (by omega)
  have e : N / W * (W / (P * l)) ^ k = N / W * (W / P) ^ k / l ^ k := by
    rw [← div_div, div_pow]; ring
  rw [e]
  apply div_le_div_of_nonneg_right _ (pow_nonneg hl.le k)
  calc N / P = N / W * (W / P) := by field_simp
    _ ≤ N / W * (W / P) ^ k := mul_le_mul_of_nonneg_left h2 (div_nonneg hN hW.le)

lemma as_T2 (N P l L3 C K' Cl : ℝ) (c k : ℕ) (hN : 0 ≤ N) (hP : 0 < P) (hl : 18 ≤ l)
    (hL3 : L3 ≤ 2 * l) (hC : (c:ℝ) + 2 * k + 3 ≤ C) (hK' : 0 ≤ K') :
    Cl ^ 2 * (l ^ (c + k + 2) * (2 * (K' * N / (P * l ^ C))) +
        (1 / l ^ (c + k + 2)) * ((2 * L3 + 18) * N / P * (1 + l) ^ c)) ≤
      Cl ^ 2 * (2 * K' + 5 * 2 ^ c) * (N / P) / l ^ (k + 1) := by
  have hl0 : 0 < l := by linarith
  have hl1 : 1 ≤ l := by linarith
  have hX : 0 ≤ N / P := div_nonneg hN hP.le
  have hlC0 : 0 < l ^ C := Real.rpow_pos_of_pos hl0 C
  have hs0 : 0 < l ^ (c + k + 2) := pow_pos hl0 _
  have hk0 : 0 < l ^ (k + 1) := pow_pos hl0 _
  have hlC : l ^ (c + k + 2) * l ^ (k + 1) ≤ l ^ C := by
    rw [← pow_add, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hl1
    push_cast; linarith
  have hA : l ^ (c + k + 2) * (2 * (K' * N / (P * l ^ C))) ≤
      2 * K' * (N / P) / l ^ (k + 1) := by
    have e : l ^ (c + k + 2) * (2 * (K' * N / (P * l ^ C))) =
        (2 * K' * (N / P)) * (l ^ (c + k + 2) / l ^ C) := by
      field_simp
    rw [e, div_eq_mul_one_div (2 * K' * (N / P))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ hlC0 hk0]; linarith
  have hB : (1 / l ^ (c + k + 2)) * ((2 * L3 + 18) * N / P * (1 + l) ^ c) ≤
      5 * 2 ^ c * (N / P) / l ^ (k + 1) := by
    have h1 : 2 * L3 + 18 ≤ 5 * l := by linarith
    have h2 : (1 + l) ^ c ≤ (2 * l) ^ c := pow_le_pow_left₀ (by linarith) (by linarith) c
    have hnum : (2 * L3 + 18) * N / P * (1 + l) ^ c ≤ 5 * 2 ^ c * (N / P) * l ^ (c + 1) := by
      calc (2 * L3 + 18) * N / P * (1 + l) ^ c = (2 * L3 + 18) * (N / P) * (1 + l) ^ c := by
            ring
        _ ≤ (5 * l) * (N / P) * (2 * l) ^ c := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right h1 hX) h2 (by positivity) (by positivity)
        _ = 5 * 2 ^ c * (N / P) * l ^ (c + 1) := by rw [mul_pow, pow_succ]; ring
    have es : l ^ (c + k + 2) = l ^ (c + 1) * l ^ (k + 1) := by
      rw [← pow_add]; congr 1; ring
    calc (1 / l ^ (c + k + 2)) * ((2 * L3 + 18) * N / P * (1 + l) ^ c)
        ≤ (1 / l ^ (c + k + 2)) * (5 * 2 ^ c * (N / P) * l ^ (c + 1)) :=
          mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = 5 * 2 ^ c * (N / P) / l ^ (k + 1) := by
          rw [es]; field_simp
  calc _ ≤ Cl ^ 2 * (2 * K' * (N / P) / l ^ (k + 1) + 5 * 2 ^ c * (N / P) / l ^ (k + 1)) :=
        mul_le_mul_of_nonneg_left (add_le_add hA hB) (sq_nonneg _)
    _ = _ := by ring

lemma as_T1 (N Cl δ η : ℝ) (k : ℕ) (hN : 3 ≤ N) (hδ0 : 0 < δ) (hδ : δ < 1 / 20)
    (hcond : 8 * Cl ^ 2 * (2 ^ k) ^ 2 * log N ^ (k + 1) ≤ η / 2 * N ^ (1 / 50 : ℝ)) :
    (Cl * (N ^ δ) ^ 2 * 2 ^ k) ^ 2 * (2 * √(3 * N) * log (3 * N)) ≤
      η / 2 * (N ^ (18 / 25 : ℝ) / log N ^ k) := by
  have hN0 : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hl0 : 0 < log N := Real.log_pos (by linarith)
  have hl3 : log 3 ≤ log N := log_le_log (by norm_num) hN
  have hs3 : √3 ≤ 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have hpow : ((N ^ δ) ^ 2) ^ 2 = N ^ (4 * δ) := by
    rw [← pow_mul, ← Real.rpow_natCast (N ^ δ), ← Real.rpow_mul hN0.le]
    norm_num; ring_nf
  have hpow2 : N ^ (4 * δ) ≤ N ^ (1 / 5 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hsplit : N ^ (18 / 25 : ℝ) = N ^ (7 / 10 : ℝ) * N ^ (1 / 50 : ℝ) := by
    rw [← Real.rpow_add hN0]; norm_num
  have h710 : N ^ (1 / 5 : ℝ) * N ^ (1 / 2 : ℝ) = N ^ (7 / 10 : ℝ) := by
    rw [← Real.rpow_add hN0]; norm_num
  have hP710 : 0 < N ^ (7 / 10 : ℝ) := Real.rpow_pos_of_pos hN0 _
  calc (Cl * (N ^ δ) ^ 2 * 2 ^ k) ^ 2 * (2 * √(3 * N) * log (3 * N))
      = Cl ^ 2 * N ^ (4 * δ) * (2 ^ k) ^ 2 * (2 * (√3 * N ^ (1 / 2 : ℝ)) * (log 3 + log N)) := by
        rw [Real.sqrt_mul (by norm_num), Real.log_mul (by norm_num) hN0.ne', ← hpow,
          Real.sqrt_eq_rpow N]; ring
    _ ≤ Cl ^ 2 * N ^ (1 / 5 : ℝ) * (2 ^ k) ^ 2 * (2 * (2 * N ^ (1 / 2 : ℝ)) * (2 * log N)) := by
        have : 0 ≤ log 3 + log N := by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 3)]
        gcongr
        linarith
    _ = (8 * Cl ^ 2 * (2 ^ k) ^ 2 * log N) * N ^ (7 / 10 : ℝ) := by rw [← h710]; ring
    _ ≤ η / 2 * (N ^ (18 / 25 : ℝ) / log N ^ k) := by
        rw [hsplit, mul_div_assoc', le_div_iff₀ (pow_pos hl0 k)]
        calc 8 * Cl ^ 2 * (2 ^ k) ^ 2 * log N * N ^ (7 / 10 : ℝ) * log N ^ k
            = (8 * Cl ^ 2 * (2 ^ k) ^ 2 * log N ^ (k + 1)) * N ^ (7 / 10 : ℝ) := by ring
          _ ≤ (η / 2 * N ^ (1 / 50 : ℝ)) * N ^ (7 / 10 : ℝ) :=
            mul_le_mul_of_nonneg_right hcond hP710.le
          _ = _ := by ring

theorem final_asymp (k : ℕ) (hk : 1 ≤ k) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 20) (Cl : ℝ)
    (hCl : 0 ≤ Cl) (C : ℝ) (hC : (2:ℝ) ^ (4 * k + 1) + 2 * k + 3 ≤ C) (K' : ℝ) (hK' : 0 ≤ K')
    (η : ℝ) (hη : 0 < η) :
    ∃ N1 : ℕ, ∀ N : ℕ, N1 ≤ N → ∀ W : ℕ, 0 < W → (W:ℝ) ≤ (N:ℝ) ^ ((7:ℝ) / 25) →
      (Cl * ((N:ℝ) ^ δ) ^ 2 * 2 ^ k) ^ 2 * (2 * √(3 * (N:ℝ)) * log (3 * (N:ℝ))) +
      Cl ^ 2 * (log N ^ (2 ^ (4 * k + 1) + k + 2) * (2 * (K' * N / (φ W * log N ^ C))) +
        (1 / log N ^ (2 ^ (4 * k + 1) + k + 2)) *
          ((2 * log (3 * N) + 18) * N / φ W * (1 + log N) ^ (2 ^ (4 * k + 1)))) ≤
      η * (N / W * (W / (φ W * log N)) ^ k) := by
  set c : ℕ := 2 ^ (4 * k + 1) with hc
  have hC' : (c:ℝ) + 2 * k + 3 ≤ C := by rw [hc]; push_cast; exact hC
  set A : ℝ := Cl ^ 2 * (2 * K' + 5 * 2 ^ c) with hAdef
  have hA0 : 0 ≤ A := by positivity
  set B : ℝ := 8 * Cl ^ 2 * (2 ^ k) ^ 2 with hBdef
  have hB0 : 0 ≤ B := by positivity
  obtain ⟨N0, hN0⟩ := as_log_pow (k + 1) (η / 2 / (B + 1)) (by positivity)
  obtain ⟨N2, hN2⟩ := as_log_ge (max 18 (2 * A / η))
  refine ⟨max N0 N2, fun N hN W hW hWN => ?_⟩
  obtain ⟨hL, h3⟩ := hN2 N (le_of_max_le_right hN)
  have hlog := hN0 N (le_of_max_le_left hN)
  have hN0' : (0:ℝ) < N := by linarith
  have hl18 : 18 ≤ log (N:ℝ) := (le_max_left _ _).trans hL
  have hlA : 2 * A / η ≤ log (N:ℝ) := (le_max_right _ _).trans hL
  have hl0 : 0 < log (N:ℝ) := by linarith
  have hP : (0:ℝ) < (φ W : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hW
  have hPW : (φ W : ℝ) ≤ W := by exact_mod_cast Nat.totient_le W
  have hW0 : (0:ℝ) < W := by exact_mod_cast hW
  -- N / phi W >= N^(18/25)
  have hX : (N:ℝ) ^ (18 / 25 : ℝ) ≤ N / φ W := by
    have e : (N:ℝ) ^ (18 / 25 : ℝ) = N / (N:ℝ) ^ ((7:ℝ) / 25) := by
      rw [← Real.rpow_one_sub' hN0'.le (by norm_num)]
      norm_num
    rw [e]
    calc (N:ℝ) / (N:ℝ) ^ ((7:ℝ) / 25) ≤ N / W :=
          div_le_div_of_nonneg_left hN0'.le hW0 hWN
      _ ≤ N / φ W := div_le_div_of_nonneg_left hN0'.le hP hPW
  -- log(3N) <= 2 log N
  have hL3 : log (3 * (N:ℝ)) ≤ 2 * log N := by
    rw [Real.log_mul (by norm_num) hN0'.ne']
    linarith [log_le_log (by norm_num : (0:ℝ) < 3) h3]
  -- the condition for T1
  have hcond : B * log (N:ℝ) ^ (k + 1) ≤ η / 2 * (N:ℝ) ^ (1 / 50 : ℝ) := by
    have hp : 0 ≤ log (N:ℝ) ^ (k + 1) := by positivity
    calc B * log (N:ℝ) ^ (k + 1) ≤ (B + 1) * log (N:ℝ) ^ (k + 1) := by nlinarith
      _ ≤ (B + 1) * (η / 2 / (B + 1) * (N:ℝ) ^ (1 / 50 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog (by linarith)
      _ = η / 2 * (N:ℝ) ^ (1 / 50 : ℝ) := by field_simp
  have hT1 := as_T1 (N:ℝ) Cl δ η k h3 hδ0 hδ hcond
  have hT2 := as_T2 (N:ℝ) (φ W : ℝ) (log N) (log (3 * N)) C K' Cl c k hN0'.le hP hl18 hL3 hC' hK'
  have hrhs := as_rhs (N:ℝ) W (φ W : ℝ) (log N) k hk hN0'.le hW0 hP hPW hl0
  set X : ℝ := (N:ℝ) / φ W with hXdef
  have hX0 : 0 ≤ X := by positivity
  have hT1' : (Cl * ((N:ℝ) ^ δ) ^ 2 * 2 ^ k) ^ 2 * (2 * √(3 * (N:ℝ)) * log (3 * (N:ℝ))) ≤
      η / 2 * (X / log N ^ k) := by
    refine hT1.trans ?_
    gcongr
  have hT2' : A * X / log (N:ℝ) ^ (k + 1) ≤ η / 2 * (X / log N ^ k) := by
    have hAl : A ≤ η / 2 * log (N:ℝ) := by
      rw [div_le_iff₀ hη] at hlA; linarith
    rw [pow_succ, div_le_iff₀ (by positivity)]
    calc A * X ≤ (η / 2 * log (N:ℝ)) * X := mul_le_mul_of_nonneg_right hAl hX0
      _ = η / 2 * (X / log N ^ k) * (log N ^ k * log N) := by
        field_simp
  calc _ ≤ η / 2 * (X / log N ^ k) + η / 2 * (X / log N ^ k) :=
        add_le_add hT1' (hT2.trans hT2')
    _ = η * (X / log N ^ k) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hrhs hη.le


theorem W_coprime_Z (ε : ℝ) (N Z W : ℕ) (hZ : Z = 1 ∨ Z.Prime)
    (hW : W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p) :
    W.Coprime Z := by
  subst hW
  refine Nat.Coprime.prod_left fun p hp => ?_
  rw [Finset.mem_filter] at hp
  rcases hZ with rfl | hZp
  · exact Nat.coprime_one_right _
  · exact (Nat.coprime_primes hp.2.1 hZp).2 hp.2.2

theorem gset_facts {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 20)
    (hsupp : ∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ)
    (ε : ℝ) (N : ℕ) (hN : 2 ≤ N) (Z : ℕ) (hZ : Z = 1 ∨ Z.Prime) (W : ℕ)
    (hW : W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p)
    (hWpos : 0 < W) (hW725 : (W:ℝ) ≤ (N:ℝ) ^ ((7:ℝ) / 25)) (i0 : Fin k)
    (P : (Fin k → ℕ) × (Fin k → ℕ)) (hP : P ∈ Gset F N Z W i0) :
    (1 ≤ ∏ i, (P.1 i).lcm (P.2 i) ∧ ∏ i, (P.1 i).lcm (P.2 i) ≤ N ∧
      W * ∏ i, (P.1 i).lcm (P.2 i) ∈ (range ⌈(N:ℝ) ^ ((1:ℝ) / 2 - δ)⌉₊).filter
        (fun q => 0 < q ∧ W ∣ q ∧ q.Coprime Z) ∧
      (∏ i, (P.1 i).lcm (P.2 i)).Coprime W) ∧ W * ∏ i, (P.1 i).lcm (P.2 i) ≤ N := by
  unfold Gset at hP
  rw [Finset.mem_filter] at hP
  obtain ⟨-, ⟨hd0, he0, c1, c2⟩, hld, hle⟩ := hP
  obtain ⟨hd1, hdp⟩ := lam_support F δ hsupp N Z hN P.1 hld
  obtain ⟨he1, hep⟩ := lam_support F δ hsupp N Z hN P.2 hle
  set R := ∏ i, (P.1 i).lcm (P.2 i) with hR
  have hR1 : 1 ≤ R := Finset.prod_pos fun i _ => Nat.lcm_pos (hd1 i) (he1 i)
  have hRdvd : R ∣ ∏ i, P.1 i * P.2 i := Finset.prod_dvd_prod_of_dvd _ _ fun i _ => lcm_dvd_de _ _
  have hRle : R ≤ (∏ i, P.1 i) * ∏ i, P.2 i := by
    rw [← Finset.prod_mul_distrib]
    exact Nat.le_of_dvd (Finset.prod_pos fun i _ => Nat.mul_pos (hd1 i) (he1 i)) hRdvd
  have hNr : (1:ℝ) < N := by exact_mod_cast hN
  have hN0 : (0:ℝ) < N := by linarith
  have hRr : (R:ℝ) ≤ (N:ℝ) ^ (2 * δ) := by
    have : (R:ℝ) ≤ (∏ i, (P.1 i : ℝ)) * ∏ i, (P.2 i : ℝ) := by exact_mod_cast hRle
    refine this.trans ?_
    rw [two_mul, Real.rpow_add hN0]
    exact mul_le_mul hdp hep (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
  have hq : ((W * R : ℕ) : ℝ) < (N:ℝ) ^ ((1:ℝ) / 2 - δ) := by
    push_cast
    calc (W:ℝ) * R ≤ (N:ℝ) ^ ((7:ℝ) / 25) * (N:ℝ) ^ (2 * δ) :=
          mul_le_mul hW725 hRr (by positivity) (by positivity)
      _ = (N:ℝ) ^ ((7:ℝ) / 25 + 2 * δ) := (Real.rpow_add hN0 _ _).symm
      _ < (N:ℝ) ^ ((1:ℝ) / 2 - δ) := Real.rpow_lt_rpow_of_exponent_lt hNr (by linarith)
  have hqN : ((W * R : ℕ) : ℝ) ≤ N := by
    refine hq.le.trans ?_
    calc (N:ℝ) ^ ((1:ℝ) / 2 - δ) ≤ (N:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le hNr.le (by linarith)
      _ = N := Real.rpow_one _
  have hqN' : W * R ≤ N := by exact_mod_cast hqN
  have hRW : R.Coprime W :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_right W Z) (Nat.Coprime.coprime_dvd_left hRdvd c2)
  have hRZ : R.Coprime Z :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left Z W) (Nat.Coprime.coprime_dvd_left hRdvd c2)
  refine ⟨⟨hR1, le_trans (Nat.le_mul_of_pos_left R hWpos) hqN', ?_, hRW⟩, hqN'⟩
  rw [Finset.mem_filter, Finset.mem_range]
  refine ⟨Nat.lt_ceil.2 hq, Nat.mul_pos hWpos hR1, dvd_mul_right W R, ?_⟩
  exact Nat.Coprime.mul (W_coprime_Z ε N Z W hZ hW) hRZ

theorem S_stat_nonneg {k m : ℕ} (F : Fin m → Fin k → ℝ → ℝ) (ε : ℝ) (N : ℕ) (Z : ℕ) (W : ℕ)
    (hW : W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p)
    (hLk : (k:ℝ) < ε * log N) (i0 : Fin k) :
    0 ≤ ∑ d ∈ Fintype.piFinset fun _ => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ => Icc 1 N,
      if d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0 := by
  set lam' : (Fin k → ℕ) → ℝ := fun d =>
    if d i0 = 1 ∧ (∏ i, d i).Coprime (W * Z) then lam F N Z d else 0 with hlam'
  have hLge : 0 ≤ ε * log (N:ℝ) := le_trans (Nat.cast_nonneg k) hLk.le
  have hsplit : ∀ d e : Fin k → ℕ, (∏ i, d i * e i).Coprime (W * Z) ↔
      (∏ i, d i).Coprime (W * Z) ∧ (∏ i, e i).Coprime (W * Z) := by
    intro d e
    rw [Finset.prod_mul_distrib, Nat.coprime_mul_iff_left]
  have heq : ∀ d e : Fin k → ℕ,
      (if d i0 = 1 ∧ e i0 = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) =
      if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) then
        lam' d * lam' e / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0 := by
    intro d e
    by_cases hpc : ∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)
    · rw [if_pos hpc]
      by_cases hG : d i0 = 1 ∧ e i0 = 1 ∧ (∏ i, d i * e i).Coprime (W * Z)
      · rw [if_pos ⟨hG.1, hG.2.1, hpc, hG.2.2⟩]
        obtain ⟨hdc, hec⟩ := (hsplit d e).1 hG.2.2
        have hdZ : (∏ i, d i).Coprime Z := Nat.Coprime.coprime_dvd_right (dvd_mul_left Z W) hdc
        have heZ : (∏ i, e i).Coprime Z := Nat.Coprime.coprime_dvd_right (dvd_mul_left Z W) hec
        simp only [hlam', if_pos (And.intro hG.1 hdc), if_pos (And.intro hG.2.1 hec), lam,
          if_pos hdZ, if_pos heZ]
      · rw [if_neg (fun H => hG ⟨H.1, H.2.1, H.2.2.2⟩)]
        have : lam' d = 0 ∨ lam' e = 0 := by
          by_contra hc
          push Not at hc
          simp only [hlam'] at hc
          have h1 : d i0 = 1 ∧ (∏ i, d i).Coprime (W * Z) := by
            by_contra h; exact hc.1 (if_neg h)
          have h2 : e i0 = 1 ∧ (∏ i, e i).Coprime (W * Z) := by
            by_contra h; exact hc.2 (if_neg h)
          exact hG ⟨h1.1, h2.1, (hsplit d e).2 ⟨h1.2, h2.2⟩⟩
        rcases this with h | h <;> simp [h]
    · rw [if_neg hpc, if_neg (fun H => hpc H.2.2.1)]
  rw [Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => heq d e]
  apply S_nonneg
  intro d _ hd i
  simp only [hlam'] at hd
  have hc : d i0 = 1 ∧ (∏ i, d i).Coprime (W * Z) := by by_contra h; exact hd (if_neg h)
  rw [if_pos hc] at hd
  have hdZ : (∏ i, d i).Coprime Z := Nat.Coprime.coprime_dvd_right (dvd_mul_left Z W) hc.2
  have hmu : ∏ i, (μ (d i) : ℝ) ≠ 0 := by
    simp only [lam, if_pos hdZ] at hd
    exact left_ne_zero_of_mul hd
  have hmui := Finset.prod_ne_zero_iff.1 hmu i (mem_univ i)
  refine ⟨?_, fun p hp hpd => ?_⟩
  · have : μ (d i) ≠ 0 := by exact_mod_cast hmui
    exact ArithmeticFunction.moebius_ne_zero_iff_squarefree.1 this
  · by_contra hpk
    push Not at hpk
    have hpd' : p ∣ ∏ i, d i := hpd.trans (Finset.dvd_prod_of_mem d (mem_univ i))
    have hcop := Nat.Coprime.coprime_dvd_left hpd' hc.2
    have hpZ : p ≠ Z := by
      rintro rfl
      have := Nat.Coprime.coprime_dvd_right (dvd_mul_left p W) hcop
      exact hp.one_lt.ne' ((Nat.coprime_self _).1 this)
    have hpL : (p:ℝ) ≤ ε * log N := by
      have : (p:ℝ) ≤ k := by exact_mod_cast hpk
      linarith
    have hpP := (mem_P_iff hLge Z p).2 ⟨hp, hpL, hpZ⟩
    have hpW : p ∣ W := hW ▸ Finset.dvd_prod_of_mem (fun p => p) hpP
    have := Nat.Coprime.coprime_dvd_right (hpW.trans (dvd_mul_right W Z)) hcop
    exact hp.one_lt.ne' ((Nat.coprime_self _).1 this)

lemma key_psi (η N ψd ℓ L3 : ℝ) (hη : 0 < η) (hN : 0 < N) (hℓ : 0 < ℓ) (hl3 : L3 = log 3 + ℓ)
    (hL3 : 0 ≤ L3) (hℓ3 : 2 * log 3 / η ≤ ℓ) (hψd' : (1 - η / 2) * N ≤ ψd) (hψd0 : 0 ≤ ψd) :
    (1 - η) * N * L3 ≤ ψd * ℓ := by
  rcases le_or_gt 1 η with h1 | h1
  · have h2 : (1 - η) * N * L3 ≤ 0 := by
      rw [mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hN.le hL3)
    exact h2.trans (mul_nonneg hψd0 hℓ.le)
  · rw [hl3]
    have hlog3 : log 3 ≤ η / 2 * ℓ := by
      rw [div_le_iff₀ hη] at hℓ3; linarith
    have hl30 : 0 < log (3:ℝ) := Real.log_pos (by norm_num)
    have a1 : (1 - η) * log 3 ≤ η / 2 * ℓ := by
      have : (1 - η) * log 3 ≤ log 3 := by nlinarith
      linarith
    have a2 : (1 - η) * N * (log 3 + ℓ) ≤ (1 - η / 2) * N * ℓ := by
      have := mul_le_mul_of_nonneg_left a1 hN.le
      nlinarith
    have a3 : (1 - η / 2) * N * ℓ ≤ ψd * ℓ := mul_le_mul_of_nonneg_right hψd' hℓ.le
    linarith

lemma combine (S N Φ ℓ L3 Y η A X1 ψd Sl Slb PP PPb Cl ES ESb : ℝ)
    (hS : 0 ≤ S) (hΦ : 0 < Φ) (hℓ : 0 < ℓ) (hL3 : 1 ≤ L3)
    (hkey : (1 - η) * N * L3 ≤ ψd * ℓ)
    (hE : ψd / Φ * S - Cl ^ 2 * ES ≤ X1)
    (hY : X1 - Sl ^ 2 * PP ≤ L3 * Y)
    (hPP : PP ≤ PPb) (hPP0 : 0 ≤ PP) (hSl : Sl ≤ Slb) (hSl0 : 0 ≤ Sl)
    (hES : ES ≤ ESb) (hES0 : 0 ≤ ES)
    (hfin : Slb ^ 2 * PPb + Cl ^ 2 * ESb ≤ η * A) :
    (1 - η) * (N / (Φ * ℓ) * S) ≤ Y + η * A := by
  have hL30 : 0 < L3 := by linarith
  have e1 : (1 - η) * (N / (Φ * ℓ) * S) ≤ ψd / Φ * S / L3 := by
    have : (1 - η) * (N / (Φ * ℓ) * S) = ((1 - η) * N * L3) * (S / (Φ * ℓ * L3)) := by
      field_simp
    rw [this]
    have h2 : ψd / Φ * S / L3 = (ψd * ℓ) * (S / (Φ * ℓ * L3)) := by field_simp
    rw [h2]
    exact mul_le_mul_of_nonneg_right hkey (by positivity)
  have e2 : Sl ^ 2 * PP + Cl ^ 2 * ES ≤ η * A := by
    have : Sl ^ 2 * PP ≤ Slb ^ 2 * PPb :=
      mul_le_mul (pow_le_pow_left₀ hSl0 hSl 2) hPP hPP0 (by nlinarith)
    have : Cl ^ 2 * ES ≤ Cl ^ 2 * ESb := mul_le_mul_of_nonneg_left hES (sq_nonneg _)
    linarith
  have e3 : ψd / Φ * S / L3 ≤ Y + (Sl ^ 2 * PP + Cl ^ 2 * ES) / L3 := by
    rw [div_le_iff₀ hL30, add_mul, div_mul_cancel₀ _ hL30.ne']
    linarith
  have e4 : (Sl ^ 2 * PP + Cl ^ 2 * ES) / L3 ≤ Sl ^ 2 * PP + Cl ^ 2 * ES :=
    div_le_self (by positivity) hL3
  linarith

theorem solution : H3 := by
  intro k δ hδ0 hδ m F hF hsupp
  have hδ1 : δ ≤ 1 := by linarith
  have hBd : ∀ j l, ∃ B : ℝ, ∀ t, ‖F j l t‖ ≤ B := fun j l =>
    (hF j l).1.continuous.bounded_above_of_compact_support (hF j l).2.1
  choose Bf hBf using hBd
  set Mb : ℝ := ∑ j, ∑ l, |Bf j l| with hMbdef
  have hM0 : 0 ≤ Mb := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : ∀ j l t, |F j l t| ≤ Mb := by
    intro j l t
    calc |F j l t| ≤ Bf j l := by simpa [Real.norm_eq_abs] using hBf j l t
      _ ≤ |Bf j l| := le_abs_self _
      _ ≤ ∑ l', |Bf j l'| :=
        Finset.single_le_sum (f := fun l' => |Bf j l'|) (fun _ _ => abs_nonneg _) (mem_univ l)
      _ ≤ Mb :=
        Finset.single_le_sum (f := fun j' => ∑ l', |Bf j' l'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (mem_univ j)
  set Cl : ℝ := m * Mb ^ k with hCldef
  have hCl : 0 ≤ Cl := by positivity
  refine ⟨(2:ℝ) ^ (4 * k + 1) + 2 * k + 3, by positivity, fun C hC =>
    ⟨1 / 5, by norm_num, fun ε hε0 hε K η hη => ?_⟩⟩
  rcases Nat.eq_zero_or_pos k with hk0 | hk
  · subst hk0
    exact ⟨0, fun N _ Z _ _ h b _ _ _ W _ w _ i₀ => i₀.elim0⟩
  obtain ⟨N1, hN1⟩ := psi_interval (η / 2) (by positivity)
  obtain ⟨N2, hN2⟩ := W_facts ε hε0 hε
  obtain ⟨N3, hN3⟩ := final_asymp k hk δ hδ0 hδ Cl hCl C hC (max K 0) (le_max_right _ _) η hη
  obtain ⟨N4, hN4⟩ := as_log_ge (max (2 * log 3 / η) (k / ε + 1))
  refine ⟨max (max N1 N2) (max N3 N4), ?_⟩
  intro N hN Z hZ hBV h b hhN hh hb W hW w hw i₀
  have hNN1 : N1 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNN2 : N2 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNN3 : N3 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNN4 : N4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨hlogN, hN3r⟩ := hN4 N hNN4
  have hN2' : 2 ≤ N := by
    have : (2:ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hNr : (1:ℝ) < N := by exact_mod_cast hN2'
  have hN0 : (0:ℝ) < N := by linarith
  set ℓ := log (N:ℝ) with hℓ
  have hℓk : (k:ℝ) < ε * ℓ := by
    have h1 : k / ε + 1 ≤ ℓ := le_trans (le_max_right _ _) hlogN
    have h2 : (k:ℝ) / ε < ℓ := by linarith
    rwa [div_lt_iff₀ hε0, mul_comm] at h2
  have hℓ3 : 2 * log 3 / η ≤ ℓ := le_trans (le_max_left _ _) hlogN
  have hℓpos : 0 < ℓ := Real.log_pos hNr
  obtain ⟨hWsf, hWlt, hWpf, hW725⟩ := hN2 N hNN2 Z W hW
  obtain ⟨hWpos, -⟩ := W_pos_le ε N Z W hW
  have hφW : (0:ℝ) < φ W := by exact_mod_cast Nat.totient_pos.2 hWpos
  set i0 := i₀
  -- Bombieri-Vinogradov input at x1 and x2
  obtain ⟨M1, hM1, hB1⟩ := hBV W hWsf hWlt hWpf (N + h i0) (by omega) (by have := hhN i0; omega)
  obtain ⟨M2, hM2, hB2⟩ := hBV W hWsf hWlt hWpf (2 * N + h i0) (by omega) (by have := hhN i0; omega)
  set Qset := (range ⌈(N:ℝ) ^ ((1:ℝ) / 2 - δ)⌉₊).filter (fun q => 0 < q ∧ W ∣ q ∧ q.Coprime Z)
    with hQset
  have hMnn : ∀ q ∈ Qset, 0 ≤ M1 q ∧ 0 ≤ M2 q := fun q hq =>
    ⟨(abs_nonneg _).trans (hM1 q hq 1 (Nat.coprime_one_left q)),
      (abs_nonneg _).trans (hM2 q hq 1 (Nat.coprime_one_left q))⟩
  set B := max K 0 * N / (φ W * log N ^ C) with hBdef
  have hden : 0 < (φ W : ℝ) * log N ^ C := mul_pos hφW (Real.rpow_pos_of_pos hℓpos _)
  have hKB : K * N / (φ W * log N ^ C) ≤ B :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hN0.le) hden.le
  -- error bound
  set s : ℝ := ℓ ^ (2 ^ (4 * k + 1) + k + 2) with hs
  have hspos : 0 < s := by positivity
  set c : ℝ := 2 * log (3 * N) + 18 with hc
  have hcpos : 0 ≤ c := by
    have : 0 ≤ log (3 * (N:ℝ)) := Real.log_nonneg (by linarith)
    linarith
  have hLge : 0 ≤ ε * log (N:ℝ) := by positivity
  have hErr : ∑ P ∈ Gset F N Z W i0, |Err ε N Z b h i0 W P.1 P.2| ≤
      s * (2 * B) + (1 / s) * (c * N / φ W * (1 + log N) ^ (2 ^ (4 * k + 1))) := by
    refine err_sum_bound (Gset F N Z W i0) (fun P => |Err ε N Z b h i0 W P.1 P.2|) W N hWpos Qset
      M1 M2 c B s hspos hcpos
      (fun P hP => (gset_facts F δ hδ0 hδ hsupp ε N hN2' Z hZ W hW hWpos hW725 i0 P hP).1)
      ?_ ?_ hMnn (hB1.trans hKB) (hB2.trans hKB)
    all_goals
      intro P hP
      have hGf := gset_facts F δ hδ0 hδ hsupp ε N hN2' Z hZ W hW hWpos hW725 i0 P hP
      have hP' := hP
      unfold Gset at hP'
      rw [Finset.mem_filter] at hP'
      obtain ⟨-, ⟨hd0, he0, c1, c2⟩, hld, hle⟩ := hP'
      have hq := hGf.1.2.2.1
      have hpe := pair_err N Z b W ε rfl _ h P.1 P.2 i0 (by omega) (hhN i0) hh hb
        (fun p => mem_P_iff hLge Z p) hW
        (lam_support F δ hsupp N Z hN2' P.1 hld).1 (lam_support F δ hsupp N Z hN2' P.2 hle).1
        hd0 he0 (lam_coprime F N Z P.1 hld) (lam_coprime F N Z P.2 hle) c1
        (Nat.Coprime.coprime_dvd_right (dvd_mul_right W Z) c2) _ rfl hGf.2 _ _
        (hM1 _ hq) (hM2 _ hq)
    · exact hpe.1
    · exact hpe.2
  -- expansion and lower bound
  have hlamCl : ∀ d, |lam F N Z d| ≤ Cl := fun d => lam_abs_le F Mb hM0 hM N Z d
  have hE := expansion F δ hsupp ε hε0 N hN2' Z hZ h b hh hb W hW i0 Cl hlamCl
  have hY := lower_Y F δ hδ1 hsupp ε N hN2' Z h b i0 (hhN i0) w hw
  have hYI : (∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), ∑ e ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N),
      (if d i0 = 1 ∧ e i0 = 1 then lam F N Z d * lam F N Z e * Inn ε N Z b h i0 d e else 0)) -
      (∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), |lam F N Z d|) ^ 2 *
        ∑ m ∈ Ioc 0 (3 * N), (if ¬ m.Prime then Λ m else 0) ≤
      log (3 * N) * ∑ n ∈ Ioc N (2 * N), (if (n + h i0).Prime then w n else 0) := hY
  have hS0 := S_stat_nonneg F ε N Z W hW hℓk i0
  have hPP := pp_sum_le (3 * N) (by omega)
  push_cast at hPP
  have hPP0 : 0 ≤ ∑ m ∈ Ioc 0 (3 * N), (if ¬ m.Prime then Λ m else 0) :=
    Finset.sum_nonneg fun x _ => by
      split_ifs <;> first | exact le_refl _ | exact ArithmeticFunction.vonMangoldt_nonneg
  have hSl := sum_lam_le F δ hsupp Mb hM0 hM N Z hN2'
  have hSl0 : 0 ≤ ∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), |lam F N Z d| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hfin := hN3 N hNN3 W hWpos hW725
  -- PNT
  have hpsi0 := hN1 N hNN1 (h i0) (hhN i0)
  rw [psi_nat, psi_nat] at hpsi0
  set ψd := psiN (2 * N + h i0) - psiN (N + h i0) with hψd
  have hψd' : (1 - η / 2) * N ≤ ψd := hpsi0
  have hψd0 : 0 ≤ ψd := sub_nonneg.2 (psiN_mono (by omega))
  have hl3 : log (3 * (N:ℝ)) = log 3 + ℓ := Real.log_mul (by norm_num) hN0.ne'
  have hl3ge : 1 ≤ log (3 * (N:ℝ)) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hkey := key_psi η N ψd ℓ (log (3 * N)) hη hN0 hℓpos hl3 (by linarith) hℓ3 hψd' hψd0
  exact combine _ N (φ W) ℓ (log (3 * N)) _ η _ _ ψd _ _ _ _ Cl _ _ hS0 hφW hℓpos hl3ge hkey hE hYI
    hPP hPP0 hSl hSl0 hErr (Finset.sum_nonneg fun _ _ => abs_nonneg _) hfin

end Target3


theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := Target3.solution
