import OMAReductions.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.pintz.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1 of step Erdos5.erdos_5.variants.pintz.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1
-- Source: W. D. Banks, T. Freiberg, J. Maynard, On limit points of the sequence of
-- normalized prime gaps, Proc. London Math. Soc. 113 (2016) 515-539, arXiv:1404.5094,
-- Section 4.2: Lemma 4.4 and the proof of Lemma 4.5 (i), (ii). Lemma 4.4 is
-- D. H. J. Polymath, Variants of the Selberg sieve, and bounded intervals containing many primes,
-- Res. Math. Sci. 1 (2014), Section 4.
-- Credit: @evowizz

/-!
The step is BFM Lemma 4.5 (i), (ii) for the weights `w n = (sum_{d i | n + h i} lambda d)^2`,
`lambda d = prod mu (d i) * sum_j prod_l F j l (log (d l) / log N)` (`prod d` coprime to `Z`), with
`S = sum_{d, e} lambda d lambda e / prod lcm (d i) (e i)` and `S_phi i0` the same sum with
`d i0 = e i0 = 1` and `phi (lcm)` in the denominator, both over `d i e i` pairwise coprime and coprime
to `W Z`, and `B = phi W log N / W`:

* `H1` is Lemma 4.4 (after Polymath8b) summed over `j, j'`: `S <= (1 + eta) I B^-k` and
  `S_phi i0 >= (1 - eta) J i0 B^-(k-1)`. No primes in progressions are involved.
* `H2` is the expansion for (i): expand the square, count `n` in the residue classes by CRT
  (non-coprime pairs give no `n`, by the conditions on `h` and `b`), error `O(N^(2 delta + o(1)))`:
  `sum w <= N / W * S + eta A I`.
* `H3` is the expansion for (ii): `n + h i0` prime forces `d i0 = 1`, the prime count in each class
  is the PNT main term over `phi`, the error is the BV hypothesis with `q0 = W` (Cauchy-Schwarz),
  and `S_phi >= 0`: `(1 - eta) N / (phi W log N) * S_phi i0 <= sum over n + h i0 prime of w + eta A`.

`main` combines them, using `A = N / (phi W log N) * B^-(k-1)` and `J >= 0`.
-/

open Filter Real Finset MeasureTheory
open scoped Classical Nat ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1


/-- Lemma 4.4 of BFM (after Polymath8b) in lambda form: the main-term double sums. -/
def H1 : Prop :=
∀ c : ℝ, 0 < c → ∀ k : ℕ, 0 < k → ∀ δ : ℝ, 0 < δ → δ < 1 / 20 → ∀ (m:ℕ) (F : Fin m → Fin k → ℝ → ℝ),
(∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l) ∧ ∀ t, 0 ≤ F j l t) →
(∀ j (t : Fin k → ℝ), (∀ l, 0 ≤ t l) → ∏ l, F j l (t l) ≠ 0 → ∑ l, t l ≤ δ) →
∀ ε : ℝ, 0 < ε → ε < 1 → ∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ,
(Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
∀ I : ℝ, I = (∫ t in Set.univ.pi fun _ => Set.Ici (0:ℝ), (∑ j, ∏ l, deriv (F j l) (t l)) ^ 2) →
∀ J : Fin k → ℝ, (∀ i₀, J i₀ = ∫ t in Set.univ.pi fun i => if i = i₀ then Set.Icc (0:ℝ) 1 else Set.Ici 0,
(∫ u in Set.Ici (0:ℝ), ∑ j, ∏ l, deriv (F j l) (Function.update t i₀ u l)) ^ 2) →
(∑ d ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
(∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, ((d i).lcm (e i) : ℝ) else 0)
≤ (1 + η) * I * (W / (φ W * log N)) ^ k ∧
∀ i₀, (1 - η) * J i₀ * (W / (φ W * log N)) ^ (k - 1) ≤
∑ d ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
if d i₀ = 1 ∧ e i₀ = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
(∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0

/-- Sieve expansion for BFM Lemma 4.5 (i): counting n in progressions, error O(N^(2 delta + o(1))). -/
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

/-- BFM Lemma 4.5 (ii) expansion (BV + PNT). -/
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

theorem main : H1 → H2 → H3 → OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro hA hB hC c hc k hk δ hδ hδ20 m F hF hsupp
  obtain ⟨C₀, hC₀, hCC⟩ := hC k δ hδ hδ20 m F hF hsupp
  refine ⟨C₀, hC₀, fun C hC => ?_⟩
  obtain ⟨ε₀, hε₀, hεε⟩ := hCC C hC
  refine ⟨min ε₀ (1/2), lt_min hε₀ (by norm_num), fun ε hε hεlt K η hη => ?_⟩
  have hε1 : ε < ε₀ := lt_of_lt_of_le hεlt (min_le_left _ _)
  have hε2 : ε < 1/2 := lt_of_lt_of_le hεlt (min_le_right _ _)
  obtain ⟨Jv, hJv⟩ : ∃ Jv : Fin k → ℝ, ∀ i₀, Jv i₀ = ∫ t in Set.univ.pi fun i => if i = i₀ then
      Set.Icc (0:ℝ) 1 else Set.Ici 0,
      (∫ u in Set.Ici (0:ℝ), ∑ j, ∏ l, deriv (F j l) (Function.update t i₀ u l)) ^ 2 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨m₀, hm₀, hm₀J⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ i, 0 < Jv i → m₀ ≤ Jv i := by
    by_cases hs : (univ.filter fun i => 0 < Jv i).Nonempty
    · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ Jv hs
      exact ⟨Jv i, (mem_filter.1 hi).2, fun j hj => hmin j (mem_filter.2 ⟨mem_univ _, hj⟩)⟩
    · exact ⟨1, one_pos, fun j hj => (hs ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩⟩).elim⟩
  set η₁ : ℝ := η * m₀ / (4 * (m₀ + 1) * (η + 1)) with hη₁def
  have hη₁ : 0 < η₁ := by positivity
  have hη₁1 : η₁ ≤ 1/2 := by
    rw [hη₁def, div_le_iff₀ (by positivity)]; nlinarith [mul_pos hη hm₀]
  obtain ⟨NA, hNA⟩ := hA c hc k hk δ hδ hδ20 m F hF hsupp ε hε (by linarith) (η/2) (by positivity)
  obtain ⟨NB, hNB⟩ := hB c hc k hk δ hδ hδ20 m F hF hsupp ε hε hε2 (η/2) (by positivity)
  obtain ⟨NC, hNC⟩ := hεε ε hε hε1 K η₁ hη₁
  refine ⟨max NA (max NB NC), fun N hN Z hZ hBV h b hh hhd hb W hW A hA' w hw I hI J hJ => ?_⟩
  have hNA' : NA ≤ N := le_trans (le_max_left _ _) hN
  have hNB' : NB ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNC' : NC ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  obtain ⟨hAI, hAJ⟩ := hNA N hNA' Z hZ W hW I hI J hJ
  have hBi := hNB N hNB' Z hZ h b hh hhd hb W hW A hA' w hw I hI
  have hCi := hNC N hNC' Z (hZ.imp_right fun h => h.1) hBV h b hh hhd hb W hW w hw
  rw [← hA'] at hCi
  have hW0 : (0:ℝ) < W := by
    rw [hW]; push_cast
    exact Finset.prod_pos fun p hp => by exact_mod_cast (mem_filter.1 hp).2.1.pos
  have hlog : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have hAnn : 0 ≤ A := by rw [hA']; positivity
  constructor
  · have hNW : (0:ℝ) ≤ N / W := by positivity
    have key : (N:ℝ) / W * ((1 + η/2) * I * (W / (φ W * log N)) ^ k) = (1 + η/2) * A * I := by
      rw [hA']; ring
    have := mul_le_mul_of_nonneg_left hAI hNW
    linarith
  · intro i₀
    have hJi : J i₀ = Jv i₀ := (hJ i₀).trans (hJv i₀).symm
    have hJnn : 0 ≤ J i₀ := by rw [hJ i₀]; exact integral_nonneg fun t => sq_nonneg _
    have hPnn : 0 ≤ ∑ n ∈ Ioc N (2 * N), if (n + h i₀).Prime then w n else 0 := by
      apply Finset.sum_nonneg; intro n _
      split_ifs
      · rw [hw n]; split_ifs <;> positivity
      · exact le_rfl
    have hpow : ((W:ℝ) / (φ W * log N)) ^ k = (W / (φ W * log N)) ^ (k - 1) * (W / (φ W * log N)) := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have hAX : A = N / (φ W * log N) * (W / (φ W * log N)) ^ (k - 1) := by
      rw [hA', hpow]
      calc (N:ℝ) / W * ((W / (φ W * log N)) ^ (k - 1) * (W / (φ W * log N)))
          = N / W * (W / (φ W * log N)) * (W / (φ W * log N)) ^ (k - 1) := by ring
        _ = N / (φ W * log N) * (W / (φ W * log N)) ^ (k - 1) := by
          rw [div_mul_div_comm, mul_comm (N:ℝ) W, mul_div_mul_left _ _ hW0.ne']
    rcases hJnn.eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; exact hPnn
    · have hm : m₀ ≤ J i₀ := hJi ▸ hm₀J i₀ (hJi ▸ hpos)
      have hX : (0:ℝ) ≤ N / (φ W * log N) := by positivity
      have h1 := mul_le_mul_of_nonneg_left (hAJ i₀) hX
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 1 - η₁)
      have h3 : (N:ℝ) / (φ W * log N) * ((1 - η/2) * J i₀ * (W / (φ W * log N)) ^ (k - 1))
          = (1 - η/2) * J i₀ * A := by rw [hAX]; ring
      rw [h3] at h2
      have h4 : η₁ * (J i₀ + 1) ≤ η * J i₀ / 2 := by
        rw [hη₁def, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hη.le (sub_nonneg.2 hm), mul_nonneg (mul_nonneg hη.le hJnn) hm₀.le,
          mul_nonneg (mul_nonneg hη.le hJnn) hη.le, mul_nonneg (mul_nonneg (mul_nonneg hη.le hJnn) hη.le) hm₀.le]
      have h5 := mul_le_mul_of_nonneg_left h4 hAnn
      have h6 : 0 ≤ η₁ * η * (J i₀ * A) := by positivity
      have h7 := hCi i₀
      nlinarith [h2, h5, h6, h7]

end OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
