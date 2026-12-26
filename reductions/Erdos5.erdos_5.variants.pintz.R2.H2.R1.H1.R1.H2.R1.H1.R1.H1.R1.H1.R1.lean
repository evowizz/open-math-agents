import OMAReductions.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Reduction Erdos5.erdos_5.variants.pintz.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1 of step Erdos5.erdos_5.variants.pintz.R2.H2.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1
-- Source: W. D. Banks, T. Freiberg, J. Maynard, On limit points of the sequence of
-- normalized prime gaps, Proc. London Math. Soc. 113 (2016) 515-539, arXiv:1404.5094, Lemma 4.4,
-- after D. H. J. Polymath, Variants of the Selberg sieve, and bounded intervals containing many
-- primes, Res. Math. Sci. 1 (2014).
-- Credit: @evowizz

/-!
The step is BFM Lemma 4.4 summed over a sum of products `F = sum_j prod_l F j l`. Both hypotheses
are Lemma 4.4 for one pair of product weights `prod_l F l`, `prod_l G l` (smooth, compactly
supported, product supports in `sum t <= 1`), uniformly in the excluded prime `Z`:
the double sum of `prod mu (d l) F l (log (d l) / log N) * prod mu (e l) G l (log (e l) / log N)`
over `d i e i` pairwise coprime and coprime to `W Z` is
`(prod_l int_0^inf F l' G l') B^-card + o(B^-card)`, `B = phi W log N / W`:

* `H1` with denominators `prod lcm (d i) (e i)`,
* `H2` with denominators `prod phi (lcm (d i) (e i))`.

`main` expands both target sums bilinearly over `(j, j')`, writes `I` and `J i0` as the matching
Gram sums of `prod_l int F' F'` (Fubini, and `int_0^inf F' = - F 0` for the pinned coordinate),
treats the pinned coordinate `d i0 = e i0 = 1` as dimension `k - 1`, and handles `I = 0` and
`J i0 = 0` separately (then `F` vanishes on the orthant, so both sums vanish).
-/

open Filter Real Finset MeasureTheory
open scoped Classical Nat ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius

namespace OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

namespace Reduction

/-- Product formula for a set integral over a box. -/
lemma setIntegral_pi_prod {ι : Type} [Fintype ι] (S : ι → Set ℝ) (h : ι → ℝ → ℝ) :
    ∫ t in Set.univ.pi S, ∏ l, h l (t l) = ∏ l, ∫ x in S l, h l x := by
  rw [volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]

lemma integrableOn_pi_prod {ι : Type} [Fintype ι] (S : ι → Set ℝ) (h : ι → ℝ → ℝ)
    (hi : ∀ l, IntegrableOn (h l) (S l)) :
    IntegrableOn (fun t : ι → ℝ => ∏ l, h l (t l)) (Set.univ.pi S) := by
  unfold IntegrableOn
  rw [volume_pi, Measure.restrict_pi_pi]
  exact Integrable.fintype_prod hi

lemma sq_sum_prod {ι : Type} [Fintype ι] {m : ℕ} (h : Fin m → ι → ℝ → ℝ) (t : ι → ℝ) :
    (∑ j, ∏ l, h j l (t l)) ^ 2 = ∑ j, ∑ j', ∏ l, (h j l (t l) * h j' l (t l)) := by
  rw [sq, Finset.sum_mul_sum]
  simp_rw [Finset.prod_mul_distrib]

lemma gram {ι : Type} [Fintype ι] {m : ℕ} (S : ι → Set ℝ) (h : Fin m → ι → ℝ → ℝ)
    (hi : ∀ j j' l, IntegrableOn (fun x => h j l x * h j' l x) (S l)) :
    IntegrableOn (fun t : ι → ℝ => (∑ j, ∏ l, h j l (t l)) ^ 2) (Set.univ.pi S) ∧
    ∫ t in Set.univ.pi S, (∑ j, ∏ l, h j l (t l)) ^ 2 =
      ∑ j, ∑ j', ∏ l, ∫ x in S l, h j l x * h j' l x := by
  simp_rw [sq_sum_prod]
  have hI : ∀ j j', IntegrableOn (fun t : ι → ℝ => ∏ l, (h j l (t l) * h j' l (t l)))
      (Set.univ.pi S) := fun j j' =>
    integrableOn_pi_prod S (fun l x => h j l x * h j' l x) (fun l => hi j j' l)
  refine ⟨?_, ?_⟩
  · exact integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => hI j j'
  · rw [integral_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => hI j j']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_finsetSum _ fun j' _ => hI j j']
    refine Finset.sum_congr rfl fun j' _ => ?_
    exact setIntegral_pi_prod S (fun l x => h j l x * h j' l x)

lemma vanish {ι : Type} [Fintype ι] {m : ℕ} (S S' : ι → Set ℝ) (h : Fin m → ι → ℝ → ℝ)
    (hS' : ∀ l, S' l ⊆ S l)
    (hi : ∀ j j' l, IntegrableOn (fun x => h j l x * h j' l x) (S l))
    (hi' : ∀ j l, IntegrableOn (h j l) (S' l))
    (h0 : ∫ t in Set.univ.pi S, (∑ j, ∏ l, h j l (t l)) ^ 2 = 0) :
    ∑ j, ∏ l, ∫ x in S' l, h j l x = 0 := by
  obtain ⟨hint, -⟩ := gram S h hi
  have hae := (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun t => sq_nonneg _) hint).1 h0
  have hae' : (fun t : ι → ℝ => ∑ j, ∏ l, h j l (t l)) =ᵐ[volume.restrict (Set.univ.pi S')] 0 := by
    have hsub : Set.univ.pi S' ⊆ Set.univ.pi S := Set.pi_mono fun l _ => hS' l
    have := ae_restrict_of_ae_restrict_of_subset hsub hae
    filter_upwards [this] with t ht
    simpa using ht
  have hI' : ∀ j, IntegrableOn (fun t : ι → ℝ => ∏ l, h j l (t l)) (Set.univ.pi S') :=
    fun j => integrableOn_pi_prod S' (h j) (hi' j)
  have := integral_eq_zero_of_ae hae'
  rw [integral_finsetSum _ fun j _ => hI' j] at this
  rw [← this]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (setIntegral_pi_prod S' (h j)).symm

lemma integral_Ici_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (b : ℝ) : ∫ x in Set.Ici b, deriv f x = - f b := by
  rw [integral_Ici_eq_integral_Ioi]
  exact hc.integral_Ioi_deriv_eq (hf.of_le (by exact_mod_cast le_top)) b

lemma integrable_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f) :
    Integrable (deriv f) := by
  exact (hf.continuous_deriv (by exact_mod_cast le_top)).integrable_of_hasCompactSupport hc.deriv

lemma integrable_deriv_mul {f g : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    Integrable (fun x => deriv f x * deriv g x) := by
  exact ((hf.continuous_deriv (by exact_mod_cast le_top)).mul
    (hg.continuous_deriv (by exact_mod_cast le_top))).integrable_of_hasCompactSupport
    hc.deriv.mul_right


section Integrals

variable {m k : ℕ} (F : Fin m → Fin k → ℝ → ℝ)
  (hF : ∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l))
include hF

lemma I_eq :
    (∫ t in Set.univ.pi fun _ => Set.Ici (0:ℝ), (∑ j, ∏ l, deriv (F j l) (t l)) ^ 2) =
      ∑ j, ∑ j', ∏ l, ∫ x in Set.Ici (0:ℝ), deriv (F j l) x * deriv (F j' l) x :=
  (gram (fun _ => Set.Ici (0:ℝ)) (fun j l => deriv (F j l)) fun j j' l =>
    (integrable_deriv_mul (hF j l).1 (hF j l).2 (hF j' l).1).integrableOn).2

lemma I_zero
    (h0 : (∫ t in Set.univ.pi fun _ => Set.Ici (0:ℝ), (∑ j, ∏ l, deriv (F j l) (t l)) ^ 2) = 0)
    (t : Fin k → ℝ) (ht : ∀ l, 0 ≤ t l) : ∑ j, ∏ l, F j l (t l) = 0 := by
  have := vanish (fun _ => Set.Ici (0:ℝ)) (fun l => Set.Ici (t l)) (fun j l => deriv (F j l))
    (fun l => Set.Ici_subset_Ici.2 (ht l))
    (fun j j' l => (integrable_deriv_mul (hF j l).1 (hF j l).2 (hF j' l).1).integrableOn)
    (fun j l => (integrable_deriv (hF j l).1 (hF j l).2).integrableOn) h0
  simp_rw [integral_Ici_deriv (hF _ _).1 (hF _ _).2, Finset.prod_neg, ← Finset.mul_sum] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (by norm_num))

lemma inner_eq (i₀ : Fin k) (t : Fin k → ℝ) :
    (∫ u in Set.Ici (0:ℝ), ∑ j, ∏ l, deriv (F j l) (Function.update t i₀ u l)) =
      - ∑ j, ∏ l, (if l = i₀ then (fun _ => F j i₀ 0) else deriv (F j l)) (t l) := by
  have hp : ∀ j (u : ℝ), ∏ l, deriv (F j l) (Function.update t i₀ u l) =
      deriv (F j i₀) u * ∏ l : {l // l ≠ i₀}, deriv (F j l.1) (t l.1) := by
    intro j u
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
    simp only [Function.update_self]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [Function.update_of_ne l.2]
  simp_rw [hp]
  rw [integral_finsetSum _ fun j _ =>
    ((integrable_deriv (hF j i₀).1 (hF j i₀).2).mul_const _).integrableOn]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, integral_Ici_deriv (hF j i₀).1 (hF j i₀).2,
    Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
  simp only [if_true]
  rw [neg_mul]
  congr 2
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [if_neg l.2]

lemma J_integrable (i₀ : Fin k) : ∀ j j' l, IntegrableOn
    (fun x => (if l = i₀ then (fun _ => F j i₀ 0) else deriv (F j l)) x *
      (if l = i₀ then (fun _ => F j' i₀ 0) else deriv (F j' l)) x)
    ((fun i => if i = i₀ then Set.Icc (0:ℝ) 1 else Set.Ici 0) l) := by
  intro j j' l
  by_cases hl : l = i₀
  · subst hl
    simp only [if_true]
    exact integrableOn_const (by simp)
  · simp only [if_neg hl]
    exact (integrable_deriv_mul (hF j l).1 (hF j l).2 (hF j' l).1).integrableOn

lemma J_eq (i₀ : Fin k) :
    (∫ t in Set.univ.pi fun i => if i = i₀ then Set.Icc (0:ℝ) 1 else Set.Ici 0,
      (∫ u in Set.Ici (0:ℝ), ∑ j, ∏ l, deriv (F j l) (Function.update t i₀ u l)) ^ 2) =
    ∑ j, ∑ j', F j i₀ 0 * F j' i₀ 0 *
      ∏ l : {l // l ≠ i₀}, ∫ x in Set.Ici (0:ℝ), deriv (F j l.1) x * deriv (F j' l.1) x := by
  simp_rw [inner_eq F hF i₀, neg_sq]
  rw [(gram _ _ (J_integrable F hF i₀)).2]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
  simp only [if_true]
  congr 1
  · simp
  · refine Finset.prod_congr rfl fun l _ => ?_
    simp only [if_neg l.2]

lemma J_zero (i₀ : Fin k)
    (h0 : (∫ t in Set.univ.pi fun i => if i = i₀ then Set.Icc (0:ℝ) 1 else Set.Ici 0,
      (∫ u in Set.Ici (0:ℝ), ∑ j, ∏ l, deriv (F j l) (Function.update t i₀ u l)) ^ 2) = 0)
    (t : Fin k → ℝ) (ht : ∀ l, 0 ≤ t l) (ht0 : t i₀ = 0) : ∑ j, ∏ l, F j l (t l) = 0 := by
  simp_rw [inner_eq F hF i₀, neg_sq] at h0
  have := vanish _ (fun l => if l = i₀ then Set.Icc (0:ℝ) 1 else Set.Ici (t l)) _
    (fun l => by
      by_cases hl : l = i₀
      · simp [hl]
      · simp only [if_neg hl]; exact Set.Ici_subset_Ici.2 (ht l))
    (J_integrable F hF i₀)
    (fun j l => by
      by_cases hl : l = i₀
      · subst hl; simp only [if_true]; exact integrableOn_const (by simp)
      · simp only [if_neg hl]; exact (integrable_deriv (hF j l).1 (hF j l).2).integrableOn) h0
  have key : ∀ j, ∏ l, (∫ x in (if l = i₀ then Set.Icc (0:ℝ) 1 else Set.Ici (t l)),
      (if l = i₀ then (fun _ => F j i₀ 0) else deriv (F j l)) x) =
      (-1) ^ Fintype.card {l // l ≠ i₀} * ∏ l, F j l (t l) := by
    intro j
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀, Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
    simp only [if_true]
    have : ∀ l : {l // l ≠ i₀}, (∫ x in (if l.1 = i₀ then Set.Icc (0:ℝ) 1 else Set.Ici (t l.1)),
        (if l.1 = i₀ then (fun _ => F j i₀ 0) else deriv (F j l.1)) x) = - F j l.1 (t l.1) := by
      intro l
      simp only [if_neg l.2]
      exact integral_Ici_deriv (hF j l.1).1 (hF j l.1).2 _
    simp_rw [this, Finset.prod_neg, ht0]
    simp
    ring
  simp_rw [key, ← Finset.mul_sum] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (by norm_num))

end Integrals


section Sums

variable {m k : ℕ}

lemma sum4_comm {α β : Type*} (B : Finset α) (C : Finset β) (f : α → α → β → β → ℝ) :
    ∑ d ∈ B, ∑ e ∈ B, ∑ j ∈ C, ∑ j' ∈ C, f d e j j' =
      ∑ j ∈ C, ∑ j' ∈ C, ∑ d ∈ B, ∑ e ∈ B, f d e j j' := by
  have h1 : ∀ d, ∑ e ∈ B, ∑ j ∈ C, ∑ j' ∈ C, f d e j j' =
      ∑ j ∈ C, ∑ j' ∈ C, ∑ e ∈ B, f d e j j' := by
    intro d
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]

lemma S_expand (N W Z : ℕ) (F : Fin m → Fin k → ℝ → ℝ) :
    (∑ d ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
      if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, ((d i).lcm (e i) : ℝ) else 0) =
    ∑ j, ∑ j', (∑ d ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
      ∑ e ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
      if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∏ l, F j' l (log (e l) / log N)) / ∏ i, ((d i).lcm (e i) : ℝ) else 0) := by
  set B := Fintype.piFinset fun _ : Fin k => Icc 1 N
  have hpt : ∀ d e : Fin k → ℕ,
      (if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, ((d i).lcm (e i) : ℝ) else 0) =
      ∑ j, ∑ j', (if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∏ l, F j' l (log (e l) / log N)) / ∏ i, ((d i).lcm (e i) : ℝ) else 0) := by
    intro d e
    split_ifs
    · simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
      rw [Finset.sum_comm]
    · simp
  simp_rw [hpt]
  exact sum4_comm _ _ _


lemma prod_ext {M : Type*} [CommMonoid M] (i₀ : Fin k) (g : Fin k → ℕ → ℕ → M)
    (d e : {l // l ≠ i₀} → ℕ) :
    ∏ l, g l ((fun l => if h : l = i₀ then 1 else d ⟨l, h⟩) l)
      ((fun l => if h : l = i₀ then 1 else e ⟨l, h⟩) l) =
    g i₀ 1 1 * ∏ l : {l // l ≠ i₀}, g l.1 (d l) (e l) := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
  simp only [dif_pos]
  congr 1
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [dif_neg l.2]

lemma reindex (N : ℕ) (hN : 1 ≤ N) (i₀ : Fin k) (f : (Fin k → ℕ) → ℝ) :
    ∑ d ∈ Fintype.piFinset (fun _ : Fin k => Icc 1 N), (if d i₀ = 1 then f d else 0) =
    ∑ d ∈ Fintype.piFinset (fun _ : {l // l ≠ i₀} => Icc 1 N),
      f (fun l => if h : l = i₀ then 1 else d ⟨l, h⟩) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun d l => d l.1) (fun d l => if h : l = i₀ then 1 else d ⟨l, h⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro d hd
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hd ⊢
    intro l
    exact hd.1 l.1
  · intro d hd
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hd ⊢
    refine ⟨fun l => ?_, by simp⟩
    by_cases h : l = i₀
    · simp [h, hN]
    · simp only [dif_neg h]; simpa using hd ⟨l, h⟩
  · intro d hd
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hd
    funext l
    by_cases h : l = i₀
    · simp [h, hd.2]
    · simp [h]
  · intro d _
    funext l
    simp [l.2]
  · intro d hd
    simp only [Finset.mem_filter, Fintype.mem_piFinset] at hd
    congr 1
    funext l
    by_cases h : l = i₀
    · simp [h, hd.2]
    · simp [h]

lemma sum_ite_cond {α : Type*} (p : Prop) [Decidable p] (s : Finset α) (f : α → ℝ) :
    ∑ x ∈ s, (if p then f x else 0) = if p then ∑ x ∈ s, f x else 0 := by
  split_ifs <;> simp

lemma ite_and3 (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] (x : ℝ) :
    (if a ∧ b ∧ c then x else 0) = if a then (if b then (if c then x else 0) else 0) else 0 := by
  by_cases ha : a <;> by_cases hb : b <;> simp [ha, hb]

lemma Sphi_expand (N W Z : ℕ) (hN : 1 ≤ N) (F : Fin m → Fin k → ℝ → ℝ) (i₀ : Fin k) :
    (∑ d ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
      if d i₀ = 1 ∧ e i₀ = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
        (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) =
    ∑ j, ∑ j', F j i₀ 0 * F j' i₀ 0 *
      (∑ d ∈ Fintype.piFinset fun _ : {l // l ≠ i₀} => Icc 1 N,
      ∑ e ∈ Fintype.piFinset fun _ : {l // l ≠ i₀} => Icc 1 N,
      if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
      (∏ i, (μ (d i) : ℝ)) * (∏ l, F j l.1 (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
      ∏ l, F j' l.1 (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) := by
  simp_rw [ite_and3, sum_ite_cond]
  rw [reindex N hN i₀]
  simp_rw [reindex N hN i₀]
  conv_rhs => simp only [Finset.mul_sum]
  rw [← sum4_comm]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun e _ => ?_
  have hsub : ∀ (x : {l // l ≠ i₀} → ℕ) (l : {l // l ≠ i₀}),
      (if h : l.1 = i₀ then 1 else x ⟨l.1, h⟩) = x l := fun x l => by simp [l.2]
  have hQ : ((∀ i j : Fin k, i ≠ j →
      ((if h : i = i₀ then 1 else d ⟨i, h⟩) * (if h : i = i₀ then 1 else e ⟨i, h⟩)).Coprime
      ((if h : j = i₀ then 1 else d ⟨j, h⟩) * (if h : j = i₀ then 1 else e ⟨j, h⟩))) ∧
      (∏ i, (if h : i = i₀ then 1 else d ⟨i, h⟩) * (if h : i = i₀ then 1 else e ⟨i, h⟩)).Coprime
        (W * Z)) ↔
      ((∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z)) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
    simp only [dif_pos, hsub, one_mul]
    refine and_congr ⟨fun h i j hij => ?_, fun h i j hij => ?_⟩ Iff.rfl
    · have := h i.1 j.1 (fun h' => hij (Subtype.ext h'))
      simpa [i.2, j.2] using this
    · by_cases hi : i = i₀
      · simp [hi]
      · by_cases hj : j = i₀
        · simp [hj]
        · have := h ⟨i, hi⟩ ⟨j, hj⟩ (fun h' => hij (congrArg Subtype.val h'))
          simpa [hi, hj] using this
  by_cases hq : (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
      (∏ i, d i * e i).Coprime (W * Z)
  · rw [if_pos (hQ.2 hq)]
    simp only [if_pos hq]
    simp only [Fintype.prod_eq_mul_prod_subtype_ne _ i₀, dif_pos, hsub]
    simp only [ArithmeticFunction.moebius_apply_one, Int.cast_one, one_mul, Nat.cast_one,
      Real.log_one, zero_div, Nat.lcm_one_left, Nat.totient_one]
    simp only [Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
    ring
  · rw [if_neg (fun h => hq (hQ.1 h))]
    simp only [if_neg hq, mul_zero, Finset.sum_const_zero]

end Sums




lemma lower_assemble {m : ℕ} (cc P S : Fin m → Fin m → ℝ) (Bk η2 C η J : ℝ)
    (h : ∀ j j', |cc j j' * (S j j' - P j j' * Bk)| ≤ |cc j j'| * (η2 * Bk))
    (hJ : J = ∑ j, ∑ j', cc j j' * P j j') (hC : ∑ j, ∑ j', |cc j j'| = C - 1)
    (h3 : (C - 1) * η2 ≤ η * J) (hBk : 0 ≤ Bk) :
    (1 - η) * J * Bk ≤ ∑ j, ∑ j', cc j j' * S j j' := by
  have hle : ∑ j, ∑ j', (cc j j' * P j j' * Bk - |cc j j'| * η2 * Bk) ≤
      ∑ j, ∑ j', cc j j' * S j j' :=
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun j' _ => by
      have := neg_le_of_abs_le (h j j')
      nlinarith
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul, ← hJ, hC] at hle
  nlinarith [mul_le_mul_of_nonneg_right h3 hBk]

end Reduction

/-- Banks-Freiberg-Maynard, Lemma 4.4 (after Polymath8b), 1/[d,e] form, for one pair of
product weights `prod_l F l` and `prod_l G l` with support in the simplex `sum t <= 1`. -/
def H1 : Prop :=
∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (F G : ι → ℝ → ℝ),
(∀ l, ContDiff ℝ (⊤ : ℕ∞) (F l) ∧ HasCompactSupport (F l) ∧
  ContDiff ℝ (⊤ : ℕ∞) (G l) ∧ HasCompactSupport (G l)) →
(∀ t : ι → ℝ, (∀ l, 0 ≤ t l) → (∏ l, F l (t l) ≠ 0 ∨ ∏ l, G l (t l) ≠ 0) → ∑ l, t l ≤ 1) →
∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ,
(Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
|(∑ d ∈ Fintype.piFinset fun _ : ι => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ : ι => Icc 1 N,
if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
(∏ i, (μ (d i) : ℝ)) * (∏ l, F l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
∏ l, G l (log (e l) / log N)) / ∏ i, ((d i).lcm (e i) : ℝ) else 0) -
(∏ l, ∫ t in Set.Ici (0:ℝ), deriv (F l) t * deriv (G l) t) *
(W / (φ W * log N)) ^ Fintype.card ι| ≤ η * (W / (φ W * log N)) ^ Fintype.card ι

/-- Banks-Freiberg-Maynard, Lemma 4.4 (after Polymath8b), phi([d,e]) form: the same
asymptotic with the denominators [d,e] replaced by phi([d,e]). -/
def H2 : Prop :=
∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (F G : ι → ℝ → ℝ),
(∀ l, ContDiff ℝ (⊤ : ℕ∞) (F l) ∧ HasCompactSupport (F l) ∧
  ContDiff ℝ (⊤ : ℕ∞) (G l) ∧ HasCompactSupport (G l)) →
(∀ t : ι → ℝ, (∀ l, 0 ≤ t l) → (∏ l, F l (t l) ≠ 0 ∨ ∏ l, G l (t l) ≠ 0) → ∑ l, t l ≤ 1) →
∀ η : ℝ, 0 < η → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Z : ℕ,
(Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
|(∑ d ∈ Fintype.piFinset fun _ : ι => Icc 1 N, ∑ e ∈ Fintype.piFinset fun _ : ι => Icc 1 N,
if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
(∏ i, (μ (d i) : ℝ)) * (∏ l, F l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
∏ l, G l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) -
(∏ l, ∫ t in Set.Ici (0:ℝ), deriv (F l) t * deriv (G l) t) *
(W / (φ W * log N)) ^ Fintype.card ι| ≤ η * (W / (φ W * log N)) ^ Fintype.card ι

open Reduction in
/-- The reduction: BFM Lemma 4.4 in both forms implies `OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1`. -/
theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 c hc k hk δ hδ hδ1 m F hF hsupp ε hε hε1 η hη
  have hF' : ∀ j l, ContDiff ℝ (⊤ : ℕ∞) (F j l) ∧ HasCompactSupport (F j l) :=
    fun j l => ⟨(hF j l).1, (hF j l).2.1⟩
  have hBnn : ∀ (N W : ℕ), 0 ≤ (W : ℝ) / (φ W * log N) := fun N W =>
    div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
  have htnn : ∀ (N : ℕ) (d : Fin k → ℕ) (l : Fin k), 0 ≤ log (d l) / log N := fun N d l =>
    div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
  set I0 : ℝ := ∫ t in Set.univ.pi fun _ => Set.Ici (0:ℝ), (∑ j, ∏ l, deriv (F j l) (t l)) ^ 2
    with hI0def
  set J0 : Fin k → ℝ := fun i₀ => ∫ t in Set.univ.pi fun i => if i = i₀ then Set.Icc (0:ℝ) 1
      else Set.Ici 0, (∫ u in Set.Ici (0:ℝ), ∑ j, ∏ l, deriv (F j l) (Function.update t i₀ u l)) ^ 2
    with hJ0def
  -- upper bound
  have EU : ∀ᶠ N : ℕ in atTop, ∀ Z : ℕ, (Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
      ∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
      (∑ d ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
        ∑ e ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
        if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧ (∏ i, d i * e i).Coprime (W * Z) then
        (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
        ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, ((d i).lcm (e i) : ℝ) else 0)
        ≤ (1 + η) * I0 * (W / (φ W * log N)) ^ k := by
    rcases (integral_nonneg (fun t => sq_nonneg _) : 0 ≤ I0).lt_or_eq with hIpos | hIzero
    · set η1 : ℝ := η * I0 / (m * m + 1) with hη1def
      have hη1 : 0 < η1 := by positivity
      have E1 : ∀ᶠ N : ℕ in atTop, ∀ j j' : Fin m, ∀ Z : ℕ,
          (Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
          ∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
          |(∑ d ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
            ∑ e ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
            if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
              (∏ i, d i * e i).Coprime (W * Z) then
            (∏ i, (μ (d i) : ℝ)) * (∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
            ∏ l, F j' l (log (e l) / log N)) / ∏ i, ((d i).lcm (e i) : ℝ) else 0) -
          (∏ l, ∫ t in Set.Ici (0:ℝ), deriv (F j l) t * deriv (F j' l) t) *
          (W / (φ W * log N)) ^ k| ≤ η1 * (W / (φ W * log N)) ^ k := by
        rw [Filter.eventually_all]; intro j
        rw [Filter.eventually_all]; intro j'
        have := h1 c hc ε hε hε1 (Fin k) (F j) (F j')
          (fun l => ⟨(hF j l).1, (hF j l).2.1, (hF j' l).1, (hF j' l).2.1⟩)
          (fun t ht h => by
            rcases h with h | h
            · exact (hsupp j t ht h).trans (by linarith)
            · exact (hsupp j' t ht h).trans (by linarith)) η1 hη1
        simp only [Fintype.card_fin] at this
        obtain ⟨N0, hN0⟩ := this
        refine Filter.eventually_atTop.2 ⟨N0, fun N hN Z hZ W hW => ?_⟩
        convert hN0 N hN Z hZ W hW
      filter_upwards [E1] with N hN Z hZ W hW
      have hI : I0 = ∑ j, ∑ j', ∏ l, ∫ x in Set.Ici (0:ℝ), deriv (F j l) x * deriv (F j' l) x :=
        I_eq F hF'
      rw [S_expand]
      set Bk := ((W : ℝ) / (φ W * log N)) ^ k with hBk
      have hBk0 : 0 ≤ Bk := pow_nonneg (hBnn N W) k
      have hle := Finset.sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin m))) =>
        Finset.sum_le_sum fun j' (_ : j' ∈ (univ : Finset (Fin m))) =>
        (abs_le.1 (hN j j' Z hZ W hW)).2
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_mul, ← hI] at hle
      have h3 : (m : ℝ) * (m * η1) ≤ η * I0 := by
        rw [hη1def, mul_div_assoc', mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [hIpos, hη]
      nlinarith [mul_le_mul_of_nonneg_right h3 hBk0]
    · filter_upwards with N Z hZ W hW
      rw [show I0 = 0 from hIzero.symm, mul_zero, zero_mul]
      apply le_of_eq
      refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun e _ => ?_
      have hz : ∑ j, ∏ l, F j l (log (d l) / log N) = 0 :=
        I_zero F hF' hIzero.symm _ (htnn N d)
      simp [hz]
  -- lower bound
  have EL : ∀ᶠ N : ℕ in atTop, ∀ i₀ : Fin k, ∀ Z : ℕ,
      (Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
      ∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
      (1 - η) * J0 i₀ * (W / (φ W * log N)) ^ (k - 1) ≤
      ∑ d ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
        ∑ e ∈ Fintype.piFinset fun _ : Fin k => Icc 1 N,
        if d i₀ = 1 ∧ e i₀ = 1 ∧ (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
          (∏ i, d i * e i).Coprime (W * Z) then
        (∏ i, (μ (d i) : ℝ)) * (∑ j, ∏ l, F j l (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
        ∑ j, ∏ l, F j l (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0 := by
    rw [Filter.eventually_all]; intro i₀
    rcases (integral_nonneg (fun t => sq_nonneg _) : 0 ≤ J0 i₀).lt_or_eq with hJpos | hJzero
    · set C : ℝ := ∑ j, ∑ j', |F j i₀ 0 * F j' i₀ 0| + 1 with hCdef
      have hC1 : 1 ≤ C := by
        rw [hCdef]
        have : 0 ≤ ∑ j, ∑ j', |F j i₀ 0 * F j' i₀ 0| :=
          Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun j' _ => abs_nonneg _
        linarith
      set η2 : ℝ := η * J0 i₀ / C with hη2def
      have hη2 : 0 < η2 := by positivity
      have hcard : Fintype.card {l // l ≠ i₀} = k - 1 := by simp
      have E2 : ∀ᶠ N : ℕ in atTop, ∀ j j' : Fin m, ∀ Z : ℕ,
          (Z = 1 ∨ (Z.Prime ∧ c * log (log (N:ℝ)) ≤ (Z:ℝ))) →
          ∀ W : ℕ, W = ∏ p ∈ (range (⌊ε * log N⌋₊ + 1)).filter (fun p => p.Prime ∧ p ≠ Z), p →
          |F j i₀ 0 * F j' i₀ 0 *
            ((∑ d ∈ Fintype.piFinset fun _ : {l // l ≠ i₀} => Icc 1 N,
            ∑ e ∈ Fintype.piFinset fun _ : {l // l ≠ i₀} => Icc 1 N,
            if (∀ i j, i ≠ j → (d i * e i).Coprime (d j * e j)) ∧
              (∏ i, d i * e i).Coprime (W * Z) then
            (∏ i, (μ (d i) : ℝ)) * (∏ l, F j l.1 (log (d l) / log N)) * ((∏ i, (μ (e i) : ℝ)) *
            ∏ l, F j' l.1 (log (e l) / log N)) / ∏ i, (φ ((d i).lcm (e i)) : ℝ) else 0) -
          (∏ l : {l // l ≠ i₀}, ∫ t in Set.Ici (0:ℝ), deriv (F j l.1) t * deriv (F j' l.1) t) *
          (W / (φ W * log N)) ^ (k - 1))| ≤
          |F j i₀ 0 * F j' i₀ 0| * (η2 * (W / (φ W * log N)) ^ (k - 1)) := by
        rw [Filter.eventually_all]; intro j
        rw [Filter.eventually_all]; intro j'
        by_cases hcc : F j i₀ 0 ≠ 0 ∧ F j' i₀ 0 ≠ 0
        · have hsub : ∀ (t : {l // l ≠ i₀} → ℝ) (j'' : Fin m), (∀ l, 0 ≤ t l) →
              F j'' i₀ 0 ≠ 0 → ∏ l : {l // l ≠ i₀}, F j'' l.1 (t l) ≠ 0 → ∑ l, t l ≤ 1 := by
            intro t j'' ht hc0 hp
            set t' : Fin k → ℝ := fun l => if h : l = i₀ then 0 else t ⟨l, h⟩ with ht'
            have hsub' : ∀ l : {l // l ≠ i₀}, t' l.1 = t l := fun l => by simp [ht', l.2]
            have ht'0 : ∀ l, 0 ≤ t' l := fun l => by
              by_cases h : l = i₀
              · simp [ht', h]
              · simp only [ht', dif_neg h]; exact ht _
            have hprod : ∏ l, F j'' l (t' l) ≠ 0 := by
              rw [Fintype.prod_eq_mul_prod_subtype_ne _ i₀]
              simp only [hsub']
              have : t' i₀ = 0 := by simp [ht']
              rw [this]
              exact mul_ne_zero hc0 hp
            have := hsupp j'' t' ht'0 hprod
            rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀] at this
            simp only [hsub'] at this
            have : t' i₀ = 0 := by simp [ht']
            linarith
          have := h2 c hc ε hε hε1 {l // l ≠ i₀} (fun l => F j l.1) (fun l => F j' l.1)
            (fun l => ⟨(hF j l.1).1, (hF j l.1).2.1, (hF j' l.1).1, (hF j' l.1).2.1⟩)
            (fun t ht h => by
              rcases h with h | h
              · exact hsub t j ht hcc.1 h
              · exact hsub t j' ht hcc.2 h) η2 hη2
          rw [hcard] at this
          filter_upwards [Filter.eventually_atTop.2 this] with N hN Z hZ W hW
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hN Z hZ W hW) (abs_nonneg _)
        · have h0 : F j i₀ 0 * F j' i₀ 0 = 0 := by
            rw [not_and_or, not_not, not_not] at hcc
            rcases hcc with h | h <;> simp [h]
          filter_upwards with N Z hZ W hW
          simp [h0]
      filter_upwards [E2, eventually_ge_atTop 1] with N hN hN1 Z hZ W hW
      have hJ : J0 i₀ = ∑ j, ∑ j', F j i₀ 0 * F j' i₀ 0 *
          ∏ l : {l // l ≠ i₀}, ∫ x in Set.Ici (0:ℝ), deriv (F j l.1) x * deriv (F j' l.1) x :=
        J_eq F hF' i₀
      rw [Sphi_expand N W Z hN1 F i₀]
      have hsumabs : ∑ j, ∑ j', |F j i₀ 0 * F j' i₀ 0| = C - 1 := by rw [hCdef]; ring
      have h3 : (C - 1) * η2 ≤ η * J0 i₀ := by
        rw [hη2def, mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith [hJpos, hη]
      exact lower_assemble _ _ _ _ _ _ _ _ (fun j j' => hN j j' Z hZ W hW) hJ hsumabs h3
        (pow_nonneg (hBnn N W) _)
    · filter_upwards [eventually_ge_atTop 1] with N hN1 Z hZ W hW
      rw [show J0 i₀ = 0 from hJzero.symm, mul_zero, zero_mul]
      refine Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ => ?_
      split_ifs with h
      · have hz : ∑ j, ∏ l, F j l (log (d l) / log N) = 0 :=
          J_zero F hF' i₀ hJzero.symm _ (htnn N d) (by rw [h.1]; simp)
        simp [hz]
      · exact le_refl 0
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (EU.and EL)
  refine ⟨N₀, fun N hN Z hZ W hW I hI J hJ => ?_⟩
  obtain ⟨hu, hl⟩ := hN₀ N hN
  subst hI
  refine ⟨hu Z hZ W hW, fun i₀ => ?_⟩
  rw [hJ i₀]
  exact hl i₀ Z hZ W hW


end OMA.R_Erdos5_erdos_5_variants_pintz_R2_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
