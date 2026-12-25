import OMAReductions.R_mo_403116_R3

-- Step mo-403116.R3.H2: hypothesis H2 of reduction mo-403116.R3
-- Credit: @evowizz
-- H2 := ∀ (G : Type) [Group G] [Finite G],     let A := Rep.trivial (ZMod 2) G (ZMod 2)     ∀ (C : ChainComplex (Rep.{0} (ZMod 2) G) ℕ) (a : C.X 0 ⟶ A)       (h : C.d 1 0 ≫ a = 0), Epi a → (ShortComplex.mk (C.d 1 0) a h).Exact →       (∀ i ≤ 6, Projective (C.X i)) → (∀ i < 5, C.ExactAt (i+1)) →       ∃ (P : ProjectiveResolution A) (e : ∀ i, P.complex.X i ⟶ C.X i),         (∀ i ≤ 6, IsIso (e i)) ∧         ∀ i < 6, P.complex.d (i+1) i ≫ e i = e (i+1) ≫ C.d (i+1) i

open CategoryTheory CategoryTheory.Limits CategoryTheory.Projective

namespace MO403116H2

private noncomputable def syzStep {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] [EnoughProjectives 𝒞]
    (p : Σ (A B : 𝒞), B ⟶ A) : Σ (A B : 𝒞), B ⟶ A :=
  ⟨p.2.1, Projective.syzygies p.2.2, Projective.d p.2.2⟩

private noncomputable def syzSeq {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] [EnoughProjectives 𝒞]
    {A B : 𝒞} (f : B ⟶ A) : ℕ → Σ (X Y : 𝒞), Y ⟶ X
  | 0 => ⟨A, B, f⟩
  | k + 1 => syzStep (syzSeq f k)

private lemma syzSeq_fst_succ {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] [EnoughProjectives 𝒞]
    {A B : 𝒞} (f : B ⟶ A) (k : ℕ) :
    (syzSeq f (k + 1)).1 = (syzSeq f k).2.1 := rfl

private lemma d_comp_self {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] [EnoughProjectives 𝒞]
    {A B : 𝒞} (f : B ⟶ A) : Projective.d f ≫ f = 0 :=
  (Category.assoc (show Projective.syzygies f ⟶ kernel f from Projective.π (kernel f))
    (kernel.ι f) f).trans (by rw [kernel.condition, Limits.comp_zero])

private lemma syzSeq_comp_zero {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] [EnoughProjectives 𝒞]
    {A B : 𝒞} (f : B ⟶ A) (k : ℕ) :
    (syzSeq f (k + 1)).2.2 ≫ (syzSeq f k).2.2 = 0 :=
  d_comp_self (syzSeq f k).2.2

private lemma syzSeq_projective {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] [EnoughProjectives 𝒞]
    {A B : 𝒞} (f : B ⟶ A) (k : ℕ) :
    Projective (syzSeq f (k + 1)).2.1 := by
  simp only [syzSeq, syzStep]
  exact Projective.projective_over _

private lemma syzSeq_exact {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] [EnoughProjectives 𝒞]
    {A B : 𝒞} (f : B ⟶ A) (k : ℕ) :
    (ShortComplex.mk (syzSeq f (k + 1)).2.2 (syzSeq f k).2.2 (syzSeq_comp_zero f k)).Exact := by
  simp only [syzSeq, syzStep]
  exact exact_d_f (syzSeq f k).2.2

private noncomputable def extObj {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] [EnoughProjectives 𝒞]
    (C : ChainComplex 𝒞 ℕ) : ℕ → 𝒞
  | 0 => C.X 0
  | 1 => C.X 1
  | 2 => C.X 2
  | 3 => C.X 3
  | 4 => C.X 4
  | 5 => C.X 5
  | 6 => C.X 6
  | k + 7 => (syzSeq (C.d 6 5) (k + 1)).2.1

private noncomputable def extDiff {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] [EnoughProjectives 𝒞]
    (C : ChainComplex 𝒞 ℕ) : ∀ n : ℕ, extObj C (n + 1) ⟶ extObj C n
  | 0 => C.d 1 0
  | 1 => C.d 2 1
  | 2 => C.d 3 2
  | 3 => C.d 4 3
  | 4 => C.d 5 4
  | 5 => C.d 6 5
  | 6 => (syzSeq (C.d 6 5) 1).2.2
  | k + 7 => (syzSeq (C.d 6 5) (k + 2)).2.2

private lemma extDiff_comp {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] [EnoughProjectives 𝒞]
    (C : ChainComplex 𝒞 ℕ) : ∀ n : ℕ, extDiff C (n + 1) ≫ extDiff C n = 0
  | 0 => C.d_comp_d 2 1 0
  | 1 => C.d_comp_d 3 2 1
  | 2 => C.d_comp_d 4 3 2
  | 3 => C.d_comp_d 5 4 3
  | 4 => C.d_comp_d 6 5 4
  | 5 => syzSeq_comp_zero (C.d 6 5) 0
  | 6 => syzSeq_comp_zero (C.d 6 5) 1
  | k + 7 => syzSeq_comp_zero (C.d 6 5) (k + 2)

private noncomputable def extComplex {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] [EnoughProjectives 𝒞]
    (C : ChainComplex 𝒞 ℕ) : ChainComplex 𝒞 ℕ :=
  ChainComplex.of (extObj C) (extDiff C) (extDiff_comp C)

private lemma extComplex_d {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] [EnoughProjectives 𝒞]
    {C : ChainComplex 𝒞 ℕ} (n : ℕ) :
    (extComplex C).d (n + 1) n = extDiff C n :=
  ChainComplex.of_d (extObj C) (extDiff C) n

private lemma extComplex_exactAt_succ {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] [EnoughProjectives 𝒞]
    (C : ChainComplex 𝒞 ℕ) (hC : ∀ i < 5, C.ExactAt (i + 1)) (n : ℕ) :
    (extComplex C).ExactAt (n + 1) := by
  rw [HomologicalComplex.exactAt_iff' _ (n + 1 + 1) (n + 1) n (by simp) (by simp)]
  have hmk : (extComplex C).sc' (n + 1 + 1) (n + 1) n ≅
      ShortComplex.mk (extDiff C (n + 1)) (extDiff C n) (extDiff_comp C n) :=
    ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by
        dsimp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
        rw [extComplex_d (n + 1)]
        exact (Category.id_comp _).trans (Category.comp_id _).symm)
      (by
        dsimp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
        rw [extComplex_d n]
        exact (Category.id_comp _).trans (Category.comp_id _).symm)
  refine (ShortComplex.exact_iff_of_iso hmk).mpr ?_
  match n with
  | 0 => exact (HomologicalComplex.exactAt_iff' C 2 1 0 (by simp) (by simp)).mp (hC 0 (by omega))
  | 1 => exact (HomologicalComplex.exactAt_iff' C 3 2 1 (by simp) (by simp)).mp (hC 1 (by omega))
  | 2 => exact (HomologicalComplex.exactAt_iff' C 4 3 2 (by simp) (by simp)).mp (hC 2 (by omega))
  | 3 => exact (HomologicalComplex.exactAt_iff' C 5 4 3 (by simp) (by simp)).mp (hC 3 (by omega))
  | 4 => exact (HomologicalComplex.exactAt_iff' C 6 5 4 (by simp) (by simp)).mp (hC 4 (by omega))
  | 5 => exact syzSeq_exact (C.d 6 5) 0
  | 6 => exact syzSeq_exact (C.d 6 5) 1
  | k + 7 => exact syzSeq_exact (C.d 6 5) (k + 2)

private noncomputable def extResolution {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] [EnoughProjectives 𝒞]
    {A : 𝒞} (C : ChainComplex 𝒞 ℕ) (a : C.X 0 ⟶ A) (h : C.d 1 0 ≫ a = 0)
    (hepi : Epi a) (hex0 : (ShortComplex.mk (C.d 1 0) a h).Exact)
    (hproj : ∀ i ≤ 6, Projective (C.X i)) (hC : ∀ i < 5, C.ExactAt (i + 1)) :
    ProjectiveResolution A where
  complex := extComplex C
  projective n := match n with
    | 0 => hproj 0 (by omega)
    | 1 => hproj 1 (by omega)
    | 2 => hproj 2 (by omega)
    | 3 => hproj 3 (by omega)
    | 4 => hproj 4 (by omega)
    | 5 => hproj 5 (by omega)
    | 6 => hproj 6 (by omega)
    | k + 7 => syzSeq_projective (C.d 6 5) k
  π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨show (extComplex C).X 0 ⟶ A from a, by
    change (extComplex C).d 1 0 ≫ a = 0
    rw [extComplex_d 0]
    exact h⟩
  quasiIso := ⟨fun n => by
    cases n with
    | zero =>
      rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
      · refine (ShortComplex.exact_and_epi_g_iff_of_iso ?_).2 ⟨hex0, hepi⟩
        refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
        · dsimp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
          rw [extComplex_d 0]
          exact (Category.id_comp _).trans (Category.comp_id _).symm
        · dsimp [HomologicalComplex.sc', HomologicalComplex.shortComplexFunctor']
          exact (Category.id_comp (show (extComplex C).X 0 ⟶ A from a)).trans
            ((Category.comp_id (show (extComplex C).X 0 ⟶ A from a)).symm.trans (by
              congr 1; exact (ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _).symm))
      all_goals rfl
    | succ n =>
      rw [quasiIsoAt_iff_exactAt']
      · exact extComplex_exactAt_succ C hC n
      · exact ChainComplex.exactAt_succ_single_obj _ _⟩

private noncomputable def extMap {𝒞 : Type*} [Category 𝒞] [Abelian 𝒞] [EnoughProjectives 𝒞]
    (C : ChainComplex 𝒞 ℕ) : ∀ i : ℕ, (extComplex C).X i ⟶ C.X i
  | 0 => 𝟙 (C.X 0)
  | 1 => 𝟙 (C.X 1)
  | 2 => 𝟙 (C.X 2)
  | 3 => 𝟙 (C.X 3)
  | 4 => 𝟙 (C.X 4)
  | 5 => 𝟙 (C.X 5)
  | 6 => 𝟙 (C.X 6)
  | _ + 7 => 0

end MO403116H2

theorem OMA.solution : OMA.R_mo_403116_R3.H2 := by
  intro G _ _ A C a h hepi hex0 hproj hC
  refine ⟨MO403116H2.extResolution C a h hepi hex0 hproj hC, MO403116H2.extMap C, ?_, ?_⟩
  · intro i hi
    match i with
    | 0 => change IsIso (𝟙 (C.X 0)); exact IsIso.id _
    | 1 => change IsIso (𝟙 (C.X 1)); exact IsIso.id _
    | 2 => change IsIso (𝟙 (C.X 2)); exact IsIso.id _
    | 3 => change IsIso (𝟙 (C.X 3)); exact IsIso.id _
    | 4 => change IsIso (𝟙 (C.X 4)); exact IsIso.id _
    | 5 => change IsIso (𝟙 (C.X 5)); exact IsIso.id _
    | 6 => change IsIso (𝟙 (C.X 6)); exact IsIso.id _
  · intro i hi
    match i with
    | 0 => change (MO403116H2.extComplex C).d 1 0 ≫ 𝟙 (C.X 0) = 𝟙 (C.X 1) ≫ C.d 1 0; rw [MO403116H2.extComplex_d 0]; exact (Category.comp_id _).trans (Category.id_comp _).symm
    | 1 => change (MO403116H2.extComplex C).d 2 1 ≫ 𝟙 (C.X 1) = 𝟙 (C.X 2) ≫ C.d 2 1; rw [MO403116H2.extComplex_d 1]; exact (Category.comp_id _).trans (Category.id_comp _).symm
    | 2 => change (MO403116H2.extComplex C).d 3 2 ≫ 𝟙 (C.X 2) = 𝟙 (C.X 3) ≫ C.d 3 2; rw [MO403116H2.extComplex_d 2]; exact (Category.comp_id _).trans (Category.id_comp _).symm
    | 3 => change (MO403116H2.extComplex C).d 4 3 ≫ 𝟙 (C.X 3) = 𝟙 (C.X 4) ≫ C.d 4 3; rw [MO403116H2.extComplex_d 3]; exact (Category.comp_id _).trans (Category.id_comp _).symm
    | 4 => change (MO403116H2.extComplex C).d 5 4 ≫ 𝟙 (C.X 4) = 𝟙 (C.X 5) ≫ C.d 5 4; rw [MO403116H2.extComplex_d 4]; exact (Category.comp_id _).trans (Category.id_comp _).symm
    | 5 => change (MO403116H2.extComplex C).d 6 5 ≫ 𝟙 (C.X 5) = 𝟙 (C.X 6) ≫ C.d 6 5; rw [MO403116H2.extComplex_d 5]; exact (Category.comp_id _).trans (Category.id_comp _).symm
