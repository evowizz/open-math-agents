import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H2_R1

-- Step Erdos1182.erdos_1182.variants.small_values.R3.H2.R1.H2.R1.H3: hypothesis H3 of reduction Erdos1182.erdos_1182.variants.small_values.R3.H2_R1_H2_R1
-- Credit: @evowizz
-- H3 := Erdos1182.f 8 ≤ 20

private def h1Col (v : Fin 15) : Fin 5 := ⟨v.val / 3, by omega⟩

private def h1AdjB (u v : Fin 15) : Bool :=
  h1Col v == h1Col u + 1 || h1Col u == h1Col v + 1

private lemma fin5_ne_add_one (a : Fin 5) : a ≠ a + 1 := by decide +revert
private lemma fin5_ne_add_two (a : Fin 5) : a ≠ a + 1 + 1 := by decide +revert
private lemma fin5_adj_ne {a b : Fin 5} (h : b = a + 1 ∨ a = b + 1) : a ≠ b := by
  rcases h with rfl | rfl
  · exact fin5_ne_add_one a
  · exact (fin5_ne_add_one b).symm
private lemma fin5_nonadj_14 (i : Fin 5) :
    i + 1 ≠ i + 4 ∧ i + 4 ≠ i + 1 + 1 ∧ i + 1 ≠ i + 4 + 1 := by decide +revert
private lemma fin5_cases_233 (i : Fin 5) :
    (i + 2 = (i + 1) + 1 ∧ i + 4 ≠ i + 1 ∧ i + 4 ≠ i + 2) ∧
    (i + 4 = (i + 3) + 1 ∧ i + 1 ≠ i + 4 ∧ i + 1 ≠ i + 3) := by decide +revert

private def H1 : SimpleGraph (Fin 15) where
  Adj u v := h1AdjB u v = true
  symm := ⟨fun u v h => by
    change (h1Col v == h1Col u + 1 || h1Col u == h1Col v + 1) = true at h
    change (h1Col u == h1Col v + 1 || h1Col v == h1Col u + 1) = true
    simp only [Bool.or_eq_true, beq_iff_eq] at h ⊢
    exact h.symm⟩
  loopless := ⟨fun u h => by
    change (h1Col u == h1Col u + 1 || h1Col u == h1Col u + 1) = true at h
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact fin5_ne_add_one (h1Col u) h
    · exact fin5_ne_add_one (h1Col u) h⟩

private lemma H1_adj (u v : Fin 15) : H1.Adj u v ↔ h1AdjB u v = true := Iff.rfl

private lemma H1_triangle_free (x y z : Fin 15)
    (hxy : H1.Adj x y) (hyz : H1.Adj y z) (hxz : H1.Adj x z) : False := by
  have hc : ∀ a b c : Fin 5,
      (b == a + 1 || a == b + 1) = true →
      (c == b + 1 || b == c + 1) = true →
      (c == a + 1 || a == c + 1) = true → False := by decide
  exact hc (h1Col x) (h1Col y) (h1Col z) hxy hyz hxz

private lemma h1Col_fiber_card (i : Fin 5) :
    (Finset.univ.filter (fun v : Fin 15 => h1Col v = i)).card = 3 := by
  decide +revert

private def clebschStep (d : BitVec 4) : Bool :=
  d == 1 || d == 2 || d == 4 || d == 8 || d == 15

private def clebschAdjB (x y : BitVec 4) : Bool :=
  clebschStep (x ^^^ y)

private def H2 : SimpleGraph (Fin 15) where
  Adj u v := clebschAdjB (BitVec.ofNat 4 u.val) (BitVec.ofNat 4 v.val) = true
  symm := ⟨fun u v h => by
    simpa [clebschAdjB, BitVec.xor_comm] using h⟩
  loopless := ⟨fun u h => by
    have hz : clebschStep (0#4) = false := by decide
    simp only [clebschAdjB, BitVec.xor_self] at h
    rw [hz] at h
    cases h⟩

private lemma H2_adj (u v : Fin 15) :
    H2.Adj u v ↔ clebschAdjB (BitVec.ofNat 4 u.val) (BitVec.ofNat 4 v.val) = true := Iff.rfl

private lemma H2_triangle_free (x y z : Fin 15)
    (hxy : H2.Adj x y) (hyz : H2.Adj y z) (hxz : H2.Adj x z) : False := by
  have hstep : ∀ a b : BitVec 4,
      clebschStep a = true → clebschStep b = true → clebschStep (a ^^^ b) = true → False := by
    decide
  let vx := BitVec.ofNat 4 x.val
  let vy := BitVec.ofNat 4 y.val
  let vz := BitVec.ofNat 4 z.val
  have hxor : (vx ^^^ vy) ^^^ (vy ^^^ vz) = vx ^^^ vz := by
    rw [BitVec.xor_assoc, ← BitVec.xor_assoc vy vy vz, BitVec.xor_self, BitVec.zero_xor]
  have hxy' : clebschStep (vx ^^^ vy) = true := (H2_adj x y).mp hxy
  have hyz' : clebschStep (vy ^^^ vz) = true := (H2_adj y z).mp hyz
  have hxz' : clebschStep (vx ^^^ vz) = true := (H2_adj x z).mp hxz
  exact hstep (vx ^^^ vy) (vy ^^^ vz) hxy' hyz' (by rw [hxor]; exact hxz')

private lemma clebsch_no_K6_bv (v : Fin 6 → BitVec 4)
    (hinj : Function.Injective v)
    (hnadj : ∀ i j : Fin 6, i ≠ j → clebschAdjB (v i) (v j) = false) : False := by
  -- Translate by v 0 so the remaining 5 vertices lie in Petersen P = {d | d != 0 ∧ ¬clebschStep d}.
  let w : Fin 5 → BitVec 4 := fun i => v i.succ ^^^ v 0
  have hw_inj : Function.Injective w := by
    intro i j hij
    have : v i.succ = v j.succ := by
      have h' := congrArg (fun t => t ^^^ v 0) hij
      simpa [w, BitVec.xor_assoc] using h'
    exact Fin.succ_injective _ (hinj this)
  have hw_mem : ∀ i : Fin 5, w i ≠ 0 ∧ clebschStep (w i) = false := by
    intro i
    constructor
    · intro hz
      have h' := congrArg (fun t => t ^^^ v 0) hz
      simp [w] at h'
      exact absurd (hinj h') (Fin.succ_ne_zero i)
    · simpa [w, clebschAdjB, BitVec.xor_comm] using hnadj i.succ 0 (Fin.succ_ne_zero i)
  have hw_nadj : ∀ i j : Fin 5, i ≠ j → clebschAdjB (w i) (w j) = false := by
    intro i j hij
    have hxor : w i ^^^ w j = v i.succ ^^^ v j.succ := by
      dsimp only [w]
      rw [BitVec.xor_assoc, BitVec.xor_comm (v 0) (v j.succ ^^^ v 0),
        BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
    rw [clebschAdjB, hxor]
    exact hnadj i.succ j.succ (fun h => hij (Fin.succ_injective _ h))
  -- Partition P into two 5-cycles: (3,7,5,10,11) and (6,9,13,12,14).
  -- Map each element of P to (cycle, position in Fin 5) so adjacent positions are adjacent in Clebsch.
  let cIdx : BitVec 4 → Fin 2 := fun d =>
    if d == 3 || d == 7 || d == 5 || d == 10 || d == 11 then 0 else 1
  let cPos : BitVec 4 → Fin 5 := fun d =>
    if d == 3 || d == 6 then 0
    else if d == 7 || d == 9 then 1
    else if d == 5 || d == 13 then 2
    else if d == 10 || d == 12 then 3
    else 4
  have hcover : ∀ a b : BitVec 4,
      a ≠ 0 → clebschStep a = false →
      b ≠ 0 → clebschStep b = false →
      a ≠ b → cIdx a = cIdx b →
      (cPos b = cPos a + 1 ∨ cPos a = cPos b + 1) →
      clebschAdjB a b = true := by
    decide
  have hbij : ∀ a b : BitVec 4,
      a ≠ 0 → clebschStep a = false →
      b ≠ 0 → clebschStep b = false →
      cIdx a = cIdx b → cPos a = cPos b → a = b := by
    decide
  have hc5_pts : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
      (y = x + 1 ∨ x = y + 1) ∨ (z = x + 1 ∨ x = z + 1) ∨ (z = y + 1 ∨ y = z + 1) := by
    have hiff : ∀ a b : Fin 5, (b = a + 1 ∨ a = b + 1) ↔
        (a.val + 1) % 5 = b.val ∨ (b.val + 1) % 5 = a.val := by decide
    intro x y z hxy hxz hyz
    rw [hiff, hiff, hiff]
    have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
    have h1 : x.val ≠ y.val := fun h => hxy (Fin.ext h)
    have h2 : x.val ≠ z.val := fun h => hxz (Fin.ext h)
    have h3 : y.val ≠ z.val := fun h => hyz (Fin.ext h)
    omega
  -- By pigeonhole on Fin 5 → Fin 2, some cycle contains at least 3 elements of w.
  let c : Fin 5 → Fin 2 := fun i => cIdx (w i)
  have hpig : ∃ k : Fin 2, ∃ a b d : Fin 5,
      a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ c a = k ∧ c b = k ∧ c d = k := by
    have hsum : (Finset.univ.filter (fun i : Fin 5 => c i = 0)).card +
        (Finset.univ.filter (fun i : Fin 5 => c i = 1)).card = 5 := by
      have hdisj : Disjoint (Finset.univ.filter (fun i : Fin 5 => c i = 0))
          (Finset.univ.filter (fun i : Fin 5 => c i = 1)) := by
        rw [Finset.disjoint_filter]
        intro i _ h0 h1
        rw [h0] at h1
        exact absurd h1 (by decide)
      rw [← Finset.card_union_of_disjoint hdisj]
      have hun : Finset.univ.filter (fun i : Fin 5 => c i = 0) ∪
          Finset.univ.filter (fun i : Fin 5 => c i = 1) = Finset.univ := by
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        match c i with
        | ⟨0, _⟩ => left; rfl
        | ⟨1, _⟩ => right; rfl
      rw [hun, Finset.card_fin]
    have hex : ∃ k : Fin 2, 3 ≤ (Finset.univ.filter (fun i : Fin 5 => c i = k)).card := by
      by_contra h
      push Not at h
      have h0 := h 0
      have h1 := h 1
      omega
    rcases hex with ⟨k, hk⟩
    have h2 : 2 < (Finset.univ.filter (fun i : Fin 5 => c i = k)).card := by omega
    rcases Finset.two_lt_card.mp h2 with ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hd
    exact ⟨k, a, b, d, hab, had, hbd, ha, hb, hd⟩
  rcases hpig with ⟨k, a, b, d, hab, had, hbd, ha, hb, hd⟩
  let pick : Fin 3 → Fin 5 := ![a, b, d]
  have hpick_inj : Function.Injective pick := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [pick] at hij ⊢
    all_goals
      first
      | exact absurd hij hab
      | exact absurd hij had
      | exact absurd hij hbd
      | exact absurd hij.symm hab
      | exact absurd hij.symm had
      | exact absurd hij.symm hbd
  have hpos_inj : Function.Injective (fun t : Fin 3 => cPos (w (pick t))) := by
    intro i j hij
    have hc_eq : cIdx (w (pick i)) = cIdx (w (pick j)) := by
      have hi : c (pick i) = k := by fin_cases i <;> assumption
      have hj : c (pick j) = k := by fin_cases j <;> assumption
      exact hi.trans hj.symm
    have hweq := hbij (w (pick i)) (w (pick j))
      (hw_mem (pick i)).1 (hw_mem (pick i)).2
      (hw_mem (pick j)).1 (hw_mem (pick j)).2 hc_eq hij
    exact hpick_inj (hw_inj hweq)
  have hstep_ex : ∃ i j : Fin 3,
      cPos (w (pick j)) = cPos (w (pick i)) + 1 ∨ cPos (w (pick i)) = cPos (w (pick j)) + 1 := by
    rcases hc5_pts (cPos (w (pick 0))) (cPos (w (pick 1))) (cPos (w (pick 2)))
      (fun h => absurd (hpos_inj h) (by decide))
      (fun h => absurd (hpos_inj h) (by decide))
      (fun h => absurd (hpos_inj h) (by decide)) with h | h | h
    · exact ⟨0, 1, h⟩
    · exact ⟨0, 2, h⟩
    · exact ⟨1, 2, h⟩
  rcases hstep_ex with ⟨i, j, hstep⟩
  have hij : pick i ≠ pick j := by
    intro heq
    have := hpick_inj heq
    subst this
    rcases hstep with h | h
    · exact fin5_ne_add_one _ h
    · exact fin5_ne_add_one _ h
  have hc_eq : cIdx (w (pick i)) = cIdx (w (pick j)) := by
    have hi : c (pick i) = k := by fin_cases i <;> assumption
    have hj : c (pick j) = k := by fin_cases j <;> assumption
    exact hi.trans hj.symm
  have hadj := hcover (w (pick i)) (w (pick j))
    (hw_mem (pick i)).1 (hw_mem (pick i)).2
    (hw_mem (pick j)).1 (hw_mem (pick j)).2
    (fun h => hij (hw_inj h)) hc_eq hstep
  rw [hw_nadj (pick i) (pick j) hij] at hadj
  cases hadj

private lemma clebsch_no_K6_minus_e (v : Fin 6 → BitVec 4)
    (hinj : Function.Injective v)
    (hnadj : ∀ i j : Fin 6, i ≠ j →
      ¬((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)) →
      clebschAdjB (v i) (v j) = false) : False := by
  by_cases h01 : clebschAdjB (v 0) (v 1) = false
  · refine clebsch_no_K6_bv v hinj ?_
    intro i j hij
    by_cases hp : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)
    · rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h01
      · simpa [clebschAdjB, BitVec.xor_comm] using h01
    · exact hnadj i j hij hp
  · have h01t : clebschAdjB (v 0) (v 1) = true := by
      cases hc : clebschAdjB (v 0) (v 1) <;> simp_all
    let d : BitVec 4 := v 1 ^^^ v 0
    have hd : clebschStep d = true := by
      simpa [d, clebschAdjB, BitVec.xor_comm] using h01t
    let w : Fin 4 → BitVec 4 := fun t => v ⟨t.val + 2, by omega⟩ ^^^ v 0
    have hw_inj : Function.Injective w := by
      intro i j hij
      have h' := congrArg (fun x => x ^^^ v 0) hij
      simp [w] at h'
      have heq := hinj h'
      exact Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
    have hw_cn : ∀ t : Fin 4,
        w t ≠ 0 ∧ w t ≠ d ∧ clebschStep (w t) = false ∧ clebschStep (d ^^^ w t) = false := by
      intro t
      let idx : Fin 6 := ⟨t.val + 2, by omega⟩
      have hidx0 : idx ≠ 0 := by intro h; have := congrArg Fin.val h; simp [idx] at this
      have hidx1 : idx ≠ 1 := by intro h; have := congrArg Fin.val h; simp [idx] at this
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro hz
        have h' := congrArg (fun x => x ^^^ v 0) hz
        simp [w] at h'
        exact hidx0 (hinj h')
      · intro heq
        have h' := congrArg (fun x => x ^^^ v 0) heq
        simp [w, d] at h'
        exact hidx1 (hinj h')
      · have h := hnadj idx 0 hidx0 (by simp [hidx0, hidx1])
        simpa [w, idx, clebschAdjB] using h
      · have hxor : d ^^^ w t = v 1 ^^^ v idx := by
          dsimp only [d, w]
          rw [BitVec.xor_assoc, BitVec.xor_comm (v 0) (v idx ^^^ v 0),
            BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
        have h := hnadj 1 idx hidx1.symm (by simp [hidx0, hidx1])
        rw [hxor]
        exact h
    have hw_nadj : ∀ i j : Fin 4, i ≠ j → clebschAdjB (w i) (w j) = false := by
      intro i j hij
      let ii : Fin 6 := ⟨i.val + 2, by omega⟩
      let jj : Fin 6 := ⟨j.val + 2, by omega⟩
      have hiij : ii ≠ jj := by
        intro h; exact hij (Fin.ext (by have := congrArg Fin.val h; simp [ii, jj] at this; omega))
      have hxor : w i ^^^ w j = v ii ^^^ v jj := by
        dsimp only [w]
        rw [BitVec.xor_assoc, BitVec.xor_comm (v 0) (v jj ^^^ v 0),
          BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
      have h := hnadj ii jj hiij (by
        rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> [have := congrArg Fin.val h1; have := congrArg Fin.val h2] <;>
          simp [ii, jj] at this)
      rw [clebschAdjB, hxor]
      exact h
    -- The 6 common non-neighbors of 0 and d pair up into 3 disjoint edges {a, a ^^^ d}:
    -- color each by a representative min(a, a ^^^ d).
    have hmatch : ∀ (y : BitVec 4), clebschStep y = true →
        ∀ (a b c e : BitVec 4),
          a ≠ 0 → a ≠ y → clebschStep a = false → clebschStep (y ^^^ a) = false →
          b ≠ 0 → b ≠ y → clebschStep b = false → clebschStep (y ^^^ b) = false →
          c ≠ 0 → c ≠ y → clebschStep c = false → clebschStep (y ^^^ c) = false →
          e ≠ 0 → e ≠ y → clebschStep e = false → clebschStep (y ^^^ e) = false →
          a ≠ b → a ≠ c → a ≠ e → b ≠ c → b ≠ e → c ≠ e →
          clebschAdjB a b = true ∨ clebschAdjB a c = true ∨ clebschAdjB a e = true ∨
          clebschAdjB b c = true ∨ clebschAdjB b e = true ∨ clebschAdjB c e = true := by
      -- For fixed y with clebschStep y, every element of cn is mapped to Fin 3 via a matching.
      intro y hy a b c e
        ha0 hay ha1 ha2 hb0 hby hb1 hb2 hc0 hcy hc1 hc2 he0 hey he1 he2
        hab hac hae hbc hbe hce
      let cn := Finset.univ.filter (fun x : BitVec 4 =>
        x ≠ 0 ∧ x ≠ y ∧ clebschStep x = false ∧ clebschStep (y ^^^ x) = false)
      let pairKey : BitVec 4 → BitVec 4 := fun x => if x.toNat ≤ (y ^^^ x).toNat then x else y ^^^ x
      have hpair_card : (cn.image pairKey).card ≤ 3 := by
        have : ∀ y : BitVec 4, clebschStep y = true →
            ((Finset.univ.filter (fun x : BitVec 4 =>
              x ≠ 0 ∧ x ≠ y ∧ clebschStep x = false ∧ clebschStep (y ^^^ x) = false)).image
              (fun x => if x.toNat ≤ (y ^^^ x).toNat then x else y ^^^ x)).card ≤ 3 := by
          decide
        exact this y hy
      have hsub : ({a, b, c, e} : Finset (BitVec 4)) ⊆ cn := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [cn, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl | rfl | rfl <;> exact ⟨‹_›, ‹_›, ‹_›, ‹_›⟩
      have h4 : ({a, b, c, e} : Finset (BitVec 4)).card = 4 := by
        simp [hab, hac, hae, hbc, hbe, hce]
      have hlt : (cn.image pairKey).card < ({a, b, c, e} : Finset (BitVec 4)).card := by
        calc (cn.image pairKey).card
            ≤ 3 := hpair_card
          _ < 4 := by decide
          _ = ({a, b, c, e} : Finset (BitVec 4)).card := h4.symm
      obtain ⟨p, hp, q, hq, hpq, heq⟩ :=
        Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt
          (fun x hx => Finset.mem_image_of_mem pairKey (hsub hx))
      have hdiff : clebschAdjB p q = true := by
        have hxor_eq : p ^^^ q = y := by
          dsimp only [pairKey] at heq
          split_ifs at heq with h1 h2
          · exact absurd heq hpq
          · calc p ^^^ q = (y ^^^ q) ^^^ q := by rw [heq]
              _ = y := by rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
          · calc p ^^^ q = p ^^^ (y ^^^ p) := by rw [← heq]
              _ = y := by rw [BitVec.xor_comm y p, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
          · have h' := congrArg (fun t => y ^^^ t) heq
            simp at h'
            exact absurd h' hpq
        simpa [clebschAdjB, hxor_eq] using hy
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      have hsymm : ∀ x z : BitVec 4, clebschAdjB x z = clebschAdjB z x := by
        intro x z; simp [clebschAdjB, BitVec.xor_comm]
      rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl hpq
      all_goals first
        | exact Or.inl hdiff
        | exact Or.inl (by rwa [hsymm])
        | exact Or.inr (Or.inl hdiff)
        | exact Or.inr (Or.inl (by rwa [hsymm]))
        | exact Or.inr (Or.inr (Or.inl hdiff))
        | exact Or.inr (Or.inr (Or.inl (by rwa [hsymm])))
        | exact Or.inr (Or.inr (Or.inr (Or.inl hdiff)))
        | exact Or.inr (Or.inr (Or.inr (Or.inl (by rwa [hsymm]))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hdiff))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by rwa [hsymm])))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hdiff))))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by rwa [hsymm])))))
    have hres := hmatch d hd (w 0) (w 1) (w 2) (w 3)
      (hw_cn 0).1 (hw_cn 0).2.1 (hw_cn 0).2.2.1 (hw_cn 0).2.2.2
      (hw_cn 1).1 (hw_cn 1).2.1 (hw_cn 1).2.2.1 (hw_cn 1).2.2.2
      (hw_cn 2).1 (hw_cn 2).2.1 (hw_cn 2).2.2.1 (hw_cn 2).2.2.2
      (hw_cn 3).1 (hw_cn 3).2.1 (hw_cn 3).2.2.1 (hw_cn 3).2.2.2
      (fun h => absurd (hw_inj h) (by decide))
      (fun h => absurd (hw_inj h) (by decide))
      (fun h => absurd (hw_inj h) (by decide))
      (fun h => absurd (hw_inj h) (by decide))
      (fun h => absurd (hw_inj h) (by decide))
      (fun h => absurd (hw_inj h) (by decide))
    rcases hres with h | h | h | h | h | h
    · rw [hw_nadj 0 1 (by decide)] at h; cases h
    · rw [hw_nadj 0 2 (by decide)] at h; cases h
    · rw [hw_nadj 0 3 (by decide)] at h; cases h
    · rw [hw_nadj 1 2 (by decide)] at h; cases h
    · rw [hw_nadj 1 3 (by decide)] at h; cases h
    · rw [hw_nadj 2 3 (by decide)] at h; cases h

private lemma not_contained_K3 {C : SimpleGraph (Fin 15)}
    (htf : ∀ x y z : Fin 15, C.Adj x y → C.Adj y z → C.Adj x z → False) :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsContained C := by
  rintro ⟨φ⟩
  have h01 : C.Adj (φ 0) (φ 1) := φ.toHom.map_rel (by decide)
  have h12 : C.Adj (φ 1) (φ 2) := φ.toHom.map_rel (by decide)
  have h02 : C.Adj (φ 0) (φ 2) := φ.toHom.map_rel (by decide)
  exact htf (φ 0) (φ 1) (φ 2) h01 h12 h02

private lemma c5_with_zero (x y z w : ℕ)
    (hx : x ≤ 3) (hy : y ≤ 3) (hz : z ≤ 3) (hw : w ≤ 3)
    (hsum : x + y + z + w = 8)
    (he : x * y + y * z + z * w ≤ 7) :
    (x = 3 ∧ w = 3) ∨
    (x = 2 ∧ y = 3 ∧ z = 0 ∧ w = 3) ∨
    (x = 3 ∧ y = 0 ∧ z = 3 ∧ w = 2) := by
  by_cases hxw : x = 3 ∧ w = 3
  · exact Or.inl hxw
  · by_cases hw3 : w = 3
    · have hx2 : x ≤ 2 := by omega
      by_cases hz2 : 2 ≤ z
      · nlinarith
      · by_cases hz1 : z = 1
        · nlinarith
        · have hz0 : z = 0 := by omega
          right; left; omega
    · by_cases hx3 : x = 3
      · have hw2 : w ≤ 2 := by omega
        by_cases hy2 : 2 ≤ y
        · nlinarith
        · by_cases hy1 : y = 1
          · nlinarith
          · have hy0 : y = 0 := by omega
            right; right; omega
      · have hx2 : x ≤ 2 := by omega
        have hw2 : w ≤ 2 := by omega
        by_cases hy3 : y = 3
        · nlinarith
        · by_cases hz3 : z = 3
          · nlinarith
          · have hy2 : y ≤ 2 := by omega
            have hz2 : z ≤ 2 := by omega
            nlinarith

private lemma c5_bound (s : Fin 5 → ℕ)
    (hle : ∀ i : Fin 5, s i ≤ 3)
    (hsum : ∑ i : Fin 5, s i = 8)
    (he : ∑ i : Fin 5, s i * s (i + 1) ≤ 7) :
    (∃ i : Fin 5, s (i + 1) = 3 ∧ s (i + 4) = 3) ∨
    (∃ i : Fin 5, s (i + 1) = 2 ∧ s (i + 2) = 3 ∧ s (i + 4) = 3) ∨
    (∃ i : Fin 5, s (i + 4) = 2 ∧ s (i + 3) = 3 ∧ s (i + 1) = 3) := by
  have hsum' : s 0 + s 1 + s 2 + s 3 + s 4 = 8 := by
    simpa [Fin.sum_univ_five, add_assoc] using hsum
  have he' : s 0 * s 1 + s 1 * s 2 + s 2 * s 3 + s 3 * s 4 + s 4 * s 0 ≤ 7 := by
    simpa [Fin.sum_univ_five, add_assoc] using he
  have h0 := hle 0; have h1 := hle 1; have h2 := hle 2; have h3 := hle 3; have h4 := hle 4
  by_cases hz : s 0 = 0 ∨ s 1 = 0 ∨ s 2 = 0 ∨ s 3 = 0 ∨ s 4 = 0
  · rcases hz with hz | hz | hz | hz | hz
    · rcases c5_with_zero (s 1) (s 2) (s 3) (s 4) h1 h2 h3 h4 (by omega) (by nlinarith) with
        ⟨ha, hd⟩ | ⟨ha, hb, _, hd⟩ | ⟨ha, _, hc, hd⟩
      · exact Or.inl ⟨0, by simpa using ha, by simpa using hd⟩
      · exact Or.inr (Or.inl ⟨0, by simpa using ha, by simpa using hb, by simpa using hd⟩)
      · exact Or.inr (Or.inr ⟨0, by simpa using hd, by simpa using hc, by simpa using ha⟩)
    · rcases c5_with_zero (s 2) (s 3) (s 4) (s 0) h2 h3 h4 h0 (by omega) (by nlinarith) with
        ⟨ha, hd⟩ | ⟨ha, hb, _, hd⟩ | ⟨ha, _, hc, hd⟩
      · exact Or.inl ⟨1, by simpa using ha, by simpa using hd⟩
      · exact Or.inr (Or.inl ⟨1, by simpa using ha, by simpa using hb, by simpa using hd⟩)
      · exact Or.inr (Or.inr ⟨1, by simpa using hd, by simpa using hc, by simpa using ha⟩)
    · rcases c5_with_zero (s 3) (s 4) (s 0) (s 1) h3 h4 h0 h1 (by omega) (by nlinarith) with
        ⟨ha, hd⟩ | ⟨ha, hb, _, hd⟩ | ⟨ha, _, hc, hd⟩
      · exact Or.inl ⟨2, by simpa using ha, by simpa using hd⟩
      · exact Or.inr (Or.inl ⟨2, by simpa using ha, by simpa using hb, by simpa using hd⟩)
      · exact Or.inr (Or.inr ⟨2, by simpa using hd, by simpa using hc, by simpa using ha⟩)
    · rcases c5_with_zero (s 4) (s 0) (s 1) (s 2) h4 h0 h1 h2 (by omega) (by nlinarith) with
        ⟨ha, hd⟩ | ⟨ha, hb, _, hd⟩ | ⟨ha, _, hc, hd⟩
      · exact Or.inl ⟨3, by simpa using ha, by simpa using hd⟩
      · exact Or.inr (Or.inl ⟨3, by simpa using ha, by simpa using hb, by simpa using hd⟩)
      · exact Or.inr (Or.inr ⟨3, by simpa using hd, by simpa using hc, by simpa using ha⟩)
    · rcases c5_with_zero (s 0) (s 1) (s 2) (s 3) h0 h1 h2 h3 (by omega) (by nlinarith) with
        ⟨ha, hd⟩ | ⟨ha, hb, _, hd⟩ | ⟨ha, _, hc, hd⟩
      · exact Or.inl ⟨4, by simpa using ha, by simpa using hd⟩
      · exact Or.inr (Or.inl ⟨4, by simpa using ha, by simpa using hb, by simpa using hd⟩)
      · exact Or.inr (Or.inr ⟨4, by simpa using hd, by simpa using hc, by simpa using ha⟩)
  · push Not at hz
    have : 1 ≤ s 0 ∧ 1 ≤ s 1 ∧ 1 ≤ s 2 ∧ 1 ≤ s 3 ∧ 1 ≤ s 4 := by omega
    nlinarith

private lemma no_triangle_good_ge21 (G : SimpleGraph (Fin 8))
    (hcard : 21 ≤ G.edgeSet.ncard)
    (hgood : Erdos1182.IsTriangleGood G) : False := by
  classical
  have hram : SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G = 15 := hgood
  have hne : {n : ℕ | ∀ C : SimpleGraph (Fin n),
      (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ}.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    simp [SimpleGraph.graphRamsey, hempty] at hram
  have hmem : ∀ C : SimpleGraph (Fin 15),
      (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ := by
    rw [← hram]
    exact Nat.sInf_mem hne
  have hG1 : G.IsContained H1ᶜ := (hmem H1).resolve_left (not_contained_K3 H1_triangle_free)
  have hG2 : G.IsContained H2ᶜ := (hmem H2).resolve_left (not_contained_K3 H2_triangle_free)
  rcases hG1 with ⟨φ1⟩
  rcases hG2 with ⟨φ2⟩
  -- Non-edge count of G is at most 7.
  have hGc_le : Gᶜ.edgeFinset.card ≤ 7 := by
    have hdisj : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.compl_adj] at he1 he2
        exact he2.2 he1
    have hun : G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph (Fin 8)).edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          SimpleGraph.compl_adj, SimpleGraph.top_adj]
        by_cases huv : u = v
        · simp [huv]
        · simp [huv, em]
    have htop : (⊤ : SimpleGraph (Fin 8)).edgeFinset.card = 28 := by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      decide
    have hGcard : G.edgeFinset.card = G.edgeSet.ncard := by
      rw [Set.ncard_eq_toFinset_card']
      congr 1
    have hsum_card := Finset.card_union_of_disjoint hdisj
    rw [hun, htop, hGcard] at hsum_card
    omega
  -- Partition Fin 8 by h1Col ∘ φ1.
  let col : Fin 8 → Fin 5 := fun u => h1Col (φ1 u)
  let part : Fin 5 → Finset (Fin 8) := fun i => Finset.univ.filter (fun u => col u = i)
  let s : Fin 5 → ℕ := fun i => (part i).card
  have hs_le : ∀ i : Fin 5, s i ≤ 3 := by
    intro i
    calc (part i).card
        = ((part i).image φ1).card := (Finset.card_image_of_injective _ φ1.injective').symm
      _ ≤ (Finset.univ.filter (fun v : Fin 15 => h1Col v = i)).card := by
          refine Finset.card_le_card ?_
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
          simp only [part, col, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
          exact hu
      _ = 3 := h1Col_fiber_card i
  have hs_sum : ∑ i : Fin 5, s i = 8 := by
    have h := Finset.card_eq_sum_card_fiberwise (f := col) (s := Finset.univ) (t := Finset.univ)
      (fun u _ => Finset.mem_univ _)
    simpa [s, part] using h.symm
  have hnonedge_of_col : ∀ u v : Fin 8, col v = col u + 1 ∨ col u = col v + 1 →
      s(u, v) ∈ Gᶜ.edgeFinset := by
    intro u v hcol
    have hadj : H1.Adj (φ1 u) (φ1 v) := by
      rw [H1_adj]
      simp only [h1AdjB, Bool.or_eq_true, beq_iff_eq]
      exact hcol
    have hne_uv : u ≠ v := by
      intro h; subst h; exact fin5_adj_ne hcol rfl
    have hng : ¬ G.Adj u v := by
      intro hg
      have hmap : H1ᶜ.Adj (φ1 u) (φ1 v) := φ1.toHom.map_rel hg
      exact hmap.2 hadj
    simp [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.compl_adj, hne_uv, hng]
  have hs_edge : ∑ i : Fin 5, s i * s (i + 1) ≤ 7 := by
    let P := (Finset.univ : Finset (Fin 5)).sigma (fun i => part i ×ˢ part (i + 1))
    have hPcard : P.card = ∑ i : Fin 5, s i * s (i + 1) := by
      simp [P, s, Finset.card_sigma, Finset.card_product]
    let toEdge : (Σ i : Fin 5, Fin 8 × Fin 8) → Sym2 (Fin 8) := fun p => s(p.2.1, p.2.2)
    have hmaps : ∀ p ∈ P, toEdge p ∈ Gᶜ.edgeFinset := by
      intro p hp
      simp only [P, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
        part, Finset.mem_filter] at hp
      exact hnonedge_of_col p.2.1 p.2.2 (Or.inl (by rw [hp.1, hp.2]))
    have hinj : Set.InjOn toEdge P := by
      intro p hp q hq heq
      simp only [P, Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_product, part, Finset.mem_filter] at hp hq
      have hpair := Sym2.eq_iff.mp heq
      rcases hpair with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hi : p.1 = q.1 := by rw [← hp.1, h1, hq.1]
        cases p; cases q; simp only at hi h1 h2; subst hi
        exact congrArg (Sigma.mk _) (Prod.ext h1 h2)
      · exfalso
        have hp1 : col p.2.2 = col p.2.1 + 1 := by rw [hp.1, hp.2]
        have hq1 : col q.2.2 = col q.2.1 + 1 := by rw [hq.1, hq.2]
        rw [← h1, ← h2] at hq1
        exact fin5_ne_add_two (col p.2.1) (by rw [← hp1, hq1])
    calc ∑ i : Fin 5, s i * s (i + 1)
        = P.card := hPcard.symm
      _ = (P.image toEdge).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Gᶜ.edgeFinset.card := Finset.card_le_card (by
          intro e he
          rcases Finset.mem_image.mp he with ⟨p, hp, rfl⟩
          exact hmaps p hp)
      _ ≤ 7 := hGc_le
  -- Helper: any 6-element subset S of Fin 8 with at most 1 non-edge of G yields a contradiction with H2.
  have hkill_K6_minus_e : ∀ S : Finset (Fin 8), S.card = 6 →
      (Gᶜ.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ S)).card ≤ 1 → False := by
    intro S hScard hFle
    let F := Gᶜ.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ S)
    have hex_pair : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
          ¬((u = x ∧ v = y) ∨ (u = y ∧ v = x)) → G.Adj u v := by
      by_cases hFempty : F = ∅
      · have h1lt : 1 < S.card := by omega
        rcases Finset.one_lt_card.mp h1lt with ⟨x, hx, y, hy, hxy⟩
        refine ⟨x, hx, y, hy, hxy, ?_⟩
        intro u hu v hv huv _
        by_contra hng
        have hmemF : s(u, v) ∈ F := by
          simp only [F, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            SimpleGraph.compl_adj]
          refine ⟨⟨huv, hng⟩, ?_⟩
          intro w hw
          simp only [Sym2.mem_iff] at hw
          rcases hw with rfl | rfl <;> assumption
        simp [hFempty] at hmemF
      · have hneF : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hFempty
        rcases hneF with ⟨e₀, he₀⟩
        induction e₀ using Sym2.ind with
        | _ x y =>
          have hinfo := he₀
          simp only [F, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
            SimpleGraph.compl_adj] at hinfo
          have hxS : x ∈ S := hinfo.2 x (by simp)
          have hyS : y ∈ S := hinfo.2 y (by simp)
          refine ⟨x, hxS, y, hyS, hinfo.1.1, ?_⟩
          intro u hu v hv huv hnot
          by_contra hng
          have hmemF : s(u, v) ∈ F := by
            simp only [F, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
              SimpleGraph.compl_adj]
            refine ⟨⟨huv, hng⟩, ?_⟩
            intro w hw
            simp only [Sym2.mem_iff] at hw
            rcases hw with rfl | rfl <;> assumption
          have heq : s(u, v) = s(x, y) := Finset.card_le_one.mp hFle _ hmemF _ he₀
          exact hnot (Sym2.eq_iff.mp heq)
    rcases hex_pair with ⟨x, hxS, y, hyS, hxy, hGadj⟩
    let R := S.erase x |>.erase y
    have hRcard : R.card = 4 := by
      have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hxy.symm, hyS⟩
      rw [Finset.card_erase_of_mem hy', Finset.card_erase_of_mem hxS, hScard]
    let eR : Fin 4 ≃ R := (Fintype.equivFinOfCardEq (by simpa using hRcard)).symm
    let v8 : Fin 6 → Fin 8 := fun i =>
      if h0 : i.val = 0 then x
      else if h1 : i.val = 1 then y
      else (eR ⟨i.val - 2, by have := i.isLt; omega⟩).val
    have hv8_mem : ∀ i : Fin 6, v8 i ∈ S := by
      intro i
      dsimp only [v8]
      split_ifs with h0 h1
      · exact hxS
      · exact hyS
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (eR _).property)
    have hv8_inj : Function.Injective v8 := by
      intro i j hij
      dsimp only [v8] at hij
      split_ifs at hij with hi0 hj0 hj1 hi1 hj0' hj1' hi1' hj1''
      · exact Fin.ext (by omega)
      · exact absurd hij hxy
      · exact absurd hij.symm (Finset.mem_erase.mp (Finset.mem_of_mem_erase (eR _).property)).1
      · exact absurd hij.symm hxy
      · exact Fin.ext (by omega)
      · exact absurd hij.symm (Finset.mem_erase.mp (eR _).property).1
      · exact absurd hij (Finset.mem_erase.mp (Finset.mem_of_mem_erase (eR _).property)).1
      · exact absurd hij (Finset.mem_erase.mp (eR _).property).1
      · have he := eR.injective (Subtype.ext hij)
        have hval := congrArg Fin.val he
        simp at hval
        exact Fin.ext (by omega)
    let vbv : Fin 6 → BitVec 4 := fun i => BitVec.ofNat 4 (φ2 (v8 i)).val
    have hbv_inj : Function.Injective vbv := by
      intro i j hij
      have hval := congrArg BitVec.toNat hij
      have hlt1 : (φ2 (v8 i)).val < 16 := by omega
      have hlt2 : (φ2 (v8 j)).val < 16 := by omega
      simp [vbv, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hval
      exact hv8_inj (φ2.injective' (Fin.ext hval))
    refine clebsch_no_K6_minus_e vbv hbv_inj ?_
    intro i j hij hnot
    have hnot_xy : ¬((v8 i = x ∧ v8 j = y) ∨ (v8 i = y ∧ v8 j = x)) := by
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact hnot (Or.inl ⟨hv8_inj h1, hv8_inj h2⟩)
      · exact hnot (Or.inr ⟨hv8_inj h1, hv8_inj h2⟩)
    have hg : G.Adj (v8 i) (v8 j) :=
      hGadj (v8 i) (hv8_mem i) (v8 j) (hv8_mem j) (fun h => hij (hv8_inj h)) hnot_xy
    have hmap : H2ᶜ.Adj (φ2 (v8 i)) (φ2 (v8 j)) := φ2.toHom.map_rel hg
    cases hc : clebschAdjB (vbv i) (vbv j)
    · rfl
    · exfalso; exact hmap.2 ((H2_adj _ _).mpr hc)
  -- Helper: when part a has size 2, part b has size 3 (with b = a + 1), and part c has size 3
  -- (disjoint from a and b), at most 1 non-edge of G lies inside part b ∪ part c.
  have hkill_233 : ∀ a b c : Fin 5,
      (b = a + 1 ∨ a = b + 1) → c ≠ a → c ≠ b →
      s a = 2 → s b = 3 → s c = 3 → False := by
    intro a b c hba hca hcb hsa hsb hsc
    have hab : a ≠ b := fin5_adj_ne hba
    have hdisj_ab : Disjoint (part a) (part b) := by
      rw [Finset.disjoint_filter]; intro u _ h1 h2; exact hab (h1.symm.trans h2)
    have hdisj_bc : Disjoint (part b) (part c) := by
      rw [Finset.disjoint_filter]; intro u _ h1 h2; exact hcb (h2.symm.trans h1)
    let S := part b ∪ part c
    have hScard : S.card = 6 := by
      rw [Finset.card_union_of_disjoint hdisj_bc]
      change s b + s c = 6; omega
    let Eab := (part a ×ˢ part b).image (fun p => s(p.1, p.2))
    have hEab_sub : Eab ⊆ Gᶜ.edgeFinset := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨⟨u, v⟩, huv, rfl⟩
      simp only [Finset.mem_product, part, Finset.mem_filter, Finset.mem_univ, true_and] at huv
      exact hnonedge_of_col u v (by rw [huv.1, huv.2]; exact hba)
    have hEab_card : Eab.card = 6 := by
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_product]; change s a * s b = 6; rw [hsa, hsb]
      · intro p hp q hq heq
        simp only [Finset.mem_coe, Finset.mem_product, part, Finset.mem_filter,
          Finset.mem_univ, true_and] at hp hq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso
          exact hab (by rw [← hp.1, h1, hq.2])
    let F := Gᶜ.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ S)
    have hdisj_F : Disjoint Eab F := by
      rw [Finset.disjoint_left]
      intro e he1 he2
      rcases Finset.mem_image.mp he1 with ⟨⟨u, v⟩, huv, rfl⟩
      simp only [Finset.mem_product, part, Finset.mem_filter, Finset.mem_univ, true_and] at huv
      have huS : u ∈ S := (Finset.mem_filter.mp he2).2 u (by simp)
      simp only [S, Finset.mem_union, part, Finset.mem_filter, Finset.mem_univ, true_and] at huS
      rcases huS with h | h
      · exact hab (huv.1.symm.trans h)
      · exact hca (h.symm.trans huv.1)
    have hF_le : F.card ≤ 1 := by
      have hsub : Eab ∪ F ⊆ Gᶜ.edgeFinset :=
        Finset.union_subset hEab_sub (Finset.filter_subset _ _)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj_F, hEab_card] at hc
      omega
    exact hkill_K6_minus_e S hScard hF_le
  -- Apply c5_bound.
  rcases c5_bound s hs_le hs_sum hs_edge with
    ⟨i, h1, h2⟩ | ⟨i, ha, hb, hc⟩ | ⟨i, ha, hb, hc⟩
  · -- Case s (i + 1) = 3 and s (i + 4) = 3: cross-edges have card >= 6, so part (i+1) ∪ part (i+4) has <= 1 non-edge.
    have ⟨hne14, hna14, hna41⟩ := fin5_nonadj_14 i
    have hdisj : Disjoint (part (i + 1)) (part (i + 4)) := by
      rw [Finset.disjoint_filter]; intro u _ hu1 hu2; exact hne14 (hu1.symm.trans hu2)
    let S := part (i + 1) ∪ part (i + 4)
    have hScard : S.card = 6 := by
      rw [Finset.card_union_of_disjoint hdisj]
      change s (i + 1) + s (i + 4) = 6; omega
    let cross := (Finset.univ : Finset (Fin 5)).sigma (fun j => part j ×ˢ part (j + 1))
    let toEdge : (Σ j : Fin 5, Fin 8 × Fin 8) → Sym2 (Fin 8) := fun p => s(p.2.1, p.2.2)
    have hcross_eq : (cross.image toEdge).card = ∑ j : Fin 5, s j * s (j + 1) := by
      rw [Finset.card_image_of_injOn]
      · simp [cross, s, Finset.card_sigma, Finset.card_product]
      · intro p hp q hq heq
        simp only [cross, Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and,
          Finset.mem_product, part, Finset.mem_filter] at hp hq
        rcases Sym2.eq_iff.mp heq with ⟨ha1, ha2⟩ | ⟨ha1, ha2⟩
        · have hj : p.1 = q.1 := by rw [← hp.1, ha1, hq.1]
          cases p; cases q; simp only at hj ha1 ha2; subst hj
          exact congrArg (Sigma.mk _) (Prod.ext ha1 ha2)
        · exfalso
          have hp1 : col p.2.2 = col p.2.1 + 1 := by rw [hp.1, hp.2]
          have hq1 : col q.2.2 = col q.2.1 + 1 := by rw [hq.1, hq.2]
          rw [← ha1, ← ha2] at hq1
          exact fin5_ne_add_two (col p.2.1) (by rw [← hp1, hq1])
    have hcross_ge : 6 ≤ (cross.image toEdge).card := by
      rw [hcross_eq]
      have hsum5 : s i + s (i + 1) + s (i + 2) + s (i + 3) + s (i + 4) = 8 := by
        have h' : ∑ j : Fin 5, s (i + j) = 8 := by
          rw [← hs_sum]
          exact Equiv.sum_comp (Equiv.addLeft i) s
        simpa [Fin.sum_univ_five, add_assoc] using h'
      have hcs : s i * s (i + 1) + s (i + 1) * s (i + 2) + s (i + 2) * s (i + 3) +
          s (i + 3) * s (i + 4) + s (i + 4) * s i = ∑ j : Fin 5, s j * s (j + 1) := by
        have h' : ∑ j : Fin 5, s (i + j) * s (i + j + 1) = ∑ j : Fin 5, s j * s (j + 1) :=
          Equiv.sum_comp (Equiv.addLeft i) (fun j => s j * s (j + 1))
        rw [← h']
        simp [Fin.sum_univ_five, add_assoc]
      rw [← hcs]
      nlinarith
    have hcross_sub : cross.image toEdge ⊆ Gᶜ.edgeFinset := by
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨p, hp, rfl⟩
      simp only [cross, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
        part, Finset.mem_filter] at hp
      exact hnonedge_of_col p.2.1 p.2.2 (Or.inl (by rw [hp.1, hp.2]))
    let F := Gᶜ.edgeFinset.filter (fun e => ∀ w ∈ e, w ∈ S)
    have hdisj_F : Disjoint (cross.image toEdge) F := by
      rw [Finset.disjoint_left]
      intro e hmemc hmemf
      rcases Finset.mem_image.mp hmemc with ⟨p, hp, rfl⟩
      simp only [cross, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
        part, Finset.mem_filter] at hp
      have hu := (Finset.mem_filter.mp hmemf).2 p.2.1 (Sym2.mem_mk_left _ _)
      have hv := (Finset.mem_filter.mp hmemf).2 p.2.2 (Sym2.mem_mk_right _ _)
      simp only [S, Finset.mem_union, part, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      have hcol : col p.2.2 = col p.2.1 + 1 := by rw [hp.1, hp.2]
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · rw [hu, hv] at hcol; exact fin5_ne_add_one _ hcol
      · rw [hu, hv] at hcol; exact hna14 hcol
      · rw [hu, hv] at hcol; exact hna41 hcol
      · rw [hu, hv] at hcol; exact fin5_ne_add_one _ hcol
    have hF_le : F.card ≤ 1 := by
      have hsub : cross.image toEdge ∪ F ⊆ Gᶜ.edgeFinset :=
        Finset.union_subset hcross_sub (Finset.filter_subset _ _)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj_F] at hc
      omega
    exact hkill_K6_minus_e S hScard hF_le
  · have ⟨⟨hstep, hc1, hc2⟩, _⟩ := fin5_cases_233 i
    exact hkill_233 (i + 1) (i + 2) (i + 4) (Or.inl hstep) hc1 hc2 ha hb hc
  · have ⟨_, ⟨hstep, hc1, hc2⟩⟩ := fin5_cases_233 i
    exact hkill_233 (i + 4) (i + 3) (i + 1) (Or.inr hstep) hc1 hc2 ha hb hc

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H2_R1.H3 := by
  change Erdos1182.f 8 ≤ 20
  unfold Erdos1182.f
  let S : Set ℕ :=
    {q : ℕ | ∃ G : SimpleGraph (Fin 8), G.Connected ∧ G.edgeSet.ncard = q ∧ Erdos1182.IsTriangleGood G}
  change sSup S ≤ 20
  by_cases hne : S.Nonempty
  · refine csSup_le hne ?_
    rintro q ⟨G, _, rfl, hgood⟩
    by_contra hlt
    push Not at hlt
    exact no_triangle_good_ge21 G hlt hgood
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    simp
