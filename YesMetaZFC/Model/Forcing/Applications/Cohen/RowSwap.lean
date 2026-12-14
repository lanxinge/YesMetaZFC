import YesMetaZFC.Model.Forcing.Applications.Cohen.Presentation
import YesMetaZFC.Model.Forcing.Collapse.ProductCoordinates
import YesMetaZFC.Model.Forcing.Automorphism.RealSetName

/-! # Cohen 行交换
交换指标的两行，保持自然数列与该列的值。整个作用图由地模型的分离与替换构造。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Cs_cell_d / cs_cell_m (i j a b) in M :=
  ⟪∃ x y n, kpair_sat_l(a, x, n) ∧ kpair_sat_l(b, y, n) ∧ swap_val_sat_l(i, j, x, y)⟫

set_predicate Cs_pair_d / cs_pair_m (i j v w) in M :=
  ⟪∃ a b c, kpair_sat_l(v, a, c) ∧ kpair_sat_l(w, b, c) ∧ cs_cell_sat_l(i, j, a, b)⟫

set_predicate Cs_move_d / cs_move_m (i j p q) in M :=
  ⟪∀ w, w ∈ q ↔ ∃ v ∈ p, cs_pair_sat_l(i, j, v, w)⟫

variable {i j a b c v w t p q : M.Domain}

theoremₛ Cs_cell_d.symm_l (h : Cs_cell_d i j a b) : Cs_cell_d i j b a := by
  obtain_dep ⟨x, y, n, ha, hb, h⟩ := h
  exact_pack ⟨y, x, n, hb, ha, h.symm_l⟩

theoremₛ Cs_cell_d.unique_l (hE : Extensional M)
    (h) (k : Cs_cell_d i j a c) : b = c := by
  obtain_dep ⟨x, y, n, ha, hb, h⟩ := h
  obtain_dep ⟨x', z, n', ha', hc, k⟩ := k
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M ha ha'
  exact kpair_unique_l M hE ((h.unique_l k) ▸ hb) hc

theoremₛ Cs_pair_d.symm_l (h : Cs_pair_d i j v w) : Cs_pair_d i j w v := by
  obtain_dep ⟨a, b, c, hv, hw, h⟩ := h
  exact_pack ⟨b, a, c, hw, hv, h.symm_l⟩

theoremₛ Cs_pair_d.unique_l (hE)
    (h : Cs_pair_d i j v w) (k : Cs_pair_d i j v t) : w = t := by
  obtain_dep ⟨a, b, c, hv, hw, h⟩ := h
  obtain_dep ⟨a', b', d, hv', ht, k⟩ := k
  obtain ⟨rfl, rfl⟩ := kpair_injective_l M hv hv'
  exact kpair_unique_l M hE ((h.unique_l hE k) ▸ hw) ht

theoremₛ Cs_move_d.entry_l (hE) (hP : ∀ a b, ∃ p, KPair_d M p a b)
    (h : Cs_move_d i j p q) (ab : Cs_cell_d i j a b) :
    Entry_d M a c p ↔ Entry_d M b c q := by
  constructor
  · rintro ⟨v, hv, vp⟩
    obtain_dep ⟨w, hw⟩ := hP b c
    exact ⟨w, hw, (h w).mpr ⟨v, vp, a, b, c, hv, hw, ab⟩⟩
  · rintro ⟨w, hw, wq⟩
    obtain_dep ⟨v, vp, a', b', d, hv, hw', ab'⟩ := (h w).mp wq
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hw hw'
    have e := ab'.symm_l.unique_l hE ab.symm_l
    exact ⟨v, e ▸ hv, vp⟩

section
variable (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF)
  (KP.exists_pair (ZF.modelsKP hZF))
variable {ω κ X Y : M.Domain}
include hZF

private theoremₛ cs_cell_total_l (hX : M.IsCartesianProduct I X κ ω)
    (hi : M.mem i κ) (hj : M.mem j κ) (ha : M.mem a X) :
    ∃ b, M.mem b X ∧ Cs_cell_d i j a b := by
  obtain_dep ⟨x, hx, n, hn, ha⟩ := (hX a).mp ha
  have swap : ∃ y, M.mem y κ ∧ Swap_val_d i j x y := by
    classical
    by_cases xi : x = i
    · exact ⟨j, hj, Or.inl ⟨xi, rfl⟩⟩
    by_cases xj : x = j
    · exact ⟨i, hi, Or.inr (Or.inl ⟨xj, rfl⟩)⟩
    exact ⟨x, hx, Or.inr (Or.inr ⟨xi, xj, rfl⟩)⟩
  obtain_dep ⟨y, hy, xy⟩ := swap
  obtain_dep ⟨b, hb⟩ := (I).total y n
  exact_pack ⟨b, (hX b).mpr ⟨y, hy, n, hn, hb⟩, x, y, n, ha, hb, xy⟩

private theoremₛ cs_move_exists_l (hX hi hj) (hp : Fn_d I ω X Y p) :
    ∃ q, Cs_move_d i j p q ∧ Cs_move_d i j q p ∧ Fn_d I ω X Y q := by
  have total {v} (hv : M.mem v p) : ∃ w, Cs_pair_d i j v w := by
    obtain_dep ⟨a, c, hv'⟩ := hp.1.1.1 v hv
    obtain_dep ⟨b, _, ab⟩ := cs_cell_total_l hZF hX hi hj (hp.1.2 a c ⟨v, hv', hv⟩).1
    obtain_dep ⟨w, hw⟩ := (I).total b c
    exact_pack ⟨w, a, b, c, hv', hw, ab⟩
  obtainₛ q, hq := ⟪v ∈ p ↦ w | Cs_pair_d(i, j, v, w)⟫
  case unique => exact fun v _ w t hw ht => hw.unique_l hZF.1 ht
  have f : Cs_move_d i j p q := hq
  have g : Cs_move_d i j q p := by
    intro v
    constructor
    · intro vp
      obtain_dep ⟨w, vw⟩ := total vp
      exact ⟨w, (f w).mpr ⟨v, vp, vw⟩, vw.symm_l⟩
    · rintro ⟨w, wq, wv⟩
      obtain_dep ⟨t, tp, tw⟩ := (f w).mp wq
      exact (tw.symm_l.unique_l hZF.1 wv) ▸ tp
  have edge {b c} (e : Entry_d M b c q) :
      ∃ a, Entry_d M a c p ∧ Cs_cell_d i j a b := by
    obtain_dep ⟨w, hw, wq⟩ := e
    obtain_dep ⟨v, vp, a, b', c', hv, hw', ab⟩ := (f w).mp wq
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hw hw'
    exact ⟨a, ⟨v, hv, vp⟩, ab⟩
  have hqf : Pfn_d I X Y q := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro w wq
      obtain_dep ⟨v, _, a, b, c, _, hw, _⟩ := (f w).mp wq
      exact ⟨b, c, hw⟩
    · intro b c d bc bd
      obtain_dep ⟨a, ac, ab⟩ := edge bc
      obtain_dep ⟨a', ad, ab'⟩ := edge bd
      exact hp.1.1.2 a c d ac ((ab'.symm_l.unique_l hZF.1 ab.symm_l) ▸ ad)
    · intro b c bc
      obtain_dep ⟨a, ac, ab⟩ := edge bc
      obtain_dep ⟨b', hb, ab'⟩ := cs_cell_total_l hZF hX hi hj (hp.1.2 a c ac).1
      exact ⟨(ab'.unique_l hZF.1 ab) ▸ hb, (hp.1.2 a c ac).2⟩
  obtainₛ J, fn, edge' := ⟪w ∈ q ↦ v ∈ p | v ∈ p ∧ Cs_pair_d(i, j, w, v)⟫ using I
  case total => exact fun w hw => ((f w).mp hw).elim fun v ⟨hv, vw⟩ => ⟨v, ⟨hv, vw.symm_l⟩⟩
  case unique => exact fun w _ v t hv ht => hv.2.unique_l hZF.1 ht.2
  have hJ : M.IsSetInjectionFromTo I J q p := by
    refine ⟨fn, ?_⟩
    intro w t v e₁ e₂
    obtain ⟨_, hw⟩ := (edge' w v).mp e₁
    obtain ⟨_, ht⟩ := (edge' t v).mp e₂
    exact hw.2.symm_l.unique_l hZF.1 ht.2.symm_l
  obtain_dep ⟨n, hn, H, hH⟩ := hp.2
  exact_pack ⟨q, f, g, hqf, n, hn, ZF.exists_compositionInjection hZF I hJ hH⟩

/-- 行交换是实际的地模型自动同构；反向包含序逐条传递。 -/
theoremₛ cohen_row_swap_l {B R} (hX)
    (hB : ∀ p, M.mem p B ↔ Fn_d I ω X Y p)
    (hR : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (hi hj) :
    ∃ F, Aut_d M B R B F ∧ ∀ p q, Entry_d M p q F ↔ M.mem p B ∧ Cs_move_d i j p q := by
  have unique {p q r} (f : Cs_move_d i j p q) (g : Cs_move_d i j p r) : q = r :=
    hZF.1.eq_of_same_members _ _ (fun v => (f v).trans (g v).symm)
  have total p (hp : M.mem p B) :
      ∃ q, M.mem q B ∧ Cs_move_d i j p q ∧ Cs_move_d i j q p := by
    obtain_dep ⟨q, f, g, hq⟩ := cs_move_exists_l hZF hX hi hj ((hB p).mp hp)
    exact ⟨q, (hB q).mpr hq, f, g⟩
  obtainₛ F, hF, h := ⟪p ∈ B ↦ q ∈ B | Cs_move_d(i, j, p, q)⟫ using I
  case bound =>
    exact fun p q hp hq => (total p hp).elim fun r hr =>
      unique hr.2.1 hq ▸ hr.1
  have e p q : Entry_d M p q F ↔ M.mem p B ∧ Cs_move_d i j p q :=
    h p q
  have flip {p q} (h : Entry_d M p q F) := (e p q).mp h
  have rev {p q} (h : Entry_d M p q F) : Cs_move_d i j q p :=
    (total p (flip h).1).elim fun _ h' => unique h'.2.1 (flip h).2 ▸ h'.2.2
  have mono {p q r s} (f : Cs_move_d i j p r) (g : Cs_move_d i j q s)
      (h : M.MemberSubset p q) : M.MemberSubset r s := by
    intro w hw
    obtain_dep ⟨v, vp, vw⟩ := (f w).mp hw
    exact (g w).mpr ⟨v, h v vp, vw⟩
  refine ⟨F, aut_of_bij_l hZF.1 (KP.exists_pair (ZF.modelsKP hZF)) ⟨⟨hF, ?_⟩, ?_⟩ ?_ ?_, e⟩
  · intro p q s ps qs
    balance [unique, rev]
  · intro q hq
    obtain_dep ⟨p, hp, _, f⟩ := total q hq
    exact ⟨p, hp, (e p q).mpr ⟨hp, f⟩⟩
  · intro p q r s pr qs
    rw [hR p q, hR r s]
    exact ⟨fun h => ⟨hF.output_mem_of_pairMember pr, hF.output_mem_of_pairMember qs,
        mono (flip qs).2 (flip pr).2 h.2.2⟩,
      fun h => ⟨(flip pr).1, (flip qs).1, mono (rev qs) (rev pr) h.2.2⟩⟩
  · intro p q pq
    exact iff_of_false (fun e => KP.mem_irrefl_d (ZF.modelsKP hZF) B (e ▸ (flip pq).1))
      (fun e => KP.mem_irrefl_d (ZF.modelsKP hZF) B (e ▸ hF.output_mem_of_pairMember pq))

end

set_predicate Cs_used_d[M] / cs_used_m (i v) in M :=
  ⟪∃ a n c, kpair_sat_l(v, a, c) ∧ kpair_sat_l(a, i, n)⟫

section
variable (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))
variable {ω κ X Y B R : M.Domain}

/-- 给定条件和外部有限参数表，找出一条在两者中都未出现的内部自然数行。 -/
theoremₛ cs_fresh_l (hZFC : M.Models ZFC) {p} (hω : M.IsOmega ω)
    (hp : Finite_d (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω p) (L : List M.Domain) :
    ∃ j, M.mem j ω ∧ j ∉ L ∧ ∀ v, M.mem v p → ¬ Cs_used_d M j v := by
  let hZF := ZFC.models_zf_l hZFC
  let J := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  have cover : ∃ S, Finite_d J ω S ∧ M.MemberSubset p S ∧
      ∀ i, i ∈ L → ∃ v, M.mem v S ∧ Cs_used_d M i v := by
    induction L with
    | nil => exact ⟨p, hp, fun _ h => h, fun _ h => (List.not_mem_nil h).elim⟩
    | cons i L ih =>
      obtain_dep ⟨S, hS, hsub, hL⟩ := ih
      obtain_dep ⟨a, ha⟩ := J.total i ω
      obtain_dep ⟨v, hv⟩ := J.total a ω
      obtainₛ T, hT := ⟪S ∪ {v}⟫
      refine ⟨T, by balance [ZF.finite_insert_l] , fun x hx => (hT x).mpr (Or.inl (hsub x hx)), ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact_pack ⟨v, (hT v).mpr (Or.inr rfl), a, ω, ω, hv, ha⟩
      · obtain_dep ⟨w, hw, hwj⟩ := hL j hj
        exact ⟨w, (hT w).mpr (Or.inl hw), hwj⟩
  obtain_dep ⟨S, hS, hpS, hL⟩ := cover
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => ω⟩
  let φ : BinarySchema 0 := { code := closedₛ cs_used_m (.bound 1) .newest }
  have hφ i v : φ.denote ρ i v ↔ Cs_used_d M i v := readₛ cs_used_sat_l hZF.1 _ _ _
  obtain_dep ⟨j, hj, hS'⟩ := ZFC.finite_avoid_l J hZFC hω hS φ ρ (by
    intro i j v _ _ _ hi hj
    obtain_dep ⟨a, n, c, hv, ha⟩ := (hφ i v).mp hi
    obtain_dep ⟨b, m, d, hv', hb⟩ := (hφ j v).mp hj
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hv hv'
    exact (kpair_injective_l M ha hb).1)
  refine ⟨j, hj, ?_, fun v hv h => hS' v (hpS v hv) ((hφ j v).mpr h)⟩
  intro hj
  obtain_dep ⟨v, hv, hu⟩ := hL j hj
  balance [hS', Iff.mpr, hφ]

/-- 若交换表中的目标行未被原条件使用，原条件与交换像有共同加强。 -/
theoremₛ cs_common_l (hω)
    (hB : ∀ p, M.mem p B ↔ Fn_d I ω X Y p)
    (hR : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    {i j p q} (hp : M.mem p B) (hq : M.mem q B)
    (h : Cs_move_d i j p q) (fresh : ∀ v, M.mem v p → ¬ Cs_used_d M j v) :
    ∃ r, M.mem r B ∧ Entry_d M r p R ∧ Entry_d M r q R := by
  have agree : Agree_d I p q := by
    intro a c d ac ad
    obtain_dep ⟨w, hw, wq⟩ := ad
    obtain_dep ⟨v, vp, b, a', e, hv, hw', ba⟩ := (h w).mp wq
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hw hw'
    obtain_dep ⟨x, y, n, hb, ha, xy⟩ := ba
    rcases xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨_, _, rfl⟩
    · obtain_dep ⟨t, ht, tp⟩ := ac
      exact (fresh t tp ⟨a, n, c, ht, ha⟩).elim
    · exact (fresh v vp ⟨b, n, d, hv, hb⟩).elim
    · have eq := kpair_unique_l M hZF.1 hb ha
      exact ((hB p).mp hp).1.1.2 a c d ac ⟨v, eq ▸ hv, vp⟩
  obtain_dep ⟨r, hr, sub⟩ := ZF.fn_union_l I hZF hω ((hB p).mp hp) ((hB q).mp hq) agree
  have hr' := (hB r).mpr hr
  exact ⟨r, hr', (hR r p).mpr ⟨hr', hp, sub.1⟩,
    (hR r q).mpr ⟨hr', hq, sub.2⟩⟩

/-- 空条件在任意行交换下保持。 -/
theoremₛ cs_empty_l {i j b} (hb : ∀ v, ¬ M.mem v b) : Cs_move_d i j b b :=
  fun _ => iff_of_false (hb _) (fun ⟨v, hv, _⟩ => hb v hv)

end

end YesMetaZFC.Model.Forcing.Internal
