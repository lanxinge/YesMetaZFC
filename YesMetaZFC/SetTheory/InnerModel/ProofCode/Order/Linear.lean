import YesMetaZFC.SetTheory.InnerModel.ProofCode.Order.Certificate
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

section _merged_0_Construction
/-! # 比较证书的拼接与展开 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theoremₛ po_extend_l (hM : M.Models KPi) {A T F h c d : M.Domain}
    (hf : Po_cert_d F A) (hn : KP.N0_d h) (hs : Po_step_d T (Pc_read_d F h) c d) : Po_lt_d c d := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨r, hr⟩ := pc_triple_exists_l hKP h c d
  obtainₛ G, hg := ⟪F ∪ {r}⟫
  obtain_dep ⟨U, hu, hU⟩ := pc_cover_l hM [A, T, G, h, c, d]
  have ai := hu A (hU A (by simp))
  have ti := hu T (hU T (by simp))
  have fi : M.MemberSubset F G := fun s hs => (hg s).mpr (Or.inl hs)
  have read n a b : Pc_read_d F n a b → Pc_read_d G n a b :=
    fun ⟨m, hm, s, hs, he⟩ => ⟨m, hm, s, fi s hs, he⟩
  refine_pack ⟨h, U, G, ⟨hu, hU G (by simp), ?_⟩, r, (hg r).mpr (Or.inr rfl), hr⟩
  intro s hsg
  rcases (hg s).mp hsg with hs | rfl
  · obtain_dep ⟨n, hn, a, ha, b, hb, he, ho, hs⟩ := hf.row s hs
    exact_pack ⟨n, ai n hn, a, ai a ha, b, ai b hb, he, ho, po_step_mono_l ai (read n) hs⟩
  · exact_pack ⟨h, hU h (by simp), c, hU c (by simp), d, hU d (by simp), hr, hn, po_step_mono_l ti (read h) hs⟩

theoremₛ po_close_l (hM) {T c d : M.Domain} (hs : Po_step_d T Po_lt_d c d) : Po_lt_d c d := by
  let hKP := (KPi.models_iff_l.mp hM).1
  have base (hs : Po_step_d T (fun _ _ => False) c d) : Po_lt_d c d := by
    obtainₛ F, he := ⟪∅[M]⟫
    obtain_dep ⟨A, ha, hA⟩ := pc_cover_l hM [F]
    exact po_extend_l hM ⟨ha, hA F (by simp), fun r hr => (he r hr).elim⟩ (KP.n0_empty_l he)
      (po_step_mono_l (fun _ h => h) (fun _ _ h => h.elim) hs)
  rcases hs with hl | ht | ⟨k, a, ha, b, hb, e, he, x, hx, y, hy, z, hz, hc, hd, hs⟩
  · exact base (Or.inl hl)
  · exact base (Or.inr (Or.inl ht))
  have lift (p q : M.Domain) (hpq : Po_lt_d p q)
      (hh : Po_lex_d (fun i j => i = p ∧ j = q) a b e x y z) : Po_lt_d c d := by
    obtain_dep ⟨n, A, F, hf, hpq⟩ := hpq
    obtainₛ s, hs := ⟪succₛ(n)⟫
    have hn := (hf.at_l hpq).2.2.2.1
    apply po_extend_l hM hf (KP.n0_succ_l hKP.1 hn hs)
    exact po_step_mono_l (fun _ h => h)
      (fun i j ⟨hi, hj⟩ => ⟨n, hs.predecessor_mem, hi.symm ▸ hj.symm ▸ hpq⟩)
      (Or.inr (Or.inr ⟨k, a, ha, b, hb, e, he, x, hx, y, hy, z, hz, hc, hd, hh⟩))
  rcases hs with h | ⟨h, g | ⟨g, f⟩⟩
  · exact lift a x h (Or.inl ⟨rfl, rfl⟩)
  · exact lift b y g (Or.inr ⟨h, Or.inl ⟨rfl, rfl⟩⟩)
  · exact lift e z f (Or.inr ⟨h, Or.inr ⟨g, rfl, rfl⟩⟩)

theoremₛ po_unfold_l {c d : M.Domain} (h : Po_lt_d c d) : ∃ T, Po_step_d T Po_lt_d c d := by
  obtain_dep ⟨n, T, F, hf, hc⟩ := h
  exact ⟨T, po_step_mono_l (fun _ h => h)
    (fun _ _ ⟨m, hm⟩ => ⟨m, T, F, hf, hm.2⟩) (hf.at_l hc).2.2.2.2⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Construction

section _merged_1_Equations
/-! # 比较关系的四条构造方程 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

theoremₛ po_leaf_mono_l {T U c a} (ht : M.MemberSubset T U) : Pc_leaf_d T c a → Pc_leaf_d U c a :=
  fun ⟨e, he, h⟩ => ⟨e, ht e he, h⟩

theoremₛ po_node_mono_l {T U c a b d} {k} (ht) :
    Pc_node_d k T c a b d → Pc_node_d k U c a b d :=
  fun ⟨t, htt, v, hv, h⟩ => ⟨t, ht t htt, v, ht v hv, h⟩

private theoremₛ tag_l (hKP : M.Models KP) {i j} {c d t s a b t' s' x y}
    (ht : Num_d i t) (hs : Num_d j s) (hc : KPair_d M c t a) (hd : KPair_d M d s b)
    (hx : KPair_d M c t' x) (hy : KPair_d M d s' y) (h : M.mem t' s') : i < j := by
  obtain ⟨rfl, _⟩ := kpair_injective_l M hx hc
  obtain ⟨rfl, _⟩ := kpair_injective_l M hy hd
  balance [Iff.mp, num_lt_iff_l]

theoremₛ po_leaf_iff_l (hM : M.Models KPi) {A B c d a b}
    (hc : Pc_leaf_d A c a) (hd : Pc_leaf_d B d b) : Po_lt_d c d ↔ M.mem a b := by
  let hKP := (KPi.models_iff_l.mp hM).1
  constructor
  · intro h
    rcases po_unfold_l h with ⟨_, ⟨x, _, y, _, hx, hy, h⟩ | ⟨t, _, s, _, x, _, y, _, hx, hy, h⟩ |
      ⟨k, x, _, y, _, z, _, p, _, q, _, r, _, hx, _, _⟩⟩
    · exact pc_leaf_inj_l hx hc ▸ pc_leaf_inj_l hy hd ▸ h
    · obtain_dep ⟨e, _, he, hec⟩ := hc
      obtain_dep ⟨f, _, hf, hfd⟩ := hd
      exact (Nat.lt_irrefl 0 (tag_l hKP he hf hec hfd hx hy h)).elim
    · exact (pc_leaf_node_false_l hKP hc hx).elim
  · intro h
    obtain_dep ⟨T, ht, hT⟩ := pc_cover_l hM [A, B, a, b]
    simp only [List.forall_mem_cons] at hT
    obtain_dep ⟨hA, hB, ha, hb, _⟩ := hT
    exact po_close_l hM (.inl ⟨a, ha, b, hb, po_leaf_mono_l (ht A hA) hc, po_leaf_mono_l (ht B hB) hd, h⟩)

theoremₛ po_leaf_node_l (hM) {A B c d a x y z} {k}
    (hc) (hd : Pc_node_d k B d x y z) : Po_lt_d c d := by
  obtain_dep ⟨e, he, hn, hp⟩ := hc
  obtain_dep ⟨t, htt, v, hv, ho, _, hq⟩ := hd
  obtain_dep ⟨T, ht, hT⟩ := pc_cover_l hM [A, B, a]
  simp only [List.forall_mem_cons] at hT
  exact po_close_l hM (.inr (.inl ⟨e, ht A hT.1 e he, t, ht B hT.2.1 t htt,
    a, hT.2.2.1, v, ht B hT.2.1 v hv, hp, hq, num_lt_l (KPi.models_iff_l.mp hM).1.1 hn ho (pc_tag_pos_l k)⟩))

theoremₛ po_node_leaf_false_l (hKP) {A B c d a x y z : M.Domain} {k}
    (hc : Pc_node_d k A c x y z) (hd : Pc_leaf_d B d a) : ¬ Po_lt_d c d := by
  intro h
  obtain_dep ⟨T, h⟩ := po_unfold_l h
  rcases h with ⟨p, _, q, _, hp, _, _⟩ | ⟨t, _, s, _, p, _, q, _, hp, hq, h⟩ |
    ⟨l, p, _, q, _, r, _, u, _, v, _, w, _, _, hq, _⟩
  · balance [pc_leaf_node_false_l]
  · obtain_dep ⟨t', _, v, _, ht, _, he⟩ := hc
    obtain_dep ⟨s', _, hs, hf⟩ := hd
    balance [Nat.not_lt_zero, tag_l]
  · balance [pc_leaf_node_false_l]

theoremₛ po_node_iff_l (hM) {A B c d a b e x y z : M.Domain} {k l}
    (hc : Pc_node_d k A c a b e) (hd : Pc_node_d l B d x y z) :
    Po_lt_d c d ↔ pc_tag_l k < pc_tag_l l ∨ (k = l ∧ Po_lex_d Po_lt_d a b e x y z) := by
  let hKP := (KPi.models_iff_l.mp hM).1
  constructor
  · intro h
    rcases po_unfold_l h with ⟨_, ⟨p, _, q, _, hp, _, _⟩ | ⟨t, _, s, _, p, _, q, _, hp, hq, h⟩ |
      ⟨j, a', _, b', _, e', _, x', _, y', _, z', _, hp, hq, h⟩⟩
    · exact (pc_leaf_node_false_l hKP hp hc).elim
    · obtain_dep ⟨t', _, v, _, ht, _, he⟩ := hc
      obtain_dep ⟨s', _, w, _, hs, _, hf⟩ := hd
      exact Or.inl (tag_l hKP ht hs he hf hp hq h)
    · obtain_dep ⟨u, ha, hb, he⟩ := pc_node_inj_l hKP hp hc
      obtain_dep ⟨v, hx, hy, hz⟩ := pc_node_inj_l hKP hq hd
      exact .inr ⟨u.symm.trans v, ha ▸ hb ▸ he ▸ hx ▸ hy ▸ hz ▸ h⟩
  · rintro (h | ⟨rfl, h⟩)
    · obtain_dep ⟨t, ht, v, hv, ho, _, hp⟩ := hc
      obtain_dep ⟨s, hs, w, hw, hn, _, hq⟩ := hd
      obtain_dep ⟨T, hT, hU⟩ := pc_cover_l hM [A, B]
      simp only [List.forall_mem_cons] at hU
      exact po_close_l hM (.inr (.inl ⟨t, hT A hU.1 t ht, s, hT B hU.2.1 s hs,
        v, hT A hU.1 v hv, w, hT B hU.2.1 w hw, hp, hq, num_lt_l hKP.1 ho hn h⟩))
    · obtain_dep ⟨T, ht, hT⟩ := pc_cover_l hM [A, B, a, b, e, x, y, z]
      simp only [List.forall_mem_cons] at hT
      obtain_dep ⟨hA, hB, ha, hb, he, hx, hy, hz, _⟩ := hT
      exact po_close_l hM (.inr (.inr ⟨k, a, ha, b, hb, e, he, x, hx, y, hy, z, hz,
        po_node_mono_l (ht A hA) hc, po_node_mono_l (ht B hB) hd, h⟩))

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Equations

section _merged_2_Linear
/-! # 合法构造码上的严格线序

三条序律分别对模型内部语法高度作成员归纳；不要求模型外部良基。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

variable (hKP : M.Models KP) in
set_predicate existing Ps_valid_d / ps_valid_m (c) in M using hKP :=
  ⟪∃ h, ps_rank_formula_l(h, c)⟫

theoremₛ ps_rank_unfold_l {n c} (hc : Ps_rank_d n c) :
    (∃ T a, Pc_leaf_d T c a ∧ M.IsOrdinal a) ∨
      ∃ T k a b d, Pc_node_d k T c a b d ∧
        (∃ m, M.mem m n ∧ Ps_rank_d m a) ∧ (∃ m, M.mem m n ∧ Ps_rank_d m b) ∧
          (∃ m, M.mem m n ∧ Ps_rank_d m d) := by
  obtain_dep ⟨T, F, hf, hc⟩ := hc
  have child {d} (h : Ps_read_d F n d) : ∃ m, M.mem m n ∧ Ps_rank_d m d :=
    h.imp (fun m hm => ⟨hm.1, T, F, hf, hm.2⟩)
  rcases (hf.at_l hc).2.2.2 with ⟨a, _, h, ha⟩ | ⟨k, a, _, b, _, d, _, h, ha, hb, hd⟩
  · exact Or.inl ⟨T, a, h, ha⟩
  · exact Or.inr ⟨T, k, a, b, d, h, child ha, child hb, child hd⟩

theoremₛ ps_valid_unfold_l {c} (hc : Ps_valid_d c) :
    (∃ T a, Pc_leaf_d T c a ∧ M.IsOrdinal a) ∨
      ∃ T k a b d, Pc_node_d k T c a b d ∧ Ps_valid_d a ∧ Ps_valid_d b ∧ Ps_valid_d d := by
  obtain_dep ⟨n, hn⟩ := hc
  rcases ps_rank_unfold_l hn with h | ⟨T, k, a, b, d, h, ha, hb, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨T, k, a, b, d, h, ha.imp (fun _ h => h.2), hb.imp (fun _ h => h.2), hd.imp (fun _ h => h.2)⟩

theoremₛ po_irrefl_l (hM : M.Models KPi) {c} (hc) : ¬ Po_lt_d c c := by
  obtain_dep ⟨hKP, hi⟩ := KPi.models_iff_l.mp hM
  obtain_dep ⟨n, hn⟩ := hc
  -- 内部归纳公式用 P → ⊥ 表达 ¬P。
  let φ : UnarySchema 0 := { code := closedₛ .forallE (.imp (ps_rank_m (.bound 1) .newest) (.imp (po_lt_m .newest .newest) .falsum)) }
  have hφ h : φ.denote (jh_env_l n) h ↔ ∀ c, Ps_rank_d h c → ¬ Po_lt_d c c := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      ps_rank_formula_l hKP, Formula.satisfies_falsum_iff, po_lt_formula_l hKP]; rfl
  refine (hφ n).mp (hi φ (jh_env_l n) ?_ n) c hn
  intro h ih
  refine (hφ h).mpr fun c hc lt => ?_
  have child {a} (ha : ∃ m, M.mem m h ∧ Ps_rank_d m a) :=
    ha.elim fun m hm => (hφ m).mp (ih m hm.1) a hm.2
  rcases ps_rank_unfold_l hc with ⟨_, a, hc, _⟩ | ⟨_, k, a, b, d, hc, ha, hb, hd⟩
  · exact KP.mem_irrefl_d hKP a ((po_leaf_iff_l hM hc hc).mp lt)
  · exact ((po_node_iff_l hM hc hc).mp lt).elim (Nat.lt_irrefl _)
      fun h => h.2.elim (child ha) fun h => h.2.elim (child hb) fun h => child hd h.2

theoremₛ po_compare_l (hM) {c d} (hc) (hd : Ps_valid_d d) :
    c = d ∨ Po_lt_d c d ∨ Po_lt_d d c := by
  obtain_dep ⟨hKP, hi⟩ := KPi.models_iff_l.mp hM
  obtain_dep ⟨n, hn⟩ := hc
  let φ : UnarySchema 0 := { code := closedₛ .forallE (.imp (ps_rank_m (.bound 1) .newest)
    (.forallE (.imp (ps_valid_m .newest) (.disj (Formula.extensionalEq (.bound 1) .newest)
      (.disj (po_lt_m (.bound 1) .newest) (po_lt_m .newest (.bound 1))))))) }
  have hφ h : φ.denote (jh_env_l n) h ↔ ∀ c, Ps_rank_d h c → ∀ d, Ps_valid_d d →
      c = d ∨ Po_lt_d c d ∨ Po_lt_d d c := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      ps_rank_formula_l hKP, ps_valid_sat_l hKP, Formula.satisfies_disj_iff,
      Formula.satisfies_extensionalEq_iff_eq hKP.1, po_lt_formula_l hKP]; rfl
  refine (hφ n).mp (hi φ (jh_env_l n) ?_ n) c hn d hd
  intro h ih
  refine (hφ h).mpr fun c hc d hd => ?_
  have child {a x} (ha : ∃ m, M.mem m h ∧ Ps_rank_d m a) (hx : Ps_valid_d x) :=
    ha.elim fun m hm => (hφ m).mp (ih m hm.1) a hm.2 x hx
  rcases ps_rank_unfold_l hc with ⟨T, a, hc, ha⟩ | ⟨T, k, a, b, e, hc, ha, hb, he⟩ <;>
    rcases ps_valid_unfold_l hd with ⟨U, x, hd, hx⟩ | ⟨U, l, x, y, z, hd, hx, hy, hz⟩
  · exact (KP.ordinal_trichotomy_l hKP ha hx).imp
      (fun eq => pc_leaf_unique_l hKP.1 hc (eq.symm ▸ hd))
      (Or.imp (po_leaf_iff_l hM hc hd).mpr (po_leaf_iff_l hM hd hc).mpr)
  · exact .inr (.inl (po_leaf_node_l hM hc hd))
  · exact .inr (.inr (po_leaf_node_l hM hd hc))
  · refine Or.imp id (Or.imp (po_node_iff_l hM hc hd).mpr (po_node_iff_l hM hd hc).mpr) ?_
    rcases Nat.lt_trichotomy (pc_tag_l k) (pc_tag_l l) with h | h | h
    · exact .inr (.inl (.inl h))
    · -- 标签相同，按字典序比较三个子码。
      have tag := pc_tag_inj_l h
      refine Or.imp id (Or.imp (fun h => Or.inr ⟨tag, h⟩) (fun h => Or.inr ⟨tag.symm, h⟩)) ?_
      rcases child ha hx with u | h
      · rcases child hb hy with v | h
        · rcases child he hz with w | h
          · exact .inl (pc_node_unique_l hKP.1 hc (tag.symm ▸ u.symm ▸ v.symm ▸ w.symm ▸ hd))
          · exact .inr (h.imp (fun lt => Or.inr ⟨u, .inr ⟨v, lt⟩⟩)
              (fun gt => Or.inr ⟨u.symm, .inr ⟨v.symm, gt⟩⟩))
        · exact .inr (h.imp (fun lt => Or.inr ⟨u, .inl lt⟩) (fun gt => Or.inr ⟨u.symm, .inl gt⟩))
      · exact .inr (h.imp Or.inl Or.inl)
    · exact .inr (.inr (.inl h))

theoremₛ po_trans_l (hM) {c d e}
    (hc hd) (he : Ps_valid_d e) (hcd : Po_lt_d c d) (hde : Po_lt_d d e) : Po_lt_d c e := by
  obtain_dep ⟨hKP, hi⟩ := KPi.models_iff_l.mp hM
  obtain_dep ⟨n, hn⟩ := hc
  let φ : UnarySchema 0 := { code := closedₛ .forallE (.imp (ps_rank_m (.bound 1) .newest)
    (.forallE (.forallE (.imp (ps_valid_m (.bound 1)) (.imp (ps_valid_m .newest)
      (.imp (po_lt_m (.bound 2) (.bound 1)) (.imp (po_lt_m (.bound 1) .newest) (po_lt_m (.bound 2) .newest)))))))) }
  have hφ h : φ.denote (jh_env_l n) h ↔ ∀ c, Ps_rank_d h c → ∀ d e,
      Ps_valid_d d → Ps_valid_d e → Po_lt_d c d → Po_lt_d d e → Po_lt_d c e := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      ps_rank_formula_l hKP, ps_valid_sat_l hKP, po_lt_formula_l hKP]; rfl
  refine (hφ n).mp (hi φ (jh_env_l n) ?_ n) c hn d e hd he hcd hde
  intro h ih
  refine (hφ h).mpr fun c hc d e hd he hcd hde => ?_
  have child {a x p} (ha : ∃ m, M.mem m h ∧ Ps_rank_d m a) (hx : Ps_valid_d x) (hp : Ps_valid_d p) :=
    ha.elim fun m hm => (hφ m).mp (ih m hm.1) a hm.2 x p hx hp
  rcases ps_rank_unfold_l hc with ⟨_, a, hc, _⟩ | ⟨_, k, a, b, f, hc, ha, hb, hf⟩
  · rcases ps_valid_unfold_l he with ⟨_, _, he, hp⟩ | ⟨_, _, _, _, _, he, _⟩
    · rcases ps_valid_unfold_l hd with ⟨_, x, hd, _⟩ | ⟨_, _, _, _, _, hd, _⟩
      · exact (po_leaf_iff_l hM hc he).mpr (by balance [hp.transitive, Iff.mp, po_leaf_iff_l])
      · exact (po_node_leaf_false_l hKP hd he hde).elim
    · exact po_leaf_node_l hM hc he
  · rcases ps_valid_unfold_l hd with ⟨_, _, hd, _⟩ | ⟨_, l, x, y, z, hd, hx, hy, hz⟩
    · exact (po_node_leaf_false_l hKP hc hd hcd).elim
    rcases ps_valid_unfold_l he with ⟨_, _, he, _⟩ | ⟨_, j, p, q, r, he, hp, hq, hr⟩
    · exact (po_node_leaf_false_l hKP hd he hde).elim
    apply (po_node_iff_l hM hc he).mpr
    rcases (po_node_iff_l hM hc hd).mp hcd with h | ⟨u, h⟩ <;>
      rcases (po_node_iff_l hM hd he).mp hde with g | ⟨v, g⟩
    · exact .inl (Nat.lt_trans h g)
    · exact .inl (v ▸ h)
    · exact .inl (u.symm ▸ g)
    · exact .inr ⟨u.trans v, by balance [po_lex_trans_l, child]⟩

theoremₛ po_asymm_l (hM) {c d} (hc hd)
    (h : Po_lt_d c d) : ¬ Po_lt_d d c := fun g => po_irrefl_l hM hc (po_trans_l hM hc hd hc h g)

end YesMetaZFC.SetTheory.InnerModel
end _merged_2_Linear
