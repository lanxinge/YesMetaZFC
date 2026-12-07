import YesMetaZFC.SetTheory.InnerModel.ProofCode.Order.Certificate
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_Construction
/-! # 比较证书的拼接与展开 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem po_extend_l (hM : M.Models KPi) {A T F h c d : M.Domain}
    (hf : Po_cert_d F A) (hn : KP.N0_d h) (hs : Po_step_d T (Pc_read_d F h) c d) : Po_lt_d c d := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨r, hr⟩ := pc_triple_exists_l hKP h c d
  obtain_dep ⟨G, hg⟩ := KP.exists_insert hKP F r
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

theorem po_close_l (hM : M.Models KPi) {T c d : M.Domain} (hs : Po_step_d T Po_lt_d c d) : Po_lt_d c d := by
  let hKP := (KPi.models_iff_l.mp hM).1
  have base (hs : Po_step_d T (fun _ _ => False) c d) : Po_lt_d c d := by
    obtain_dep ⟨F, he⟩ := KP.exists_empty hKP
    obtain_dep ⟨A, ha, hA⟩ := pc_cover_l hM [F]
    exact po_extend_l hM ⟨ha, hA F (by simp), fun r hr => (he r hr).elim⟩ (KP.n0_empty_l he)
      (po_step_mono_l (fun _ h => h) (fun _ _ h => h.elim) hs)
  rcases hs with hl | ht | ⟨k, a, ha, b, hb, e, he, x, hx, y, hy, z, hz, hc, hd, hs⟩
  · exact base (Or.inl hl)
  · exact base (Or.inr (Or.inl ht))
  have lift (p q : M.Domain) (hpq : Po_lt_d p q)
      (hh : Po_lex_d (fun i j => i = p ∧ j = q) a b e x y z) : Po_lt_d c d := by
    obtain_dep ⟨n, A, F, hf, hpq⟩ := hpq
    obtain_dep ⟨s, hs⟩ := KP.exists_successor hKP n
    have hn := (hf.at_l hpq).2.2.2.1
    apply po_extend_l hM hf (KP.n0_succ_l hKP.1 hn hs)
    exact po_step_mono_l (fun _ h => h)
      (fun i j ⟨hi, hj⟩ => ⟨n, hs.predecessor_mem, hi.symm ▸ hj.symm ▸ hpq⟩)
      (Or.inr (Or.inr ⟨k, a, ha, b, hb, e, he, x, hx, y, hy, z, hz, hc, hd, hh⟩))
  rcases hs with h | ⟨h, g | ⟨g, f⟩⟩
  · exact lift a x h (Or.inl ⟨rfl, rfl⟩)
  · exact lift b y g (Or.inr ⟨h, Or.inl ⟨rfl, rfl⟩⟩)
  · exact lift e z f (Or.inr ⟨h, Or.inr ⟨g, rfl, rfl⟩⟩)

theorem po_unfold_l {c d : M.Domain} (h : Po_lt_d c d) : ∃ T, Po_step_d T Po_lt_d c d := by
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

theorem po_leaf_mono_l {T U c a : M.Domain} (ht : M.MemberSubset T U) : Pc_leaf_d T c a → Pc_leaf_d U c a :=
  fun ⟨e, he, h⟩ => ⟨e, ht e he, h⟩

theorem po_node_mono_l {T U c a b d : M.Domain} {k} (ht : M.MemberSubset T U) :
    Pc_node_d k T c a b d → Pc_node_d k U c a b d :=
  fun ⟨t, htt, v, hv, h⟩ => ⟨t, ht t htt, v, ht v hv, h⟩

private theorem tag_l (hKP : M.Models KP) {i j : Nat} {c d t s a b t' s' x y : M.Domain}
    (ht : Num_d i t) (hs : Num_d j s) (hc : KPair_d M c t a) (hd : KPair_d M d s b)
    (hx : KPair_d M c t' x) (hy : KPair_d M d s' y) (h : M.mem t' s') : i < j := by
  obtain ⟨rfl, _⟩ := kpair_injective_l M hx hc
  obtain ⟨rfl, _⟩ := kpair_injective_l M hy hd
  exact (num_lt_iff_l hKP ht hs).mp h

theorem po_leaf_iff_l (hM : M.Models KPi) {A B c d a b : M.Domain}
    (hc : Pc_leaf_d A c a) (hd : Pc_leaf_d B d b) : Po_lt_d c d ↔ M.mem a b := by
  let hKP := (KPi.models_iff_l.mp hM).1
  constructor
  · intro h
    obtain_dep ⟨T, h⟩ := po_unfold_l h
    rcases h with ⟨x, _, y, _, hx, hy, h⟩ | ⟨t, _, s, _, x, _, y, _, hx, hy, h⟩ |
      ⟨k, x, _, y, _, z, _, p, _, q, _, r, _, hx, _, _⟩
    · exact (pc_leaf_inj_l hx hc) ▸ (pc_leaf_inj_l hy hd) ▸ h
    · obtain_dep ⟨e, _, he, hec⟩ := hc
      obtain_dep ⟨f, _, hf, hfd⟩ := hd
      exact (Nat.lt_irrefl 0 (tag_l hKP he hf hec hfd hx hy h)).elim
    · exact (pc_leaf_node_false_l hKP hc hx).elim
  · intro h
    obtain_dep ⟨T, ht, hT⟩ := pc_cover_l hM [A, B, a, b]
    exact po_close_l hM (Or.inl ⟨a, hT a (by simp), b, hT b (by simp),
      po_leaf_mono_l (ht A (hT A (by simp))) hc, po_leaf_mono_l (ht B (hT B (by simp))) hd, h⟩)

theorem po_leaf_node_l (hM : M.Models KPi) {A B c d a x y z : M.Domain} {k}
    (hc : Pc_leaf_d A c a) (hd : Pc_node_d k B d x y z) : Po_lt_d c d := by
  obtain_dep ⟨e, he, hn, hp⟩ := hc
  obtain_dep ⟨t, htt, v, hv, ho, _, hq⟩ := hd
  obtain_dep ⟨T, ht, hT⟩ := pc_cover_l hM [A, B, a]
  exact po_close_l hM (Or.inr (Or.inl ⟨e, ht A (hT A (by simp)) e he,
    t, ht B (hT B (by simp)) t htt, a, hT a (by simp), v, ht B (hT B (by simp)) v hv,
      hp, hq, num_lt_l (KPi.models_iff_l.mp hM).1.1 hn ho (pc_tag_pos_l k)⟩))

theorem po_node_leaf_false_l (hKP : M.Models KP) {A B c d a x y z : M.Domain} {k}
    (hc : Pc_node_d k A c x y z) (hd : Pc_leaf_d B d a) : ¬ Po_lt_d c d := by
  intro h
  obtain_dep ⟨T, h⟩ := po_unfold_l h
  rcases h with ⟨p, _, q, _, hp, _, _⟩ | ⟨t, _, s, _, p, _, q, _, hp, hq, h⟩ |
    ⟨l, p, _, q, _, r, _, u, _, v, _, w, _, _, hq, _⟩
  · exact pc_leaf_node_false_l hKP hp hc
  · obtain_dep ⟨t', _, v, _, ht, _, he⟩ := hc
    obtain_dep ⟨s', _, hs, hf⟩ := hd
    exact Nat.not_lt_zero _ (tag_l hKP ht hs he hf hp hq h)
  · exact pc_leaf_node_false_l hKP hd hq

theorem po_node_iff_l (hM : M.Models KPi) {A B c d a b e x y z : M.Domain} {k l}
    (hc : Pc_node_d k A c a b e) (hd : Pc_node_d l B d x y z) :
    Po_lt_d c d ↔ pc_tag_l k < pc_tag_l l ∨ (k = l ∧ Po_lex_d Po_lt_d a b e x y z) := by
  let hKP := (KPi.models_iff_l.mp hM).1
  constructor
  · intro h
    obtain_dep ⟨T, h⟩ := po_unfold_l h
    rcases h with ⟨p, _, q, _, hp, _, _⟩ | ⟨t, _, s, _, p, _, q, _, hp, hq, h⟩ |
      ⟨j, a', _, b', _, e', _, x', _, y', _, z', _, hp, hq, h⟩
    · exact (pc_leaf_node_false_l hKP hp hc).elim
    · obtain_dep ⟨t', _, v, _, ht, _, he⟩ := hc
      obtain_dep ⟨s', _, w, _, hs, _, hf⟩ := hd
      exact Or.inl (tag_l hKP ht hs he hf hp hq h)
    · obtain_dep ⟨rfl, rfl, rfl, rfl⟩ := pc_node_inj_l hKP hp hc
      obtain_dep ⟨rfl, rfl, rfl, rfl⟩ := pc_node_inj_l hKP hq hd
      exact Or.inr ⟨rfl, h⟩
  · rintro (h | ⟨rfl, h⟩)
    · obtain_dep ⟨t, ht, v, hv, ho, _, hp⟩ := hc
      obtain_dep ⟨s, hs, w, hw, hn, _, hq⟩ := hd
      obtain_dep ⟨T, hT, hU⟩ := pc_cover_l hM [A, B]
      have ai := hT A (hU A (by simp))
      have bi := hT B (hU B (by simp))
      exact po_close_l hM (Or.inr (Or.inl ⟨t, ai t ht, s, bi s hs, v, ai v hv, w, bi w hw,
        hp, hq, num_lt_l hKP.1 ho hn h⟩))
    · obtain_dep ⟨T, ht, hT⟩ := pc_cover_l hM [A, B, a, b, e, x, y, z]
      exact po_close_l hM (Or.inr (Or.inr ⟨k, a, hT a (by simp), b, hT b (by simp), e, hT e (by simp),
        x, hT x (by simp), y, hT y (by simp), z, hT z (by simp),
        po_node_mono_l (ht A (hT A (by simp))) hc, po_node_mono_l (ht B (hT B (by simp))) hd, h⟩))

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

theorem ps_rank_unfold_l {n c : M.Domain} (hc : Ps_rank_d n c) :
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

theorem ps_valid_unfold_l {c : M.Domain} (hc : Ps_valid_d c) :
    (∃ T a, Pc_leaf_d T c a ∧ M.IsOrdinal a) ∨
      ∃ T k a b d, Pc_node_d k T c a b d ∧ Ps_valid_d a ∧ Ps_valid_d b ∧ Ps_valid_d d := by
  obtain_dep ⟨n, hn⟩ := hc
  rcases ps_rank_unfold_l hn with h | ⟨T, k, a, b, d, h, ha, hb, hd⟩
  · exact Or.inl h
  · exact Or.inr ⟨T, k, a, b, d, h, ha.imp (fun _ h => h.2), hb.imp (fun _ h => h.2), hd.imp (fun _ h => h.2)⟩

theorem po_irrefl_l (hM : M.Models KPi) {c : M.Domain} (hc : Ps_valid_d c) : ¬ Po_lt_d c c := by
  obtain_dep ⟨hKP, hi⟩ := KPi.models_iff_l.mp hM
  obtain_dep ⟨n, hn⟩ := hc
  let φ : UnarySchema 0 := { code := closedₛ .forallE (.imp (ps_rank_m (.bound 1) .newest) (.neg (po_lt_m .newest .newest))) }
  have hφ h : φ.denote (jh_env_l n) h ↔ ∀ c, Ps_rank_d h c → ¬ Po_lt_d c c := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      ps_rank_formula_l hKP, Formula.satisfies_neg_iff, po_lt_formula_l hKP]; rfl
  apply (hφ n).mp (hi φ (jh_env_l n) ?_ n) c hn
  intro h ih
  apply (hφ h).mpr
  intro c hc
  have child {a} (ha : ∃ m, M.mem m h ∧ Ps_rank_d m a) : ¬ Po_lt_d a a :=
    ha.elim fun m hm => (hφ m).mp (ih m hm.1) a hm.2
  rcases ps_rank_unfold_l hc with ⟨T, a, hc, _⟩ | ⟨T, k, a, b, d, hc, ha, hb, hd⟩
  · exact fun h => KP.mem_irrefl_d hKP a ((po_leaf_iff_l hM hc hc).mp h)
  · intro h
    rcases (po_node_iff_l hM hc hc).mp h with h | ⟨_, h⟩
    · exact Nat.lt_irrefl _ h
    · exact h.elim (child ha) (fun h => h.2.elim (child hb) (fun h => child hd h.2))

theorem po_compare_l (hM : M.Models KPi) {c d : M.Domain} (hc : Ps_valid_d c) (hd : Ps_valid_d d) :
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
  apply (hφ n).mp (hi φ (jh_env_l n) ?_ n) c hn d hd
  intro h ih
  apply (hφ h).mpr
  intro c hc d hd
  have child {a x} (ha : ∃ m, M.mem m h ∧ Ps_rank_d m a) (hx : Ps_valid_d x) :
      a = x ∨ Po_lt_d a x ∨ Po_lt_d x a := ha.elim fun m hm => (hφ m).mp (ih m hm.1) a hm.2 x hx
  rcases ps_rank_unfold_l hc with ⟨T, a, hc, ha⟩ | ⟨T, k, a, b, e, hc, ha, hb, he⟩ <;>
    rcases ps_valid_unfold_l hd with ⟨U, x, hd, hx⟩ | ⟨U, l, x, y, z, hd, hx, hy, hz⟩
  · rcases Structure.IsOrdinal.trichotomy hKP.1 ha hx (KP.difference_exists_d hKP)
      (KP.intersection_exists_d hKP a x) with h | h | h
    · have h := hKP.1.eq_of_same_members a x h; subst x
      exact Or.inl (pc_leaf_unique_l hKP.1 hc hd)
    · exact Or.inr (Or.inl ((po_leaf_iff_l hM hc hd).mpr h))
    · exact Or.inr (Or.inr ((po_leaf_iff_l hM hd hc).mpr h))
  · exact Or.inr (Or.inl (po_leaf_node_l hM hc hd))
  · exact Or.inr (Or.inr (po_leaf_node_l hM hd hc))
  · rcases Nat.lt_trichotomy (pc_tag_l k) (pc_tag_l l) with h | h | h
    · exact Or.inr (Or.inl ((po_node_iff_l hM hc hd).mpr (Or.inl h)))
    · have h := pc_tag_inj_l h; subst l
      rcases child ha hx with h | h | h
      · subst x
        rcases child hb hy with h | h | h
        · subst y
          rcases child he hz with h | h | h
          · subst z; exact Or.inl (pc_node_unique_l hKP.1 hc hd)
          · exact Or.inr (Or.inl ((po_node_iff_l hM hc hd).mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩⟩)))
          · exact Or.inr (Or.inr ((po_node_iff_l hM hd hc).mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inr ⟨rfl, h⟩⟩⟩)))
        · exact Or.inr (Or.inl ((po_node_iff_l hM hc hd).mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h⟩⟩)))
        · exact Or.inr (Or.inr ((po_node_iff_l hM hd hc).mpr (Or.inr ⟨rfl, Or.inr ⟨rfl, Or.inl h⟩⟩)))
      · exact Or.inr (Or.inl ((po_node_iff_l hM hc hd).mpr (Or.inr ⟨rfl, Or.inl h⟩)))
      · exact Or.inr (Or.inr ((po_node_iff_l hM hd hc).mpr (Or.inr ⟨rfl, Or.inl h⟩)))
    · exact Or.inr (Or.inr ((po_node_iff_l hM hd hc).mpr (Or.inl h)))

theorem po_trans_l (hM : M.Models KPi) {c d e : M.Domain}
    (hc : Ps_valid_d c) (hd : Ps_valid_d d) (he : Ps_valid_d e) (hcd : Po_lt_d c d) (hde : Po_lt_d d e) : Po_lt_d c e := by
  obtain_dep ⟨hKP, hi⟩ := KPi.models_iff_l.mp hM
  obtain_dep ⟨n, hn⟩ := hc
  let φ : UnarySchema 0 := { code := closedₛ .forallE (.imp (ps_rank_m (.bound 1) .newest)
    (.forallE (.forallE (.imp (.conj (ps_valid_m (.bound 1)) (ps_valid_m .newest))
      (.imp (po_lt_m (.bound 2) (.bound 1)) (.imp (po_lt_m (.bound 1) .newest) (po_lt_m (.bound 2) .newest))))))) }
  have hφ h : φ.denote (jh_env_l n) h ↔ ∀ c, Ps_rank_d h c → ∀ d e,
      Ps_valid_d d ∧ Ps_valid_d e → Po_lt_d c d → Po_lt_d d e → Po_lt_d c e := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      ps_rank_formula_l hKP, Formula.satisfies_conj_iff, ps_valid_sat_l hKP, po_lt_formula_l hKP]; rfl
  apply (hφ n).mp (hi φ (jh_env_l n) ?_ n) c hn d e ⟨hd, he⟩ hcd hde
  intro h ih
  apply (hφ h).mpr
  intro c hc d e ⟨hd, he⟩ hcd hde
  have child {a x p} (ha : ∃ m, M.mem m h ∧ Ps_rank_d m a) (hx : Ps_valid_d x) (hp : Ps_valid_d p) :
      Po_lt_d a x → Po_lt_d x p → Po_lt_d a p := ha.elim fun m hm => (hφ m).mp (ih m hm.1) a hm.2 x p ⟨hx, hp⟩
  rcases ps_rank_unfold_l hc with ⟨T, a, hc, _⟩ | ⟨T, k, a, b, f, hc, ha, hb, hf⟩ <;>
    rcases ps_valid_unfold_l hd with ⟨U, x, hd, _⟩ | ⟨U, l, x, y, z, hd, hx, hy, hz⟩ <;>
    rcases ps_valid_unfold_l he with ⟨V, p, he, hp⟩ | ⟨V, j, p, q, r, he, hp, hq, hr⟩
  · exact (po_leaf_iff_l hM hc he).mpr (hp.transitive x ((po_leaf_iff_l hM hd he).mp hde) a ((po_leaf_iff_l hM hc hd).mp hcd))
  · exact po_leaf_node_l hM hc he
  · exact (po_node_leaf_false_l hKP hd he hde).elim
  · exact po_leaf_node_l hM hc he
  · exact (po_node_leaf_false_l hKP hc hd hcd).elim
  · exact (po_node_leaf_false_l hKP hc hd hcd).elim
  · exact (po_node_leaf_false_l hKP hd he hde).elim
  · apply (po_node_iff_l hM hc he).mpr
    rcases (po_node_iff_l hM hc hd).mp hcd with h | ⟨rfl, h⟩ <;>
      rcases (po_node_iff_l hM hd he).mp hde with g | ⟨rfl, g⟩
    · exact Or.inl (Nat.lt_trans h g)
    · exact Or.inl h
    · exact Or.inl g
    · exact Or.inr ⟨rfl, po_lex_trans_l (child ha hx hp) (child hb hy hq) (child hf hz hr) h g⟩

theorem po_asymm_l (hM : M.Models KPi) {c d : M.Domain} (hc : Ps_valid_d c) (hd : Ps_valid_d d)
    (h : Po_lt_d c d) : ¬ Po_lt_d d c := fun g => po_irrefl_l hM hc (po_trans_l hM hc hd hc h g)

end YesMetaZFC.SetTheory.InnerModel
end _merged_2_Linear
