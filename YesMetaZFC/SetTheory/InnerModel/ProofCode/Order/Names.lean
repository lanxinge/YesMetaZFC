import YesMetaZFC.SetTheory.InnerModel.ProofCode.Order.ShapeMinimum

section _merged_0_WellOrder
/-! # 固定内部高度的字典良序

对最小构造符的纤维，依次最小化三个子码坐标。每个坐标像都是实际集合，
且语法高度下降到内部前驱；因此证明也适用于非标准有限高度。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

private theorem node_min_l (hM : M.Models KPi) {T X p : M.Domain} {k}
    (ht : M.TransitiveSet T) (hx : M.MemberSubset X T)
    (hs : ∀ c, M.mem c X → ∃ a b d, Pc_node_d k T c a b d)
    (hp : ∀ c, M.mem c X → ∀ i a, Po_arg_d i T c a → Ps_height_d p a)
    (ih : ∀ Y, (∀ a, M.mem a Y → Ps_height_d p a) → (∃ a, M.mem a Y) → Po_min_d Po_lt_d Y)
    (hn : ∃ c, M.mem c X) : Po_min_d Po_lt_d X := by
  let hKP := (KPi.models_iff_l.mp hM).1
  let ρ := (jh_env_l T).push T
  have total i c (hc : M.mem c X) : ∃ a, Po_arg_d i T c a := by
    obtain_dep ⟨a, b, d, hc'⟩ := hs c hc
    exact ⟨_, (po_node_fields_l ht (hx c hc) hc').2 i⟩
  have select (i : Fin 3) (V : M.Domain) (hv : M.MemberSubset V X) (hn : ∃ c, M.mem c V) :
      ∃ a U, (∀ c, M.mem c U ↔ M.mem c V ∧ Po_arg_d i T c a) ∧ (∃ c, M.mem c U) ∧
        ∀ c, M.mem c V → ∀ b, Po_arg_d i T c b → a = b ∨ Po_lt_d a b := by
    have sat c a := po_arg_sat_l hKP.1 i ρ c a
    obtain_dep ⟨a, U, hU, hn, hm⟩ := po_minfiber_l hKP (po_arg_s i) ρ V
      (fun c hc => (total i c (hv c hc)).imp (fun a ha => (sat c a).mpr ha))
      (fun c _ a b ha hb => po_arg_unique_l i ((sat c a).mp ha) ((sat c b).mp hb)) (by
        intro Y hY
        apply ih Y
        · intro a ha
          obtain_dep ⟨c, hc, ha⟩ := (hY a).mp ha
          exact hp c (hv c hc) i a ((sat c a).mp ha)
        · obtain_dep ⟨c, hc⟩ := hn
          obtain_dep ⟨a, ha⟩ := total i c (hv c hc)
          exact ⟨a, (hY a).mpr ⟨c, hc, (sat c a).mpr ha⟩⟩)
    exact ⟨a, U, fun c => (hU c).trans (and_congr_right fun _ => sat c a), hn,
      fun c hc b hb => hm c hc b ((sat c b).mpr hb)⟩
  -- X ⊇ A ⊇ B ⊇ D：逐坐标取最小值，只保留取得该值的非空纤维。
  obtain_dep ⟨a, A, hA, hAn, ha⟩ := select 0 X (fun _ h => h) hn
  have ax c hc := ((hA c).mp hc).1
  obtain_dep ⟨b, B, hB, hBn, hb⟩ := select 1 A ax hAn
  have ba c hc := ((hB c).mp hc).1
  obtain_dep ⟨d, D, hD, ⟨c, hc⟩, hd⟩ := select 2 B (fun c hc => ax c (ba c hc)) hBn
  have cb := ((hD c).mp hc).1
  have ca := ba c cb
  have cx := ax c ca
  obtain_dep ⟨a', b', d', hsc⟩ := hs c cx
  have fields := (po_node_fields_l ht (hx c cx) hsc).2
  have he : a' = a := po_arg_unique_l 0 (fields 0) ((hA c).mp ca).2; subst a'
  have he : b' = b := po_arg_unique_l 1 (fields 1) ((hB c).mp cb).2; subst b'
  have he : d' = d := po_arg_unique_l 2 (fields 2) ((hD c).mp hc).2; subst d'
  refine ⟨c, cx, fun e he => ?_⟩
  obtain_dep ⟨x, y, z, he'⟩ := hs e he
  have ef := (po_node_fields_l ht (hx e he) he').2
  have less (h : Po_lex_d Po_lt_d a b d x y z) : Po_lt_d c e := (po_node_iff_l hM hsc he').mpr (Or.inr ⟨rfl, h⟩)
  rcases ha e he x (ef 0) with h | h
  · have ea : M.mem e A := (hA e).mpr ⟨he, h.symm ▸ ef 0⟩
    rcases hb e ea y (ef 1) with g | g
    · have eb : M.mem e B := (hB e).mpr ⟨ea, g.symm ▸ ef 1⟩
      rcases hd e eb z (ef 2) with f | f
      · subst x; subst y; subst z; exact Or.inl (pc_node_unique_l hKP.1 hsc he')
      · exact Or.inr (less (Or.inr ⟨h, Or.inr ⟨g, f⟩⟩))
    · exact Or.inr (less (Or.inr ⟨h, Or.inl g⟩))
  · exact Or.inr (less (Or.inl h))

theorem po_height_min_l (hM : M.Models KPi) {h X : M.Domain} (hh : KP.N0_d h)
    (hx : ∀ c, M.mem c X → Ps_height_d h c) (hn : ∃ c, M.mem c X) : Po_min_d Po_lt_d X := by
  obtain_dep ⟨hKP, hi⟩ := KPi.models_iff_l.mp hM
  let φ : UnarySchema 0 := { code := closedₛ .imp (KP.n0_m .newest) (.forallE
    (.imp (Formula.forallMem .newest (ps_height_m (.bound 2) .newest))
      (.imp (Formula.existsMem .newest .truth)
        (Formula.existsMem .newest (Formula.forallMem (.bound 1)
          (.disj (Formula.extensionalEq (.bound 1) .newest) (po_lt_m (.bound 1) .newest))))))) }
  have hφ n : φ.denote (jh_env_l h) n ↔ KP.N0_d n → ∀ X, (∀ c, M.mem c X → Ps_height_d n c) →
      (∃ c, M.mem c X) → Po_min_d Po_lt_d X := by
    simp only [schema_eval, φ, Formula.satisfies_imp_iff, KP.n0_sat_l hKP.1,
      Formula.satisfies_forall_iff, Formula.satisfies_forallMem_iff, ps_height_sat_l hKP,
      Formula.satisfies_existsMem_iff, Formula.satisfies_truth_iff, and_true,
      Formula.satisfies_disj_iff, Formula.satisfies_extensionalEq_iff_eq hKP.1, po_lt_formula_l hKP]; rfl
  apply (hφ h).mp (hi φ (jh_env_l h) ?_ h) hh X hx hn
  intro h ih
  apply (hφ h).mpr
  intro hh X hx hn
  obtain_dep ⟨T, U, ht, xt, ux, hun, hs, hm⟩ := po_top_min_l hM (fun c hc => (hx c hc).valid_l) hn
  have inner : Po_min_d Po_lt_d U := by
    rcases hs with hl | ⟨k, hk⟩
    · exact po_leaf_min_l hM hl hun
    · -- 内部自然数非零即为后继；所有子码的高度可统一降到这个前驱。
      rcases hh.2.1 with he | ⟨p, hph, hp⟩
      · obtain_dep ⟨c, hc⟩ := hun
        obtain_dep ⟨a, b, d, hs⟩ := hk c hc
        rcases ps_height_unfold_l hh (hx c (ux c hc)) with ⟨V, x, hv, _⟩ | ⟨V, l, x, y, z, _, ⟨m, hmh, _⟩, _⟩
        · exact (pc_leaf_node_false_l hKP hv hs).elim
        · exact (he m hmh).elim
      · apply node_min_l hM ht (fun c hc => xt c (ux c hc)) hk ?_ ((hφ p).mp (ih p hph) (hh.mem_l hph)) hun
        intro c hc i a ha
        obtain_dep ⟨x, y, z, hn⟩ := hk c hc
        have hc' := ps_height_children_l hKP hh hp (hx c (ux c hc)) hn
        have fields := (po_node_fields_l ht (xt c (ux c hc)) hn).2
        have he := po_arg_unique_l i ha (fields i)
        rw [he]
        have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
        rcases hi with rfl | rfl | rfl
        · exact hc'.1
        · exact hc'.2.1
        · exact hc'.2.2
  obtain_dep ⟨c, hc, hl⟩ := inner
  exact ⟨c, ux c hc, fun d hd => (hm c hc d hd).elim (hl d) Or.inr⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_WellOrder

section _merged_1_Bound
/-! # 序数参数界给出的统一集合界

语法证书中的叶参数及有限标签都被同一序数界住。其 rudimentary 闭包包含
整份证书的所有构造码；这一步不使用 J 求值或 V=L。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem ps_cert_hull_l (hM : M.Models KPi) {F T a C n c : M.Domain} (hf : Ps_cert_d F T)
    (ha : ∀ b, M.mem b T → M.IsOrdinal b → M.mem b a) (hC : Rd_closure_d a C)
    (hc : Rd_entry_d n c F) : M.mem c C := by
  obtain_dep ⟨hKP, hi⟩ := KPi.models_iff_l.mp hM
  obtain_dep ⟨closed, inc, _⟩ := rd_closure_spec_l hM hC
  let ρ := ((jh_env_l F).push F).push C
  let φ : UnarySchema 2 := { code := closedₛ .forallE (.imp (rd_entry0_m (.bound 1) .newest (.bound 3)) (.mem .newest (.bound 2))) }
  have hφ h : φ.denote ρ h ↔ ∀ c, Rd_entry_d h c F → M.mem c C := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      rd_entry0_sat_l hKP.1, Formula.satisfies_mem_iff]; rfl
  apply (hφ n).mp (hi φ ρ ?_ n) c hc
  intro h ih
  apply (hφ h).mpr
  intro c hc
  have child {d} (hd : Ps_read_d F h d) : M.mem d C := hd.elim fun m hm => (hφ m).mp (ih m hm.1) d hm.2
  have tag {k t} (ht : M.mem t T) (hn : Internal.Num_d k t) : M.mem t C :=
    inc t (ha t ht (KPi.n0_ordinal_l hM (Internal.num_natural_l hKP.1 hn)))
  rcases (hf.at_l hc).2.2.2 with ⟨b, hb, ⟨t, ht, hn, hp⟩, ho⟩ |
    ⟨k, x, _, y, _, z, _, ⟨t, ht, p, _, hn, hp, he⟩, hx, hy, hz⟩
  · exact closed .opair t b t (tag ht hn) (inc b (ha b hb ho)) (tag ht hn) c (rd_opair_value_l hKP.1 hp)
  · have hpC := closed .triple x y z (child hx) (child hy) (child hz) p (rd_triple_value_l hKP.1 hp)
    exact closed .opair t p t (tag ht hn) hpC (tag ht hn) c (rd_opair_value_l hKP.1 he)

theorem po_code_bound_l (hM : M.Models KPi) {c : M.Domain} (hc : Ps_valid_d c) :
    ∃ a C, M.IsOrdinal a ∧ Rd_closure_d a C ∧ M.mem c C := by
  obtain_dep ⟨n, T, F, hf, hc⟩ := hc
  obtain_dep ⟨B, hB⟩ := KP.exists_pair (KPi.models_iff_l.mp hM).1 T T
  obtain_dep ⟨a, ha, hb⟩ := KPi.ordinal_bound_l hM B
  obtain_dep ⟨C, hC⟩ := rd_closure_exists_l hM a
  exact ⟨a, C, ha, hC, ps_cert_hull_l hM hf (hb T ((hB T).mpr (Or.inl rfl))) hC hc⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Bound

section _merged_2_Names
/-! # 分级规范码名 (序数界,内部高度,构造树)

第一坐标 α 要求构造树属于 rud(α)，第二坐标给出语法高度界。
同一树可以有多个名字；以下固定所有名字的次序，不预先选择最小名字。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Pn_name_d (v a h c : M.Domain) : Prop := Rd_triple_d v a h c ∧ M.IsOrdinal a ∧ KP.N0_d h ∧
  Ps_height_d h c ∧ ∃ C, Rd_closure_d a C ∧ M.mem c C
noncomputable def Pn_valid_d (v : M.Domain) : Prop := ∃ a h c, Pn_name_d v a h c

noncomputable def Pn_key_d (a h c b m d : M.Domain) : Prop :=
  M.mem a b ∨ (a = b ∧ (M.mem h m ∨ (h = m ∧ Po_lt_d c d)))
noncomputable def Pn_lt_d (v w : M.Domain) : Prop := ∃ a h c b m d,
  Rd_triple_d v a h c ∧ Rd_triple_d w b m d ∧ Pn_key_d a h c b m d

theorem pn_lt_iff_l {v w a h c b m d : M.Domain} (hv : Rd_triple_d v a h c) (hw : Rd_triple_d w b m d) :
    Pn_lt_d v w ↔ Pn_key_d a h c b m d := by
  constructor
  · rintro ⟨a', h', c', b', m', d', hv', hw', he⟩
    obtain ⟨rfl, rfl, rfl⟩ := pc_triple_inj_l hv' hv
    obtain ⟨rfl, rfl, rfl⟩ := pc_triple_inj_l hw' hw
    exact he
  · exact fun he => ⟨a, h, c, b, m, d, hv, hw, he⟩

theorem pn_name_exists_l (hM : M.Models KPi) {c : M.Domain} (hc : Ps_valid_d c) : ∃ v a h, Pn_name_d v a h c := by
  obtain_dep ⟨a, C, ha, hC, hcC⟩ := po_code_bound_l hM hc
  obtain_dep ⟨n, T, F, hf, hcn⟩ := hc
  obtain_dep ⟨v, hv⟩ := pc_triple_exists_l (KPi.models_iff_l.mp hM).1 a n c
  exact_pack ⟨v, a, n, hv, ha, (hf.at_l hcn).2.2.1, ⟨n, Or.inr rfl, T, F, hf, hcn⟩, C, hC, hcC⟩

noncomputable def Pn_eval_d (v x : M.Domain) : Prop := ∃ a h c, Pn_name_d v a h c ∧ Pc_eval_d c x

theorem pn_eval_total_l (hM : M.Models KPi) {v : M.Domain} (hv : Pn_valid_d v) : ∃ x, Pn_eval_d v x := by
  obtain_dep ⟨a, h, c, hv⟩ := hv
  obtain_dep ⟨x, hx⟩ := ps_eval_total_l hM hv.2.2.2.1.valid_l
  exact_pack ⟨x, a, h, c, hv, hx⟩

theorem pn_eval_unique_l (hM : M.Models KPi) {v x y : M.Domain} (hx : Pn_eval_d v x) (hy : Pn_eval_d v y) : x = y := by
  obtain_dep ⟨a, h, c, hv, hx⟩ := hx
  obtain_dep ⟨b, m, d, hw, hy⟩ := hy
  obtain ⟨_, _, rfl⟩ := pc_triple_inj_l hv.1 hw.1
  exact pc_eval_unique_l hM hx hy

theorem pn_cover_l (hM : M.Models KPi) (x : M.Domain) : L_d x ↔ ∃ v, Pn_eval_d v x := by
  constructor
  · intro hx
    obtain_dep ⟨c, hc, hx⟩ := (pc_valid_cover_l hM x).mp hx
    obtain_dep ⟨v, a, h, hv⟩ := pn_name_exists_l hM hc
    exact_pack ⟨v, a, h, c, hv, hx⟩
  · rintro ⟨v, a, h, c, _, hx⟩; exact pc_eval_in_l_l hM hx

end YesMetaZFC.SetTheory.InnerModel
end _merged_2_Names
