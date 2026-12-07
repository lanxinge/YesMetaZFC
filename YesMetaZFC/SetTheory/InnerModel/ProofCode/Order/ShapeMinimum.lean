import YesMetaZFC.SetTheory.InnerModel.ProofCode.Order.Linear
import YesMetaZFC.SetTheory.InnerModel.Order.Selection
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_Minimum
/-! # 字典序最小元所用的实际投影与纤维

投影像由 KP 的 Δ₀ 替换产生，最小坐标的非空纤维由 Δ₀ 分离产生。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Po_proj_d (r : Bool) (T c a : M.Domain) : Prop :=
  ∃ b, M.mem b T ∧ match r with | true => KPair_d M c b a | false => KPair_d M c a b

noncomputable def po_proj_s (r : Bool) : Delta0BinarySchema 1 where
  code := closedₛ[by cases r <;> simp -implicitDefEqProofs] Formula.existsMem (.bound 2) (match r with
    | true => kpair0_m (.bound 2) .newest (.bound 1) | false => kpair0_m (.bound 2) (.bound 1) .newest)
  delta0 := deltaₛ .existsMem _ (by cases r <;> exact kpair0_delta_l ..)

theorem po_proj_sat_l (hE : Extensional M) (r : Bool) (ρ : Env M 1) (c a : M.Domain) :
    (po_proj_s r).toBinarySchema.denote ρ c a ↔ Po_proj_d r (ρ.bound 0) c a := by
  cases r <;> simp only [schema_eval, po_proj_s, Po_proj_d, Formula.satisfies_existsMem_iff, kpair0_sat_l hE] <;> rfl

theorem po_proj_unique_l (r : Bool) {T c a b : M.Domain} (ha : Po_proj_d r T c a) (hb : Po_proj_d r T c b) : a = b := by
  obtain_dep ⟨x, _, hx⟩ := ha
  obtain_dep ⟨y, _, hy⟩ := hb
  cases r
  · exact (kpair_injective_l M hx hy).1
  · exact (kpair_injective_l M hx hy).2

noncomputable def Po_arg_d (i : Fin 3) (T c x : M.Domain) : Prop :=
  ∃ t, M.mem t T ∧ ∃ p, M.mem p T ∧ ∃ a, M.mem a T ∧ ∃ b, M.mem b T ∧ ∃ d, M.mem d T ∧
    KPair_d M c t p ∧ Rd_triple_d p a b d ∧ x = Fin.cases a (Fin.cases b (fun _ => d)) i

noncomputable def po_arg_s (i : Fin 3) : Delta0BinarySchema 1 where
  code := closedₛ[by
    have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hi with rfl | rfl | rfl <;> simp -implicitDefEqProofs [Definitional.Formula.FreeClosed] <;> rfl] Formula.existsMem (.bound 2) <| Formula.existsMem (.bound 3) <| Formula.existsMem (.bound 4) <|
    Formula.existsMem (.bound 5) <| Formula.existsMem (.bound 6) <|
      .conj (kpair0_m (.bound 6) (.bound 4) (.bound 3)) <|
        .conj (rd_triple0_m (.bound 3) (.bound 2) (.bound 1) .newest)
          (Formula.extensionalEq (.bound 5) (Fin.cases (.bound 2) (Fin.cases (.bound 1) (fun _ => .newest)) i))
  delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (rd_triple0_delta_l ..) (.atom _ _ _)))))))

theorem po_arg_sat_l (hE : Extensional M) (i : Fin 3) (ρ : Env M 1) (c a : M.Domain) :
    (po_arg_s i).toBinarySchema.denote ρ c a ↔ Po_arg_d i (ρ.bound 0) c a := by
  simp only [schema_eval, po_arg_s, Po_arg_d, Formula.satisfies_existsMem_iff,
    Formula.satisfies_conj_iff, kpair0_sat_l hE, rd_triple0_sat_l hE, Formula.satisfies_extensionalEq_iff_eq hE]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl <;> rfl

theorem po_arg_unique_l (i : Fin 3) {T c x y : M.Domain} (hx : Po_arg_d i T c x) (hy : Po_arg_d i T c y) : x = y := by
  obtain_dep ⟨t, _, p, _, a, _, b, _, d, _, hc, hp, hx⟩ := hx
  obtain_dep ⟨s, _, q, _, a', _, b', _, d', _, hd, hq, hy⟩ := hy
  obtain ⟨_, rfl⟩ := kpair_injective_l M hc hd
  obtain ⟨rfl, rfl, rfl⟩ := pc_triple_inj_l hp hq
  exact hx.trans hy.symm

theorem po_node_fields_l {T U c a b d : M.Domain} {k} (ht : M.TransitiveSet T) (hc : M.mem c T)
    (hn : Pc_node_d k U c a b d) :
    Pc_node_d k T c a b d ∧ ∀ i : Fin 3, Po_arg_d i T c (Fin.cases a (Fin.cases b (fun _ => d)) i) := by
  obtain_dep ⟨t, _, p, _, hn, ⟨q, hq, hp⟩, he⟩ := hn
  have hb := po_pair_bound_l ht hc he
  have hd := po_pair_bound_l ht hb.2 hp
  have hf := po_pair_bound_l ht hd.2 hq
  exact ⟨⟨t, hb.1, p, hb.2, hn, ⟨q, hq, hp⟩, he⟩,
    fun i => ⟨t, hb.1, p, hb.2, a, hd.1, b, hf.1, d, hf.2, he, ⟨q, hq, hp⟩, rfl⟩⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Minimum

section _merged_1_Height
/-! # 可提高的内部语法高度界 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

variable (hKP : M.Models KP) in
set_predicate Ps_height_d / ps_height_m (h c) in M using hKP, hKP.1 :=
  ⟪∃ n, (n ∈ h ∨ Formula.satisfies_extensionalEq_iff_eq(n, h)) ∧ ps_rank_formula_l(n, c)⟫

theorem Ps_height_d.valid_l {h c : M.Domain} (hc : Ps_height_d h c) : Ps_valid_d c := hc.imp (fun _ h => h.2)

theorem ps_height_unfold_l {h c : M.Domain} (hh : KP.N0_d h) (hc : Ps_height_d h c) :
    (∃ T a, Pc_leaf_d T c a ∧ M.IsOrdinal a) ∨
      ∃ T k a b d, Pc_node_d k T c a b d ∧
        (∃ m, M.mem m h ∧ Ps_rank_d m a) ∧ (∃ m, M.mem m h ∧ Ps_rank_d m b) ∧
          (∃ m, M.mem m h ∧ Ps_rank_d m d) := by
  obtain_dep ⟨n, hn, hc⟩ := hc
  have sub m (hm : M.mem m n) : M.mem m h := hn.elim (fun hn => hh.1 n hn m hm) (fun hn => hn ▸ hm)
  rcases ps_rank_unfold_l hc with hl | ⟨T, k, a, b, d, hc, ha, hb, hd⟩
  · exact Or.inl hl
  · exact Or.inr ⟨T, k, a, b, d, hc, ha.imp (fun m hm => ⟨sub m hm.1, hm.2⟩),
      hb.imp (fun m hm => ⟨sub m hm.1, hm.2⟩), hd.imp (fun m hm => ⟨sub m hm.1, hm.2⟩)⟩

theorem ps_height_children_l (hKP : M.Models KP) {h p T c a b d : M.Domain} {k}
    (hh : KP.N0_d h) (hp : M.SuccessorOf h p) (hc : Ps_height_d h c) (hn : Pc_node_d k T c a b d) :
    Ps_height_d p a ∧ Ps_height_d p b ∧ Ps_height_d p d := by
  have lift {c} (hc : ∃ m, M.mem m h ∧ Ps_rank_d m c) : Ps_height_d p c :=
    hc.imp (fun m hm => ⟨((hp m).mp hm.1).imp_right (hKP.1.eq_of_same_members _ _), hm.2⟩)
  rcases ps_height_unfold_l hh hc with ⟨U, x, hc, _⟩ | ⟨U, l, x, y, z, hc, hx, hy, hz⟩
  · exact (pc_leaf_node_false_l hKP hc hn).elim
  · obtain_dep ⟨rfl, rfl, rfl, rfl⟩ := pc_node_inj_l hKP hc hn
    exact ⟨lift hx, lift hy, lift hz⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Height

section _merged_2_ShapeMinimum
/-! # 最小构造符纤维及叶码最小元 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

theorem ps_shape_bound_l {T c : M.Domain} (ht : M.TransitiveSet T) (hc : M.mem c T) (hv : Ps_valid_d c) :
    (∃ a, Pc_leaf_d T c a ∧ M.IsOrdinal a) ∨ ∃ k a b d, Pc_node_d k T c a b d := by
  rcases ps_valid_unfold_l hv with ⟨U, a, ⟨e, _, he, hp⟩, ha⟩ | ⟨U, k, a, b, d, hn, _⟩
  · exact Or.inl ⟨a, ⟨e, (po_pair_bound_l ht hc hp).1, he, hp⟩, ha⟩
  · exact Or.inr ⟨k, a, b, d, (po_node_fields_l ht hc hn).1⟩

theorem po_top_min_l (hM : M.Models KPi) {X : M.Domain} (hv : ∀ c, M.mem c X → Ps_valid_d c) (hn : ∃ c, M.mem c X) :
    ∃ T U, M.TransitiveSet T ∧ M.MemberSubset X T ∧ M.MemberSubset U X ∧ (∃ c, M.mem c U) ∧
      ((∀ c, M.mem c U → ∃ a, Pc_leaf_d T c a ∧ M.IsOrdinal a) ∨
        ∃ k, ∀ c, M.mem c U → ∃ a b d, Pc_node_d k T c a b d) ∧
      ∀ c, M.mem c U → ∀ d, M.mem d X → M.mem d U ∨ Po_lt_d c d := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨T, ht, hXT⟩ := KPi.transitive_cover_l hM X
  have xt := ht X hXT
  let ρ := (jh_env_l T).push T
  have proj c a := po_proj_sat_l hKP.1 false ρ c a
  have total c (hc : M.mem c X) : ∃ t, (po_proj_s false).toBinarySchema.denote ρ c t ∧ M.IsOrdinal t := by
    rcases ps_shape_bound_l ht (xt c hc) (hv c hc) with ⟨a, ⟨e, _, he, hp⟩, _⟩ | ⟨k, a, b, d, t, _, p, _, hn, _, hp⟩
    · exact ⟨e, (proj c e).mpr ⟨a, (po_pair_bound_l ht (xt c hc) hp).2, hp⟩,
        KPi.n0_ordinal_l hM (KP.n0_empty_l he)⟩
    · exact ⟨t, (proj c t).mpr ⟨p, (po_pair_bound_l ht (xt c hc) hp).2, hp⟩,
        KPi.n0_ordinal_l hM (num_natural_l hKP.1 hn)⟩
  have unique c (_ : M.mem c X) a b ha hb := po_proj_unique_l false ((proj c a).mp ha) ((proj c b).mp hb)
  obtain_dep ⟨t, U, hU, hUn, hm⟩ := po_minfiber_l hKP (po_proj_s false) ρ X
    (fun c hc => (total c hc).imp (fun _ h => h.1)) unique (R := M.mem) (by
      intro Y hY
      apply po_ordinal_min_l hKP
      · intro a ha
        obtain_dep ⟨c, hc, hca⟩ := (hY a).mp ha
        obtain_dep ⟨b, hcb, hb⟩ := total c hc
        exact unique c hc b a hcb hca ▸ hb
      · obtain_dep ⟨c, hc⟩ := hn
        obtain_dep ⟨a, ha, _⟩ := total c hc
        exact ⟨a, (hY a).mpr ⟨c, hc, ha⟩⟩)
  have sub c hc := ((hU c).mp hc).1
  have top {c} (hc : M.mem c U) : Po_proj_d false T c t := (proj c t).mp ((hU c).mp hc).2
  have same {c s p} (hc : M.mem c U) (hp : KPair_d M c s p) : t = s := by
    obtain_dep ⟨q, _, hq⟩ := top hc
    exact (kpair_injective_l M hq hp).1
  refine_pack ⟨T, U, ht, xt, sub, hUn, ?_, ?_⟩
  · obtain_dep ⟨c, hc⟩ := hUn
    rcases ps_shape_bound_l ht (xt c (sub c hc)) (hv c (sub c hc)) with ⟨a, ⟨e, _, he, hp⟩, _⟩ | ⟨k, a, b, d, s, _, p, _, hs, _, hp⟩
    · have he : Num_d 0 t := (same hc hp).symm ▸ he
      refine Or.inl (fun d hd => ?_)
      rcases ps_shape_bound_l ht (xt d (sub d hd)) (hv d (sub d hd)) with hl | ⟨l, x, y, z, s, _, p, _, hs, _, hp⟩
      · exact hl
      · have hs : Num_d (pc_tag_l l) t := (same hd hp).symm ▸ hs
        exact (Nat.ne_of_gt (pc_tag_pos_l l) (num_injective_l hKP hs he)).elim
    · have hs : Num_d (pc_tag_l k) t := (same hc hp).symm ▸ hs
      refine Or.inr ⟨k, fun c hc => ?_⟩
      rcases ps_shape_bound_l ht (xt c (sub c hc)) (hv c (sub c hc)) with ⟨a, ⟨e, _, he, hp⟩, _⟩ | ⟨l, a, b, d, hl⟩
      · have he : Num_d 0 t := (same hc hp).symm ▸ he
        exact (Nat.ne_of_gt (pc_tag_pos_l k) (num_injective_l hKP hs he)).elim
      · have hl' := hl
        obtain_dep ⟨s, _, p, _, ho, _, hp⟩ := hl
        have ho : Num_d (pc_tag_l l) t := (same hc hp).symm ▸ ho
        have hk := pc_tag_inj_l (num_injective_l hKP hs ho); subst l
        exact ⟨a, b, d, hl'⟩
  · intro c hc d hd
    obtain_dep ⟨s, hs, _⟩ := total d hd
    rcases hm d hd s hs with he | hlt
    · exact Or.inl ((hU d).mpr ⟨hd, he.symm ▸ hs⟩)
    · obtain_dep ⟨a, ha, hp⟩ := top hc
      obtain_dep ⟨b, hb, hq⟩ := (proj d s).mp hs
      exact Or.inr (po_close_l hM (Or.inr (Or.inl ⟨t, (po_pair_bound_l ht (xt c (sub c hc)) hp).1,
        s, (po_pair_bound_l ht (xt d hd) hq).1, a, ha, b, hb, hp, hq, hlt⟩)))

theorem po_leaf_min_l (hM : M.Models KPi) {T X : M.Domain}
    (hl : ∀ c, M.mem c X → ∃ a, Pc_leaf_d T c a ∧ M.IsOrdinal a) (hn : ∃ c, M.mem c X) : Po_min_d Po_lt_d X := by
  let hKP := (KPi.models_iff_l.mp hM).1
  let ρ := (jh_env_l T).push T
  have proj c a := po_proj_sat_l hKP.1 true ρ c a
  have total c (hc : M.mem c X) : ∃ a, (po_proj_s true).toBinarySchema.denote ρ c a := by
    obtain_dep ⟨a, ⟨e, he, _, hp⟩, _⟩ := hl c hc
    exact ⟨a, (proj c a).mpr ⟨e, he, hp⟩⟩
  have leaf c (hc : M.mem c X) a (ha : (po_proj_s true).toBinarySchema.denote ρ c a) : Pc_leaf_d T c a ∧ M.IsOrdinal a := by
    obtain_dep ⟨b, hb, ho⟩ := hl c hc
    have hb' := hb
    obtain_dep ⟨e, he, _, hp⟩ := hb
    have heq := po_proj_unique_l true ((proj c a).mp ha) (show Po_proj_d true T c b from ⟨e, he, hp⟩)
    exact heq.symm ▸ ⟨hb', ho⟩
  obtain_dep ⟨a, U, hU, ⟨c, hc⟩, hm⟩ := po_minfiber_l hKP (po_proj_s true) ρ X total
    (fun c _ a b ha hb => po_proj_unique_l true ((proj c a).mp ha) ((proj c b).mp hb)) (R := M.mem) (by
      intro Y hY
      apply po_ordinal_min_l hKP
      · intro a ha; obtain_dep ⟨c, hc, ha⟩ := (hY a).mp ha; exact (leaf c hc a ha).2
      · obtain_dep ⟨c, hc⟩ := hn; obtain_dep ⟨a, ha⟩ := total c hc; exact ⟨a, (hY a).mpr ⟨c, hc, ha⟩⟩)
  have hca := (hU c).mp hc
  refine ⟨c, hca.1, fun d hd => ?_⟩
  obtain_dep ⟨b, hb⟩ := total d hd
  rcases hm d hd b hb with he | he
  · subst b; exact Or.inl (pc_leaf_unique_l hKP.1 (leaf c hca.1 a hca.2).1 (leaf d hd a hb).1)
  · exact Or.inr ((po_leaf_iff_l hM (leaf c hca.1 a hca.2).1 (leaf d hd b hb).1).mpr he)

end YesMetaZFC.SetTheory.InnerModel
end _merged_2_ShapeMinimum
