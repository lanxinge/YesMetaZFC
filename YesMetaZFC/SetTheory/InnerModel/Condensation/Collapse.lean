import YesMetaZFC.SetTheory.InnerModel.Order.InternalState
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.Model.SetTheory.Sigma1Substructure
import YesMetaZFC.SetTheory.Collapse.Uniqueness

section _merged_0_Recognition
/-! # 从有序微层重新识别原 J 层

传递 rud 闭包的可见微层截口先给出一个微层。反向识别使用原宏观层级的
内部归纳：严格位于某宏后继之间的微层不可能已经 rud 封闭。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

variable (hKP : M.Models KP) in
set_predicate Jc_level_d / jc_level_m (C) in M using hKP :=
  ⟪∃ a, KP.ord0_sat_l(a) ∧ jh_value_sat_l(a, C)⟫

theorem jc_rud_macro_l (hM : M.Models KPi) {C : M.Domain} (hC : Rd_closed_d C)
    (h : Js_rep_d C) : Jc_level_d C := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨b, R, hb, hr⟩ := h
  obtain_dep ⟨a, V, ha, hCV⟩ := (js_value_constructible_l hM hb hr).1
  let φ : UnarySchema 0 := { code := closedₛ (.imp (KP.ord0_m .newest) <| .forallE <|
    .imp (jh_value_m (.bound 1) .newest) <| .forallE <| .forallE <| .forallE <|
      .imp (KP.ord0_m (.bound 2)) <| .imp (js_value_m (.bound 2) (.bound 1) .newest) <|
        .imp (rd_closed_m (.bound 1)) <| .imp (.mem (.bound 1) (.bound 3)) (jc_level_m (.bound 1))) }
  have sat a : φ.denote (js_env_l C) a ↔ (M.IsOrdinal a → ∀ V, Jh_value_d a V →
      ∀ b D S, M.IsOrdinal b → Js_value_d b D S → Rd_closed_d D → M.mem D V → Jc_level_d D) := by
    simp only [schema_eval, φ, Formula.satisfies_imp_iff, KP.ord0_sat_l hKP,
      Formula.satisfies_forall_iff, jh_value_sat_l, js_value_sat_l hKP.1, rd_closed_sat_l hKP,
      Formula.satisfies_mem_iff, jc_level_sat_l hKP]; rfl
  apply (sat a).mp ((KPi.models_iff_l.mp hM).2 φ (js_env_l C) ?_ a) ha.1 V ha.2 b C R hb hr hC hCV
  intro a ih
  apply (sat a).mpr
  intro ha V hv b D S hb hd hD hDV
  rcases js_ordinal_cases_l hKP.1 ha with he | ⟨c, hc, hs⟩ | hl
  · exact (jh_zero_l hM he hv D hDV).elim
  · obtain_dep ⟨W, hw⟩ := jh_value_exists_l hM c
    obtain_dep ⟨d, Q, ho, hq⟩ := jh_order_rep_l hM (ha.mem hc) hw
    rcases Structure.IsOrdinal.trichotomy hKP.1 hb ho (KP.difference_exists_d hKP)
      (KP.intersection_exists_d hKP b d) with he | hbd | hdb
    · have he := hKP.1.eq_of_same_members b d he; subst d
      have he := (js_value_unique_l hM hd hq).1
      subst D
      exact ⟨c, ha.mem hc, hw⟩
    · exact (sat c).mp (ih c hc) (ha.mem hc) W hw b D S hb hd hD (js_value_mem_l hM ho hbd hd hq)
    · have hWD := js_value_mem_l hM hb hdb hq hd
      have sub := (js_end_l hM hb hdb hq hd).1
      obtain_dep ⟨A, hsA, hHull⟩ := jh_successor_l hM (ha.mem hc) hs hw hv
      have hVD := (rd_closure_spec_l hM hHull).2.2 D hD (fun x hx =>
        ((hsA x).mp hx).elim (sub x) (fun he => (hKP.1.eq_of_same_members x W he).symm ▸ hWD))
      exact (KP.mem_irrefl_d hKP D (hVD D hDV)).elim
  · obtain_dep ⟨c, hc, W, hw, hDW⟩ := (jh_limit_l hM hl hv D).mp hDV
    exact (sat c).mp (ih c hc) (ha.mem hc) W hw b D S hb hd hD hDW

theorem jc_cut_l (hM : M.Models KPi) {C : M.Domain} (hC : Rd_closed_d C) (hc : M.TransitiveSet C)
    (cover : ∀ x, M.mem x C → Js_access_d C x) : Jc_level_d C :=
  jc_rud_macro_l hM hC (js_cut_l hM hC hc cover)

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Recognition

section _merged_1_Queries
/-! # 凝聚所需的实际 Σ₁ 见证查询

只传输两类存在式：十三项 rud 运算的输出，以及包含指定对象的完整微层
证书。它们在每个 J 层中都有见证；在传递坍塌中分别恢复 rud 闭性和微层覆盖。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def jc_rud_s (k : Rd_sym) : Delta0UnarySchema 3 where
  code := closedₛ rd_graph_m k (.bound 1) (.bound 2) (.bound 3) .newest
  delta0 := deltaₛ rd_graph_delta_l ..

theorem jc_rud_total_l (hKP : M.Models KP) {C : M.Domain} (hc : M.TransitiveSet C) (hC : Rd_closed_d C)
    (hn : Nonempty {x : M.Domain // M.mem x C}) (k : Rd_sym) (ρ : Env (rt_model_l C hn) 3) :
    ∃ y, (jc_rud_s k).toUnarySchema.denote ρ y := by
  obtain_dep ⟨y, hy⟩ := rd_fun_exists_l hKP k (ρ.bound 0).val (ρ.bound 1).val (ρ.bound 2).val
  have hYC := hC k _ _ _ (ρ.bound 0).property (ρ.bound 1).property (ρ.bound 2).property y hy
  refine ⟨⟨y, hYC⟩, (UnarySchema.denote_iff (jc_rud_s k).toUnarySchema ρ ⟨y, hYC⟩).mpr ?_⟩
  apply (rt_model_delta_l hc hn (jc_rud_s k).delta0 (ρ.push ⟨y, hYC⟩)).mpr
  simp only [schema_read, jc_rud_s]
  exact (rd_graph_sat_l hKP _ k _ _ _ _).mpr hy

theorem jc_rud_closed_l (hKP : M.Models KP) {B : M.Domain} (hb : M.TransitiveSet B)
    (hn : Nonempty {x : M.Domain // M.mem x B})
    (ht : ∀ k, ∀ ρ : Env (rt_model_l B hn) 3, ∃ y, (jc_rud_s k).toUnarySchema.denote ρ y) : Rd_closed_d B := by
  intro k x y z hx hy hz v hv
  let ρ : Env (rt_model_l B hn) 3 :=
    ⟨Fin.cases ⟨x, hx⟩ (Fin.cases ⟨y, hy⟩ (fun _ => ⟨z, hz⟩)), fun _ => ⟨x, hx⟩⟩
  obtain_dep ⟨w, hw⟩ := ht k ρ
  have h := (rt_model_delta_l hb hn (jc_rud_s k).delta0 (ρ.push w)).mp
    ((UnarySchema.denote_iff (jc_rud_s k).toUnarySchema ρ w).mp hw)
  have hr : Rd_fun_d k x y z w.val := by
    simp only [schema_read, jc_rud_s] at h
    exact (rd_graph_sat_l hKP _ k _ _ _ _).mp h
  have eq := rd_fun_unique_l hKP.1 hv hr
  exact eq.symm ▸ w.property

noncomputable def jc_cover_s : Delta0UnarySchema 1 where
  code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem .newest (Formula.existsMem (.bound 1)
    (Formula.existsMem (.bound 2) (Formula.existsMem (.bound 3)
      (.conj (KP.ord0_m (.bound 3)) (.conj (kpair0_m (.bound 2) (.bound 1) .newest)
        (.conj (js_wit_m (.bound 3) (.bound 2) (.bound 4)) (.mem (.bound 5) (.bound 1))))))))
  delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (KP.ord0_delta_l _) (.conj (kpair0_delta_l ..) (.conj (js_wit_delta_l ..) (.mem _ _)))))))

theorem jc_cover_sat_l (hKP : M.Models KP) (ρ : Env M 1) (T : M.Domain) :
    jc_cover_s.toUnarySchema.denote ρ T ↔ ∃ a, M.mem a T ∧ ∃ p, M.mem p T ∧
      ∃ U, M.mem U T ∧ ∃ R, M.mem R T ∧ M.IsOrdinal a ∧ KPair_d M p U R ∧
        (rc_value_s rw_op_s).matrix.toUnarySchema.denote (((js_env_l (ρ.bound 0)).push a).push p) T ∧ M.mem (ρ.bound 0) U := by
  simp only [schema_eval, jc_cover_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    KP.ord0_sat_l hKP, kpair0_sat_l hKP.1, js_wit_sat_l (js_env_l (ρ.bound 0)), Formula.satisfies_mem_iff]; rfl

theorem jc_cover_total_l (hM : M.Models KPi) {a C : M.Domain} (ha : M.IsOrdinal a) (h : Jh_value_d a C)
    (hn : Nonempty {x : M.Domain // M.mem x C}) (ρ : Env (rt_model_l C hn) 1) :
    ∃ T, jc_cover_s.toUnarySchema.denote ρ T := by
  let hKP := (KPi.models_iff_l.mp hM).1
  have hc := jh_value_transitive_l hM h
  have hC := jh_value_closed_l hM ha h
  obtain_dep ⟨b, U, R, hb, hu, hUC, hx⟩ := js_rep_access_l hM hC (jh_order_rep_l hM ha h) (ρ.bound 0).val (ρ.bound 0).property
  obtain_dep ⟨p, hp, hpUR⟩ := hu
  obtain_dep ⟨T, hTC, ht, hpT, hm⟩ := js_state_in_l hM hC hc (js_env_l (ρ.bound 0).val) hb hp hpUR hUC
  obtain_dep ⟨A, F, hf, hbA, _⟩ := (rc_matrix_sat_l hKP.1 rw_op_s _ b p T).mp hm
  have bounds := po_pair_bound_l ht hpT hpUR
  refine ⟨⟨T, hTC⟩, (UnarySchema.denote_iff jc_cover_s.toUnarySchema ρ ⟨T, hTC⟩).mpr ?_⟩
  apply (rt_model_delta_l hc hn jc_cover_s.delta0 (ρ.push ⟨T, hTC⟩)).mpr
  apply (Formula.closed_env_l _ jc_cover_s.code.closed
    (ρ := image_env_l (M := rt_model_l C hn) (N := M) Subtype.val (ρ.push ⟨T, hTC⟩))
    (η := (image_env_l (M := rt_model_l C hn) (N := M) Subtype.val ρ).push T)
    (funext (Fin.cases rfl (fun _ => rfl)))).mpr
  apply (UnarySchema.denote_iff jc_cover_s.toUnarySchema _ T).mp
  exact (jc_cover_sat_l hKP _ T).mpr
    ⟨b, ht A hf.domain b hbA, p, hpT, U, bounds.1, R, bounds.2, hb, hpUR, hm, hx⟩

theorem jc_cover_sound_l (hKP : M.Models KP) {B : M.Domain} (hb : M.TransitiveSet B)
    (hn : Nonempty {x : M.Domain // M.mem x B})
    (ht : ∀ ρ : Env (rt_model_l B hn) 1, ∃ T, jc_cover_s.toUnarySchema.denote ρ T) :
    ∀ x, M.mem x B → Js_access_d B x := by
  intro x hx
  let ρ : Env (rt_model_l B hn) 1 := ⟨fun _ => ⟨x, hx⟩, fun _ => ⟨x, hx⟩⟩
  obtain_dep ⟨T, hT⟩ := ht ρ
  have hm := (rt_model_delta_l hb hn jc_cover_s.delta0 (ρ.push T)).mp
    ((UnarySchema.denote_iff jc_cover_s.toUnarySchema ρ T).mp hT)
  have hm' : jc_cover_s.toUnarySchema.denote (image_env_l (M := rt_model_l B hn) (N := M) Subtype.val ρ) T.val :=
    (UnarySchema.denote_iff jc_cover_s.toUnarySchema _ T.val).mpr
      ((Formula.closed_env_l _ jc_cover_s.code.closed (funext (Fin.cases rfl (fun _ => rfl)))).mp hm)
  obtain_dep ⟨a, _, p, _, U, hUT, R, _, ha, hp, hw, hxU⟩ := (jc_cover_sat_l hKP _ T.val).mp hm'
  have state := (js_state_env_l (js_env_l x) a p).mp ((S1_binary.sat_l _ _ a p).mpr ⟨T.val, hw⟩)
  exact_pack ⟨a, U, R, ha, ⟨p, state, hp⟩, hb T.val T.property U hUT, hxU⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Queries

section _merged_2_Collapse
/-! # Σ₁ 初等子结构的内部坍塌凝聚

先构造真实 Mostowski 图，再回拉 rud 运算和微层证书的存在见证。传递坍塌
因而是 rud 闭包且由微层覆盖，最后由规范截口识别为原 J 层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

theorem jc_condensation_l (hM : M.Models KPi) {a U X : M.Domain} (ha : M.IsOrdinal a)
    (hU : Jh_value_d a U) (s : S1_sub_d X U) :
    ∃ b B F, J_d b B ∧ Mc_iso_d X B F ∧
      ∀ x y, Rd_entry_d x y F ↔ M.mem x X ∧ Mc_value_d X x y := by
  let hKP := (KPi.models_iff_l.mp hM).1
  have hu := jh_value_transitive_l hM hU
  have closed := jh_value_closed_l hM ha hU
  obtain_dep ⟨B, F, hb, hf, he⟩ := mc_collapse_l hM (s.extensional_l hKP.1 hu)
  have hn := hf.nonempty_l s.nonempty
  have hB := jc_rud_closed_l hKP hb hn (fun k η => hf.total_pull_l s hn (jc_rud_s k)
    (jc_rud_total_l hKP hu closed s.target_nonempty_l k) η)
  have cover := jc_cover_sound_l hKP hb hn (fun η => hf.total_pull_l s hn jc_cover_s
    (jc_cover_total_l hM ha hU s.target_nonempty_l) η)
  obtain_dep ⟨b, h⟩ := jc_cut_l hM hB hb cover
  exact_pack ⟨b, B, F, h, hf, he⟩

theorem jc_condensation_unique_l (hM : M.Models KPi) {X b c B D F G : M.Domain}
    (hb : J_d b B) (hc : J_d c D) (hf : Mc_iso_d X B F) (hg : Mc_iso_d X D G) : b = c ∧ B = D ∧ F = G := by
  let hKP := (KPi.models_iff_l.mp hM).1
  obtain_dep ⟨eq, hfg⟩ := mc_map_unique_l hM hf.toMc_map_d hg.toMc_map_d (jh_value_transitive_l hM hb.2) (jh_value_transitive_l hM hc.2)
  subst D
  refine ⟨?_, rfl, hfg⟩
  rcases Structure.IsOrdinal.trichotomy hKP.1 hb.1 hc.1 (KP.difference_exists_d hKP)
    (KP.intersection_exists_d hKP b c) with he | hbc | hcb
  · exact hKP.1.eq_of_same_members b c he
  · exact (KP.mem_irrefl_d hKP B (jh_value_mem_l hM hbc hb.2 hc.2)).elim
  · exact (KP.mem_irrefl_d hKP B (jh_value_mem_l hM hcb hc.2 hb.2)).elim

end YesMetaZFC.SetTheory.InnerModel
end _merged_2_Collapse
