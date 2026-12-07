import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.FunctionConstruction
import YesMetaZFC.SetTheory.MembershipInduction
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 任意内部良基关系的坍塌证书

良基性只量化模型中的子集。部分坍塌图的定义域向关系前驱封闭，且每个值恰为
前驱值之集；不预设外部良基性，也不预设坍塌存在或单值。非外延关系允许重复值。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Wf_rel_d / wf_rel_m (X R) in M :=
  ⟪∀ Y, Y ⊆ X → (∃ a, a ∈ Y) → ∃ a' ∈ Y,  ∀ b ∈ Y, ¬ rd_entry_sat_l(b, a', R)⟫

set_predicate Wc_step_d / wc_step_m (X R F a x) in M :=
  ⟪(∀ b ∈ X, rd_entry_sat_l(b, a, R) → ∃ y, rd_entry_sat_l(b, y, F)) ∧ ∀ y', y' ∈ x ↔
    ∃ b' ∈ X, rd_entry_sat_l(b', a, R) ∧ rd_entry_sat_l(b', y', F)⟫

set_predicate Wc_graph_d / wc_graph_m (X R F) in M :=
  ⟪(∀ p ∈ F, ∃ a x, kpair_sat_l(p, a, x)) ∧
    ∀ a x, rd_entry_sat_l(a, x, F) → a ∈ X ∧ Wc_step_d(X, R, F, a, x)⟫

set_predicate Wc_value_d / wc_value_m (X R a x) in M :=
  ⟪∃ F, Wc_graph_d(X, R, F) ∧ rd_entry_sat_l(a, x, F)⟫

set_predicate wc_row_d / wc_row_m (b F) in M satisfies wc_row_read_l :=
  ⟪∃ p ∈ F, ∃ t ∈ p, ∃ y ∈ t, kpair0_sat_l(p,b,y)⟫

theorem wc_row_delta_l {n} (b F : Term n) : (wc_row_m b F).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))

theorem wc_row_sat_l (hE : Extensional M) {n} (ρ : Env M n) (b F : Term n) :
    Formula.satisfies ρ (wc_row_m b F) ↔ ∃ y, Rd_entry_d (b.eval ρ) y (F.eval ρ) := by
  rw [wc_row_read_l hE, wc_row_d]
  constructor
  · rintro ⟨p,hp,t,_,y,_,pair⟩
    exact ⟨y,p,pair,hp⟩
  · rintro ⟨y,p,pair,hp⟩
    obtain_dep ⟨t,ht,hy⟩ := (kpair_union_l M pair y).mpr (.inr rfl)
    exact_pack ⟨p,hp,t,ht,y,hy,pair⟩

/-- 部分坍塌图的输出坐标从图中有序对的两层成员读出，故图证书全有界。 -/
set_predicate wc_graph0_native_d / wc_graph0_m (X R F) in M satisfies wc_graph0_read_l :=
  ⟪(∀ p ∈ F, ∃ a ∈ X, ∃ t ∈ p, ∃ x ∈ t, kpair0_sat_l(p,a,x)) ∧
    ∀ p ∈ F, ∀ s ∈ p, ∀ a ∈ s, ∀ t ∈ p, ∀ x ∈ t,
      kpair0_sat_l(p,a,x) → a ∈ X ∧
      (∀ b ∈ X, rd_entry0_sat_l(b,a,R) → wc_row_sat_l(b,F)) ∧
      (∀ y ∈ x, ∃ b ∈ X, rd_entry0_sat_l(b,a,R) ∧ rd_entry0_sat_l(b,y,F)) ∧
      (∀ q ∈ F, ∀ u ∈ q, ∀ b ∈ u, ∀ v ∈ q, ∀ y ∈ v,
        kpair0_sat_l(q,b,y) → b ∈ X → rd_entry0_sat_l(b,a,R) → y ∈ x)⟫

theorem wc_graph0_delta_l {n} (X R F : Term n) : (wc_graph0_m X R F).IsDelta0 := by
  refine .conj (.forallMem _ (.existsMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))) ?_
  iterate 5 apply Formula.IsDelta0.forallMem
  refine .imp (kpair0_delta_l ..) (.conj (.mem ..) (.conj ?_ (.conj ?_ ?_)))
  · exact .forallMem _ (.imp (rd_entry0_delta_l ..) (wc_row_delta_l ..))
  · exact .forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))
  · iterate 5 apply Formula.IsDelta0.forallMem
    exact .imp (kpair0_delta_l ..) (.imp (.mem ..) (.imp (rd_entry0_delta_l ..) (.mem ..)))

theorem wc_graph0_sat_l (hE : Extensional M) {n} (ρ : Env M n) (X R F : Term n) :
    Formula.satisfies ρ (wc_graph0_m X R F) ↔ Wc_graph_d (X.eval ρ) (R.eval ρ) (F.eval ρ) := by
  rw [wc_graph0_read_l hE, wc_graph0_native_d]
  constructor
  · intro ⟨pairs,rows⟩
    refine ⟨fun p hp => by
      obtain_dep ⟨a,_,t,_,x,_,pair⟩ := pairs p hp
      exact ⟨a,x,pair⟩,?_⟩
    intro a x ax
    obtain_dep ⟨p,pair,hp⟩ := ax
    obtain_dep ⟨s,hs,ha⟩ := (kpair_union_l M pair a).mpr (.inl rfl)
    obtain_dep ⟨t,ht,hx⟩ := (kpair_union_l M pair x).mpr (.inr rfl)
    obtain_dep ⟨aX,pred,lo,hi⟩ := rows p hp s hs a ha t ht x hx pair
    refine ⟨aX,pred,fun y => ⟨lo y,?_⟩⟩
    rintro ⟨b,bX,ba,q,bq,hq⟩
    obtain_dep ⟨u,hu,hb⟩ := (kpair_union_l M bq b).mpr (.inl rfl)
    obtain_dep ⟨v,hv,hy⟩ := (kpair_union_l M bq y).mpr (.inr rfl)
    exact hi q hq u hu b hb v hv y hy bq bX ba
  · intro h
    refine ⟨fun p hp => ?_,?_⟩
    · obtain_dep ⟨a,x,pair⟩ := h.1 p hp
      obtain_dep ⟨t,ht,hx⟩ := (kpair_union_l M pair x).mpr (.inr rfl)
      exact_pack ⟨a,(h.2 a x ⟨p,pair,hp⟩).1,t,ht,x,hx,pair⟩
    · intro p hp s hs a ha t ht x hx pair
      obtain_dep ⟨aX,pred,eq⟩ := h.2 a x ⟨p,pair,hp⟩
      exact ⟨aX,pred,fun y => (eq y).mp,fun q hq u hu b hb v hv y hy bq bX ba =>
        (eq y).mpr ⟨b,bX,ba,q,bq,hq⟩⟩

/-- 实际隶属关系给出任意载体上的内部良基关系实例。 -/
theorem wf_membership_l (hZF : M.Models ZF) (X : M.Domain) : ∃ R, Wf_rel_d X R ∧
    ∀ a b, Rd_entry_d a b R ↔ M.mem a X ∧ M.mem b X ∧ M.mem a b := by
  let φ : BinarySchema 0 := { code := .mem 1 0 }
  obtain_dep ⟨R, _, hr⟩ := ZF.exists_setRelationOn_of_denote hZF (kp_pair_l (ZF.modelsKP hZF)) φ ⟨Fin.elim0, fun _ => X⟩ X
  have hR a b : Rd_entry_d a b R ↔ M.mem a X ∧ M.mem b X ∧ M.mem a b := by
    simpa only [φ, schema_eval, Formula.satisfies_mem_iff] using! hr a b
  refine ⟨R, fun Y _ hn => ?_, hR⟩
  obtain_dep ⟨a, ha, hm⟩ := KP.mem_minimal_exists_d (ZF.modelsKP hZF) hn
  exact ⟨a, ha, fun b hb hr => hm b hb ((hR b a).mp hr).2.2⟩

/-- 分离实际原公式的反例集，再消费模型内的极小元性质。 -/
theorem wf_rel_ind_sep_l (sep : Sep_schema_d M) {X R} (hw : Wf_rel_d X R) {n}
    (φ : UnarySchema n) (ρ : Env M n)
    (h : ∀ a, M.mem a X → (∀ b, M.mem b X → Rd_entry_d b a R → φ.denote ρ b) → φ.denote ρ a) :
    ∀ a, M.mem a X → φ.denote ρ a := by
  classical
  obtain_dep ⟨Y, hY⟩ := sep φ.neg ρ X
  have hy a : M.mem a Y ↔ M.mem a X ∧ ¬ φ.denote ρ a := by
    simpa only [UnarySchema.neg, schema_eval, Formula.satisfies_neg_iff] using hY a
  intro a ha
  apply Classical.byContradiction
  intro hn
  obtain_dep ⟨b, hb, hm⟩ := hw Y (fun c hc => ((hy c).mp hc).1) ⟨a, (hy a).mpr ⟨ha, hn⟩⟩
  exact ((hy b).mp hb).2 (h b ((hy b).mp hb).1 (fun c hc hcb =>
    Classical.byContradiction (fun hn => hm c ((hy c).mpr ⟨hc, hn⟩) hcb)))

theorem wf_rel_ind_l (hZF : M.Models ZF) {X R} (hw : Wf_rel_d X R) {n}
    (φ : UnarySchema n) (ρ : Env M n)
    (h : ∀ a, M.mem a X → (∀ b, M.mem b X → Rd_entry_d b a R → φ.denote ρ b) → φ.denote ρ a) :
    ∀ a, M.mem a X → φ.denote ρ a :=
  wf_rel_ind_sep_l (ZF.separates_l hZF) hw φ ρ h

end YesMetaZFC.SetTheory
