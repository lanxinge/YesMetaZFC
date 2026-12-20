import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalTemplate
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredLayer

/-! # 在非传递闭集中恢复规范序与零级求值图

只用 W 和谓词迹作为参数。先由固定的两条 Σ₁ 模板取得规范序和
一级见证关系，再用底层中的有限运算记录形成统一求值图。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {A a W L C ω d U Y P : M.Domain}

theoremₛ Ra_order_value_d.bound_l (K : M.Models KPi)
    (oa : M.IsOrdinal a) (order : Ra_order_value_d A a W L) : Rw_bound_d W L := by
  let k := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨G,w,l,read⟩ := ra_order_value_equation_l K order
  intro p pl
  obtain_dep ⟨T,R,tr,pr⟩ := (rp_union_entry_l l p).mp pl
  obtain_dep ⟨b,ba,B,Q,old,step⟩ := (read T R).mp tr
  have bounded := (ra_order_step_correct_l k (ra_order_coherence_l K (oa.mem ba) old).2.1 step).2.2.1
  obtain_dep ⟨x,xt,y,yt,tag⟩ := bounded p pr
  exact ⟨x,(rp_union_entry_l w x).mpr ⟨T,R,tr,xt⟩,y,(rp_union_entry_l w y).mpr ⟨T,R,tr,yt⟩,tag⟩

private theoremₛ ra_tm_line_delta_l {n} (W G T p x y : Term n) :
    (ra_tm_line_m W G T p x y).IsDelta0 :=
  .disj (.conj (.neg (.existsMem _ (.existsMem _ (ra_tm_head_delta_l ..)))) (.atom ..))
    (.existsMem _ (.existsMem _ (
      .disj (.conj (sop0_delta_l ..) (.atom ..)) (
      .disj (.conj (sop0_delta_l ..) (.existsMem _ (.existsMem _
        (.conj (ra_tm_has_delta_l ..) (.conj (ra_tm_has_delta_l ..) (kpair0_delta_l ..)))))) (
      .disj (.conj (sop0_delta_l ..) (.existsMem _
        (.conj (ra_tm_has_delta_l ..) (ra_tm_has_delta_l ..)))) (
      .disj (.conj (sop0_delta_l ..) (rd_entry0_delta_l ..))
        (.conj (sop0_delta_l ..) (rd_graph_delta_l ..))))))))

theoremₛ ra_tm_delta_l {n} (W G p x y : Term n) : (ra_tm_m W G p x y).IsDelta0 :=
  .existsMem _ (.conj (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (ra_tm_has_delta_l ..) (ra_tm_line_delta_l ..))))) (ra_tm_has_delta_l ..))

theoremₛ ra_tm_at_delta_l {n} (W G p x : Term n) : (ra_tm_at_m W G p x).IsDelta0 :=
  .disj (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (ra_tm_delta_l ..))))
    (.conj (.neg (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))) (.atom ..))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (t : Ra_measured_m k ω d U W Y P) (h : Rd_local_d W C) (vc : M.mem t.V C)
include t h vc

theoremₛ Ra_measured_m.local_order_l : Rd_enclosed_d C t.L := by
  obtain_dep ⟨φ,pr,hc,read⟩ := pr_order_test_l Z
  obtain_dep ⟨Q,qc,rel⟩ := h.sigma_l I k vc t.model pr hc (D := fun x y => Rd_entry_d x y t.L)
    (read t.old t.layer t.rank t.order t.model)
  have bound := t.order.bound_l K t.rank
  have eq : t.L = Q := by
    apply Z.1.eq_of_same_members
    intro p
    refine (Iff.trans ?_ (rel p).symm)
    constructor
    · intro pl
      obtain_dep ⟨x,xw,y,yw,tag⟩ := bound p pl
      exact ⟨x,xw,y,yw,tag,p,tag,pl⟩
    · rintro ⟨_,_,_,_,tag,_,pair,pl⟩
      exact I.unique pair tag ▸ pl
  refine h.subset_l k (eq.symm ▸ qc) ?_
  intro p pl
  obtain_dep ⟨x,xw,y,yw,tag⟩ := bound p pl
  exact h.inner .opair x y x xw yw xw p (rd_opair_value_l Z.1 tag)

theoremₛ Ra_measured_m.local_flag_l : Rd_enclosed_d C t.G := by
  obtain_dep ⟨φ,pr,hc,read⟩ := pr_sw_query_test_l Z
  obtain_dep ⟨Q,qc,rel⟩ := h.sigma_l I k vc t.model pr hc (D := Ra_sw_query_d k t.V W t.L)
    (read t.old t.layer t.rank t.order t.model)
  have qe : Rd_enclosed_d C Q := by
    refine h.subset_l k qc ?_
    intro p pq
    obtain_dep ⟨x,xw,y,yw,tag⟩ := rel.bounded_l p pq
    exact h.inner .opair x y x xw yw xw p (rd_opair_value_l Z.1 tag)
  let ψ : Delta0BinarySchema 1 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 1 := ⟨fun _ => Q,fun _ => W⟩
  have sat x z (xw : M.mem x W) (zw : M.mem z W) :
      ψ.denote ρ z x ↔ Ra_sw_query_d k t.V W t.L x z := by
    simp only [ψ,schema_read,rd_entry0_sat_l Z.1]
    exact (rel.entry_l k).trans ((and_iff_right xw).trans (and_iff_right zw))
  obtain_dep ⟨G,gc,fn,run⟩ := h.answers_l k ψ ρ (fun _ => qe) sat (by
    rintro _ _ _ _ _ _ ⟨_,_,_,_,_,_,_,_,p,v⟩ ⟨_,_,_,_,_,_,_,_,r,w⟩
    obtain ⟨rfl,rfl,rfl,rfl⟩ := p.unique_l r
    exact v.unique_l w (t.well_l Z))
  have flag : Ra_sw_flag_d k t.V W t.L G := ⟨fn0_function_l k fn,run⟩
  exact flag.unique_l Z (t.base.zero_l t.zero) ▸ h.graph_l k gc fn

theoremₛ Ra_measured_m.local_eval_l : M.mem t.H C := by
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ ra_tm_at_m (.bound 2) (.bound 3) .newest (.bound 1)
    delta0 := deltaₛ ra_tm_at_delta_l .. }
  let ρ : Env M 2 := ⟨Fin.cases W (fun _ => t.G),fun _ => W⟩
  have total := ra_tm_at_total_l Z h.trans h.inner t.base.functions_l.1
  obtain_dep ⟨H,hc,fn,row⟩ := h.function_l k φ ρ
    (Fin.cases (h.self_l k) (fun _ => t.local_flag_l Z h vc)) (P := Ra_tm_at_d k W t.G)
    (fun _ _ _ _ => readₛ ra_tm_at_sat_l k ..)
    (fun x xw => (total x xw).imp fun _ v => ⟨v.1,v.2.1⟩) (by
      intro x y z xw _ _ a b
      obtain_dep ⟨_,_,_,eq⟩ := total x xw
      exact (eq y a).symm.trans (eq z b))
  have eval : Ra_tm_graph_d k W t.G H := ⟨fn0_function_l k fn,row⟩
  exact eval.unique_l Z h.trans h.inner t.base.functions_l.1 t.base.unfold_l.2.1 ▸ hc

end YesMetaZFC.SetTheory.InnerModel
