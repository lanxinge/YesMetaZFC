import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryElementarity
import YesMetaZFC.SetTheory.Ord.TailReindex

/-! # 单测度阶段图的实际重编号

阶段表沿编号图复合；箭头表先把新序数对送回对应的旧序数对。由同一张旧图
读出成员关系、测度谓词、初等性与临界点相容性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

theorem dj_table_pull_l (Z : M.Models ZF) {α β e F : M.Domain}
    (he : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) e α β)
    (hf : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) F) (dom : M.IsDomainOf (kp_pair_l (ZF.modelsKP Z)) β F) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ G, M.IsSetFunction I G ∧ M.IsDomainOf I α G ∧
      ∀ i j x, Rd_entry_d i j e → (Rd_entry_d i x G ↔ Rd_entry_d j x F) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨D,hD⟩ := it_model_family_l k hf dom
  obtain_dep ⟨G,fg,read⟩ := ZF.exists_compositionFunction Z I he (fn0_function_l k hD)
  refine ⟨G,fg.1,fg.2.1,fun i j x ij => (read i x).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,j',ij',jx⟩
    exact he.1.2 i j' j ij' ij ▸ jx
  · exact fun jx => ⟨he.input_mem_of_pairMember ij,j,ij,jx⟩

variable (e : Extensional M) in
private set_predicate Dj_tag_shift_d / dj_tag_shift_m (F r s) in M using e :=
  ⟪∃ i j x y, kpair_sat_l(r,i,j) ∧ rd_entry0_sat_l(i,x,F) ∧ rd_entry0_sat_l(j,y,F) ∧ kpair_sat_l(s,x,y)⟫

structure Dj_reindex_d (I : kpair_convention_l.Interpretation M) (Q G K U β e l q g b u : M.Domain) : Prop where
  diagram : Dj_lim_diagram_d I β l q g b
  measure_function : M.IsSetFunction I u
  measure_domain : M.IsDomainOf I β u
  models : ∀ i x c, Rd_entry_d i x e → (Rd_entry_d i c q ↔ Rd_entry_d x c Q)
  indices : ∀ i x a, Rd_entry_d i x e → (Rd_entry_d i a b ↔ Rd_entry_d x a K)
  measures : ∀ i x V, Rd_entry_d i x e → (Rd_entry_d i V u ↔ Rd_entry_d x V U)
  maps : ∀ i j x y f, Rd_entry_d i x e → Rd_entry_d j y e → (It_map_d g i j f ↔ It_map_d G x y f)

theorem Dj_reindex_d.at_l {I : kpair_convention_l.Interpretation M} {Q G K U β e l q g b u i x a X V c R : M.Domain}
    (h : Dj_reindex_d I Q G K U β e l q g b u) (ix : Rd_entry_d i x e) :
    Dj_at_d q b u i a X V c R ↔ Dj_at_d Q K U x a X V c R :=
  and_congr (h.indices i x a ix) (and_congr (h.measures i x V ix) (and_congr (h.models i x c ix) Iff.rfl))

theorem Dj_history_d.reindex_l (Z : M.Models ZF) {D X V α L Q G K U δ β e : M.Domain}
    (hist : Dj_history_d (ZF.modelsKP Z) D X V α L Q G K U)
    (r : Ot_reindex_d (kp_pair_l (ZF.modelsKP Z)) α δ β e) :
    ∃ l q g b u, Dj_reindex_d (kp_pair_l (ZF.modelsKP Z)) Q G K U β e l q g b u := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have h := hist.elementary_l Z
  have he := r.inject.1
  obtain_dep ⟨l,ol,read, _⟩ := it_linear_order_l k r.ordinal
  have order {i j x y} (ix : Rd_entry_d i x e) (jy : Rd_entry_d j y e) : Rd_entry_d i j l ↔ Rd_entry_d x y L := by
    have eq : i = j ↔ x = y := ⟨fun eq => he.1.2 i x y ix (eq.symm ▸ jy),fun eq => r.inject.2 i j y (eq ▸ ix) jy⟩
    exact ((read i j).trans ((and_iff_right (he.input_mem_of_pairMember ix)).trans
      ((and_iff_right (he.input_mem_of_pairMember jy)).trans (or_congr eq (r.order i j x y ix jy))))).trans
      ((dj_linear_order_read_l k h.relation.order h.linear).trans ((and_iff_right (he.output_mem_of_pairMember ix)).trans
        (and_iff_right (he.output_mem_of_pairMember jy)))).symm
  let φ : BinarySchema 1 := { code := closedₛ dj_tag_shift_m (.bound 2) (.bound 1) .newest }
  let ρ : Env M 1 := ⟨fun _ => e,fun _ => e⟩
  have sat u v : φ.denote ρ u v ↔ Dj_tag_shift_d e u v := readₛ dj_tag_shift_sat_l Z.1 ..
  obtain_dep ⟨F,ff,readF⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := l) (target := L)
    (fun u ul => by
      obtain_dep ⟨i,j,ij⟩ := ol.relation u ul
      obtain ⟨hi,hj⟩ := ol.bound i j ⟨u,ij,ul⟩
      obtain_dep ⟨x,_,ix⟩ := he.2.2 i hi
      obtain_dep ⟨y,_,jy⟩ := he.2.2 j hj
      obtain_dep ⟨v,xy⟩ := I.total x y
      exact ⟨v,(sat u v).mpr ⟨i,j,x,y,ij,ix,jy,xy⟩⟩)
    (fun u _ v w uv uw => by
      obtain_dep ⟨i,j,x,y,ij,ix,jy,xy⟩ := (sat u v).mp uv
      obtain_dep ⟨i',j',x',y',ij',ix',jy',xy'⟩ := (sat u w).mp uw
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ij ij'
      have ex := he.1.2 i x x' ix ix'
      have ey := he.1.2 j y y' jy jy'
      exact kpair_unique_l M Z.1 (ex ▸ ey ▸ xy) xy')
    (fun u v ul uv => by
      obtain_dep ⟨i,j,x,y,ij,ix,jy,xy⟩ := (sat u v).mp uv
      obtain_dep ⟨w,wxy,wL⟩ := (order ix jy).mp ⟨u,ij,ul⟩
      exact kpair_unique_l M Z.1 wxy xy ▸ wL)
  obtain_dep ⟨q,fq,dq,mq⟩ := dj_table_pull_l Z he h.relation.model_function h.relation.model_domain
  obtain_dep ⟨b,fb,db,mb⟩ := dj_table_pull_l Z he h.index_function h.index_domain
  obtain_dep ⟨u,fu,du,mu⟩ := dj_table_pull_l Z he hist.measure_function hist.measure_domain
  obtain_dep ⟨g,fg,dg,mg⟩ := dj_table_pull_l Z ff h.relation.map_function h.relation.map_domain
  have maps i j x y f (ix : Rd_entry_d i x e) (jy : Rd_entry_d j y e) : It_map_d g i j f ↔ It_map_d G x y f := by
    constructor
    · rintro ⟨s,ij,sf⟩
      obtain_dep ⟨t,xy⟩ := I.total x y
      have st := (readF s t).mpr ⟨(dg s).mpr ⟨f,sf⟩,(sat s t).mpr ⟨i,j,x,y,ij,ix,jy,xy⟩⟩
      exact ⟨t,xy,(mg s t f st).mp sf⟩
    · rintro ⟨t,xy,tf⟩
      obtain_dep ⟨s,ij⟩ := I.total i j
      obtain_dep ⟨v,vij,vl⟩ := (order ix jy).mpr ⟨t,xy,(h.relation.map_domain t).mpr ⟨f,tf⟩⟩
      have st := (readF s t).mpr ⟨kpair_unique_l M Z.1 vij ij ▸ vl,(sat s t).mpr ⟨i,j,x,y,ij,ix,jy,xy⟩⟩
      exact ⟨s,ij,(mg s t f st).mpr tf⟩
  have point {F x i} (dom : M.IsDomainOf I β F) (h : Rd_entry_d i x F) : ∃ a, Rd_entry_d i a e :=
    (he.2.2 i ((dom i).mpr ⟨x,h⟩)).imp fun _ h => h.2
  have mem {v w s} (vf : It_map_d g v w s) : M.mem v β ∧ M.mem w β := by
    obtain_dep ⟨r,vw,rs⟩ := vf
    exact ol.bound v w ⟨r,vw,(dg r).mpr ⟨s,rs⟩⟩
  have diagram : It_rel_diagram_d I β l q g := by
    refine ⟨ol,fq,dq,?_,fg,dg,?_,?_,?_⟩
    · intro i c ic
      obtain_dep ⟨x,ix⟩ := point dq ic
      exact h.relation.models x c ((mq i x c ix).mp ic)
    · intro i j f c X R d Y S ij ic jd sx sy
      obtain_dep ⟨x,ix⟩ := point dq ic
      obtain_dep ⟨y,jy⟩ := point dq jd
      exact h.relation.relation x y f c X R d Y S ((maps i j x y f ix jy).mp ij)
        ((mq i x c ix).mp ic) ((mq j y d jy).mp jd) sx sy
    · intro i f ii
      obtain_dep ⟨x,_,ix⟩ := he.2.2 i (mem ii).1
      exact h.relation.identity x f ((maps i i x x f ix ix).mp ii)
    · intro i j t f g' p ij jt it a b c ab bc
      obtain_dep ⟨x,_,ix⟩ := he.2.2 i (mem ij).1
      obtain_dep ⟨y,_,jy⟩ := he.2.2 j (mem ij).2
      obtain_dep ⟨z,_,tz⟩ := he.2.2 t (mem jt).2
      exact h.relation.comp x y z f g' p ((maps i j x y f ix jy).mp ij) ((maps j t y z g' jy tz).mp jt)
        ((maps i t x z p ix tz).mp it) a b c ab bc
  have d : Dj_lim_diagram_d I β l q g b := by
    refine ⟨diagram,?_,fb,db,?_,?_,?_⟩
    · intro i j hi hj
      rcases r.ordinal.compare_eq_l Z.1 hi hj with rfl | ij | ji
      · exact .inl (ol.refl i hi)
      · exact .inl ((read i j).mpr ⟨hi,hj,.inr ij⟩)
      · exact .inr ((read j i).mpr ⟨hj,hi,.inr ji⟩)
    · intro i c X R ic sm
      obtain_dep ⟨x,ix⟩ := point dq ic
      obtain_dep ⟨a,V,A,xa,st,cut,pr⟩ := h.source x c X R ((mq i x c ix).mp ic) sm
      exact ⟨a,V,A,(mb i x a ix).mpr xa,st,cut,pr⟩
    · intro i j f c X A R d Y B S ij ic jd sx sy
      obtain_dep ⟨x,ix⟩ := point dq ic
      obtain_dep ⟨y,jy⟩ := point dq jd
      exact h.arrows x y f c X A R d Y B S ((maps i j x y f ix jy).mp ij)
        ((mq i x c ix).mp ic) ((mq j y d jy).mp jd) sx sy
    · intro i j f a a' ij ia ja
      obtain_dep ⟨x,ix⟩ := point db ia
      obtain_dep ⟨y,jy⟩ := point db ja
      exact h.critical x y f a a' ((maps i j x y f ix jy).mp ij) ((mb i x a ix).mp ia) ((mb j y a' jy).mp ja)
  exact ⟨l,q,g,b,u,d,fu,du,mq,mb,mu,maps⟩

end YesMetaZFC.SetTheory.InnerModel
