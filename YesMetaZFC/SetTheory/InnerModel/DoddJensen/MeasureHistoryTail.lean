import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryReindex
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLimitReadback

/-! # 从任意阶段重新开始单测度迭代

后继由相邻旧阶段给出。极限以前的尾段共尾，因此每个旧极限元素仍有尾段代表。
将旧投影表沿编号图拉回，便得到同一传递极限的规范证书。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

private theorem Dj_reindex_d.limit_l (Z : M.Models ZF)
    {D X V α L Q G K U δ β e l q g b u j y a Y W d S : M.Domain}
    (hist : Dj_history_d (ZF.modelsKP Z) D X V α L Q G K U)
    (r : Ot_reindex_d (kp_pair_l (ZF.modelsKP Z)) α δ β e)
    (m : Dj_reindex_d (kp_pair_l (ZF.modelsKP Z)) Q G K U β e l q g b u)
    (lim : M.IsLimitOrdinal j) (jy : Rd_entry_d j y e) (sj : Dj_at_d q b u j a Y W d S) :
    ∃ l' q' g' b' u' P, Dj_prefix_d j l q g b u l' q' g' b' u' ∧ Dj_limit_succ_d j l' q' g' b' a Y W P ∧
      ∀ i f, Rd_entry_d i f P ↔ M.mem i j ∧ It_map_d g i j f := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let Kp := ZF.models_kpi_l Z
  let he := r.inject.1
  let oa := hist.diagram.order.ordinal
  have hj := he.input_mem_of_pairMember jy
  have hy := he.output_mem_of_pairMember jy
  have sub := r.ordinal.transitive j hj
  have subY := oa.transitive y hy
  have ly := (r.limit_l k oa lim jy).1
  have sy := (m.at_l jy).mp sj
  obtain_dep ⟨s,t,h,c,v,P₀,pref,oldLimit,legs⟩ := hist.limit y a Y W d S ly sy
  have old := hist.prefix_l ly.1 subY pref
  obtain_dep ⟨st,A,dst⟩ := hist.stages y a Y W d S sy
  obtain ⟨eq,access⟩ := oldLimit.access_l Z old dst
  subst A
  have table : M.IsSetFunction I P₀ ∧ M.IsDomainOf I y P₀ := by
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,p,_,_⟩ := oldLimit
    exact ⟨⟨p.1,p.2.1⟩,p.2.2.1⟩
  obtain_dep ⟨F,hF⟩ := ZF.exists_restriction Z I e j
  have fe : M.IsSetFunctionFromTo I F j y :=
    ⟨hF.isSetFunction he.1,hF.isDomainOf he.2.1 sub,fun i hi => (he.2.2 i (sub i hi)).imp fun x hx =>
      ⟨(r.order i j x y hx.2 jy).mp hi,(hF.2 i x).mpr ⟨hi,hx.2⟩⟩⟩
  obtain_dep ⟨P,fp,dp,read⟩ := dj_table_pull_l Z fe table.1 table.2
  have proj {i x f} (hi : M.mem i j) (ix : Rd_entry_d i x e) : Rd_entry_d i f P ↔ Rd_entry_d x f P₀ :=
    read i x f ((hF.2 i x).mpr ⟨hi,ix⟩)
  have maps i f : Rd_entry_d i f P ↔ M.mem i j ∧ It_map_d g i j f := by
    refine ⟨fun ip => ?_,fun ⟨hi,ij⟩ => ?_⟩
    · have hi := (dp i).mpr ⟨f,ip⟩
      obtain_dep ⟨x,_,ix⟩ := he.2.2 i (sub i hi)
      exact ⟨hi,(m.maps i j x y f ix jy).mpr ((legs x f).mp ((proj hi ix).mp ip)).2⟩
    · obtain_dep ⟨x,_,ix⟩ := he.2.2 i (sub i hi)
      exact (proj hi ix).mpr ((legs x f).mpr ⟨(r.order i j x y ix jy).mp hi,(m.maps i j x y f ix jy).mp ij⟩)
  obtain_dep ⟨l',q',g',b',u',p⟩ := dj_prefix_exists_l Z j l q g b u
  obtain ⟨d',linear⟩ := p.rel_diagram_l k m.diagram.relation m.diagram.linear lim.1 sub
  have codes i c X R (ic : Rd_entry_d i c q') (sm : Smdl_d I c X R) :
      ∃ B, M.TransitiveSet X ∧ Spred_d I c X B R := by
    obtain_dep ⟨_,_,B,_,st,_,mx⟩ := m.diagram.source i c X R ((p.2.2.1.2 i c).mp ic).2 sm
    obtain_dep ⟨_,_,hX⟩ := st.level
    exact ⟨B,ja_value_trans_l Kp hX,mx⟩
  have cone : Dj_cover_cone_d I j q' g' Y S P := by
    refine ⟨fp,dp,?_,?_,?_⟩
    · intro i f c X R ip ic sm
      obtain ⟨hi,ij⟩ := (maps i f).mp ip
      obtain_dep ⟨B,_,src⟩ := codes i c X R ic sm
      have e := m.diagram.arrows i j f c X B R d Y W S ij ((p.2.2.1.2 i c).mp ic).2 sj.2.2.1 src dst.2
      exact ⟨e.inject,fun _ _ _ _ xy zw => spred_s1_atoms_l I k src dst.2 e xy zw⟩
    · intro i₁ i₂ f f₁ f₂ h12 h₁ h₂ x₁ x₂ z h1 h2
      exact m.diagram.relation.comp i₁ i₂ j f f₂ f₁ ((p.map_l k m.diagram.relation.map_domain).mp h12).2.2
        ((maps i₂ f₂).mp h₂).2 ((maps i₁ f₁).mp h₁).2 x₁ x₂ z h1 h2
    · intro z hz
      obtain_dep ⟨i,hi⟩ := lim.2.1
      obtain_dep ⟨x,_,ix⟩ := he.2.2 i (sub i hi)
      have xy := (r.order i j x y ix jy).mp hi
      have δy : M.mem δ y := ((r.range x).mp ⟨i,ix⟩).2.elim (fun e => e.symm ▸ xy) (ly.1.transitive x xy δ)
      obtain_dep ⟨c,X,R,ic,sm⟩ := old.diagram.model_l δy
      obtain_dep ⟨_,_,B,_,_,src⟩ := old.measured_l ic sm
      obtain_dep ⟨f,df⟩ := hist.map_l (subY δ δy) hy (.inr δy)
      let s : Dj_lim_node_m I t P₀ := ⟨δ,c,X,B,R,f,ic,(legs δ f).mpr ⟨δy,df⟩,src.2⟩
      obtain_dep ⟨w,p,x,dp,_,_,xz⟩ := access.lift s z hz
      have wy := ((legs w.index w.map).mp w.map_in).1
      have δw := old.diagram.order.forward δ w.index (old.diagram.map_bound_l dp)
      obtain_dep ⟨i',iw⟩ := (r.range w.index).mpr ⟨subY _ wy,δw⟩
      have hi' := (r.order i' j w.index y iw jy).mpr wy
      exact ⟨i',w.map,x,(proj hi' iw).mpr w.map_in,xz⟩
  obtain_dep ⟨T,P₁,H,R,q₁,c₁,C,S₁,E,raw⟩ := dj_limit_raw_l Z d' lim.2.1 linear codes
  obtain_dep ⟨F₁,iso,mark,pp⟩ := raw.readback_l Z d' cone (by
    obtain_dep ⟨_,_,hY⟩ := st.level
    exact ja_value_trans_l Kp hY) dst.2
  have db' := p.2.2.2.2.1.domain_l k m.diagram.index_domain sub
  refine ⟨l',q',g',b',u',P,p,⟨T,P₁,H,R,q₁,c₁,C,S₁,E,F₁,raw,iso,mark,pp,?_,?_⟩,maps⟩
  · exact lim.2.1.imp fun i hi => ⟨hi,(db' i).mp hi⟩
  · intro i a' f ia ip
    exact m.diagram.critical i j f a' a ((maps i f).mp ip).2 ((p.2.2.2.2.1.2 i a').mp ia).2 sj.1

/-- 以原阶段为根得到同一条历史的真实尾段，所有阶段和过渡图逐项读回。 -/
theorem Dj_history_d.tail_l (Z : M.Models ZF)
    {D X V α L Q G K U δ β e a Y W c R : M.Domain}
    (hist : Dj_history_d (ZF.modelsKP Z) D X V α L Q G K U)
    (r : Ot_reindex_d (kp_pair_l (ZF.modelsKP Z)) α δ β e) (sδ : Dj_at_d Q K U δ a Y W c R) :
    ∃ l q g b u, Dj_history_d (ZF.modelsKP Z) a Y W β l q g b u ∧
      Dj_reindex_d (kp_pair_l (ZF.modelsKP Z)) Q G K U β e l q g b u := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have eF := r.inject.1
  obtain_dep ⟨l,q,g,b,u,m⟩ := hist.reindex_l Z r
  have read {i a X V c R} (s : Dj_at_d q b u i a X V c R) : ∃ x, Rd_entry_d i x e :=
    (eF.2.2 i ((m.diagram.index_domain i).mpr ⟨a,s.1⟩)).imp fun _ h => h.2
  refine ⟨l,q,g,b,u,⟨m.diagram.relation,(fun i hi j hj => m.diagram.linear i j hi hj),m.diagram.index_function,m.diagram.index_domain,
    m.measure_function,m.measure_domain,?_,m.diagram.critical,?_,?_,?_⟩,m⟩
  · intro i a X V c R s
    obtain_dep ⟨x,ix⟩ := read s
    exact hist.stages x a X V c R ((m.at_l ix).mp s)
  · intro z b X V d S zero sz
    obtain_dep ⟨x,zx⟩ := read sz
    have eδ := r.root_l ((hist.index_domain δ).mpr ⟨a,sδ.1⟩) zero zx
    subst x
    have old := (m.at_l zx).mp sz
    have ed := hist.diagram.model_function.2 δ d c old.2.2.1 sδ.2.2.1
    subst d
    exact ⟨hist.index_function.2 δ b a old.1 sδ.1,
      (smdl_unique_l I ((smdl0_iff_l k).mp old.2.2.2) ((smdl0_iff_l k).mp sδ.2.2.2)).1,
      hist.measure_function.2 δ V W old.2.1 sδ.2.1⟩
  · intro i j a X V c R b Y W d S ij si sj
    obtain_dep ⟨x,ix⟩ := read si
    obtain_dep ⟨y,jy⟩ := read sj
    obtain_dep ⟨f,xy,next⟩ := hist.successor x y a X V c R b Y W d S
      (r.successor_l Z hist.diagram.order.ordinal ij ix jy) ((m.at_l ix).mp si) ((m.at_l jy).mp sj)
    exact ⟨f,(m.maps i j x y f ix jy).mpr xy,next⟩
  · intro j a Y W d S lim sj
    obtain_dep ⟨y,jy⟩ := read sj
    balance [m.limit_l]

end YesMetaZFC.SetTheory.InnerModel
